(** Functoriality of the suspension, its universal property with funext,
    nullhomotopies of maps out of a suspension, contractibility and
    connectedness of suspensions.

    Re-proved from Coq-HoTT (commit fd312335), module
    Homotopy.Suspension, lines 192–270 and 540–588; the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); its lines 1–191 are
    Hierarchy/Suspension, lines 589–end SyntheticHomotopy/SuspensionNeg,
    and lines 271–539 (the universal property without funext, over wild
    0-groupoids) are section 32's row Suspensions (b2). Upstream's
    WildCat instances [is0functor_susp] and [is1functor_susp] are not
    ported: their fields are [functor_susp], [functor2_susp],
    [functor_susp_idmap] and [functor_susp_compose].

    Contents:
    1. Functoriality
    2. The universal property
    3. Nullhomotopies of maps out of suspensions
    4. Contractibility and connectedness
    5. Examples

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Suspension (lines 192–270,
    540–588: functor_susp, functor_susp_beta_merid, functor_susp_compose,
    functor_susp_idmap, functor2_susp, equiv_Susp_rec,
    nullhomot_susp_from_paths, nullhomot_paths_from_susp, contr_susp,
    isconnected_susp; not is0functor_susp, is1functor_susp); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 106 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Pushout Homotopy.NullHomotopy.
From HoTT Require Import Truncations.Core Modalities.ReflectiveSubuniverse.
From Quince.Hierarchy Require Import Suspension.

Local Open Scope path_scope.

(** * 1. Functoriality *)

Definition functor_susp {X Y : Type} (f : X -> Y)
  : Susp X -> Susp Y.
Proof.
  srapply Susp_rec.
  - exact North.
  - exact South.
  - intros x; exact (merid (f x)).
Defined. (* computes: on the poles *)

Definition functor_susp_beta_merid {X Y : Type} (f : X -> Y) (x : X)
  : ap (functor_susp f) (merid x) = merid (f x).
Proof.
  srapply Susp_rec_beta_merid.
Defined. (* data: a path *)

Definition functor_susp_compose {X Y Z}
  (f : X -> Y) (g : Y -> Z)
  : functor_susp (g o f) == functor_susp g o functor_susp f.
Proof.
  snapply Susp_ind_FlFr.
  1,2: reflexivity.
  intro x.
  apply equiv_p1_1q.
  lhs napply functor_susp_beta_merid; symmetry.
  lhs nrefine (ap_compose (functor_susp f) _ (merid x)).
  lhs nrefine (ap _ (functor_susp_beta_merid _ _)).
  apply functor_susp_beta_merid.
Defined. (* data: a homotopy *)

Definition functor_susp_idmap {X}
  : functor_susp idmap == (idmap : Susp X -> Susp X).
Proof.
  snapply Susp_ind_FlFr.
  1,2: reflexivity.
  intro x.
  apply equiv_p1_1q.
  lhs napply functor_susp_beta_merid.
  symmetry; apply ap_idmap.
Defined. (* data: a homotopy *)

Definition functor2_susp {X Y} {f g : X -> Y} (h : f == g)
  : functor_susp f == functor_susp g.
Proof.
  srapply Susp_ind_FlFr.
  1, 2: reflexivity.
  intro x.
  apply equiv_p1_1q.
  lhs napply (functor_susp_beta_merid f).
  rhs napply (functor_susp_beta_merid g).
  apply ap, h.
Defined. (* data: a homotopy *)

(** * 2. The universal property *)

Definition equiv_Susp_rec `{Funext} (X Y : Type)
  : (Susp X -> Y) <~> { NS : Y * Y & X -> fst NS = snd NS }.
Proof.
  snapply equiv_adjointify.
  - intros f.
    exists (f North, f South).
    intros x; exact (ap f (merid x)).
  - intros [[N S] m].
    exact (Susp_rec N S m).
  - intros [[N S] m].
    apply ap, path_arrow.
    intros x; apply Susp_rec_beta_merid.
  - intros f.
    symmetry; apply Susp_rec_eta.
Defined. (* data: an equivalence *)

(** * 3. Nullhomotopies of maps out of suspensions *)

Definition nullhomot_susp_from_paths {X Z : Type} (f : Susp X -> Z)
  (n : NullHomotopy (fun x => ap f (merid x)))
: NullHomotopy f.
Proof.
  exists (f North).
  refine (Susp_ind _ 1 n.1^ _); intros x.
  refine (transport_paths_Fl _ _ @ _).
  apply (concat (concat_p1 _)), ap. apply n.2.
Defined. (* data: a nullhomotopy *)

Definition nullhomot_paths_from_susp {X Z : Type} (H_N H_S : Z) (f : X -> H_N = H_S)
  (n : NullHomotopy (Susp_rec H_N H_S f))
: NullHomotopy f.
Proof.
  exists (n.2 North @ (n.2 South)^).
  intro x. apply moveL_pV.
  transitivity (ap (Susp_rec H_N H_S f) (merid x) @ n.2 South).
  - apply whiskerR, inverse, Susp_rec_beta_merid.
  - lhs napply (concat_Ap n.2 (merid x)).
    rhs_V napply concat_p1.
    apply whiskerL, ap_const.
Defined. (* data: a nullhomotopy *)

(** * 4. Contractibility and connectedness *)

#[export] Instance contr_susp (A : Type) `{Contr A}
  : Contr (Susp A).
Proof.
  unfold Susp; exact _.
Defined. (* data: a contraction *)

#[export] Instance isconnected_susp {n : trunc_index} {X : Type}
  `{H : IsConnected n X} : IsConnected n.+1 (Susp X).
Proof.
  apply isconnected_from_elim.
  intros C H' f. exists (f North).
  assert ({ p0 : f North = f South & forall x:X, ap f (merid x) = p0 })
    as [p0 allpath_p0] by (apply (isconnected_elim n); rapply H').
  apply (Susp_ind (fun a => f a = f North) 1 p0^).
  intros x.
  apply (concat (transport_paths_Fl _ _)).
  apply (concat (concat_p1 _)).
  apply ap, allpath_p0.
Defined. (* data: a connectedness witness *)

(** * 5. Examples *)

Example functor_susp_north {X Y : Type} (f : X -> Y)
  : functor_susp f North = North := idpath.

Example functor_susp_south {X Y : Type} (f : X -> Y)
  : functor_susp f South = South := idpath.

Example functor2_susp_north {X Y : Type} {f g : X -> Y} (h : f == g)
  : functor2_susp h North = idpath := idpath.

Example equiv_Susp_rec_apply `{Funext} (X Y : Type) (f : Susp X -> Y)
  : (equiv_Susp_rec X Y f).1 = (f North, f South) := idpath.

Example nullhomot_susp_from_paths_center {X Z : Type} (f : Susp X -> Z)
  (n : NullHomotopy (fun x => ap f (merid x)))
  : (nullhomot_susp_from_paths f n).1 = f North := idpath.
