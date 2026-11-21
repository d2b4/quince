(** The suspension of a type, as the pushout of [Unit <- X -> Unit]: two
    points [North] and [South] and a path [merid x] between them for
    each [x : X]. Its induction and recursion principles and their
    computation rules on meridians, variants of induction for homotopies
    between maps out of a suspension, homotopies between maps defined by
    recursion, and the eta rules, pointwise and with funext.

    Re-proved from Coq-HoTT (commit fd312335), module
    Homotopy.Suspension, lines 1–191; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), and Quince imports this file and
    SyntheticHomotopy/SuspensionFunctor and SuspensionNeg in its place.
    [Susp] is the kernel's pushout, as upstream's is, so the two
    suspensions are convertible.

    Contents:
    1. The suspension and its eliminators
    2. Homotopies out of a suspension
    3. The non-dependent eliminator
    4. Eta rules
    5. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Suspension (lines 1–191: Susp,
    North, South, merid, Susp_ind, Susp_ind_beta_merid, Susp_ind_FlFr,
    Susp_ind_FFlr, Susp_ind_FFlFr, Susp_ind_FFlFFr, Susp_rec,
    Susp_rec_beta_merid, Susp_rec_beta_zigzag, Susp_rec_homotopic,
    Susp_rec_homotopic', Susp_ind_eta_homotopic, Susp_rec_eta_homotopic,
    Susp_ind_eta, Susp_rec_eta); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 165 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Pushout.

Local Open Scope path_scope.

(** * 1. The suspension and its eliminators *)

(** We define the suspension of a type X as the pushout of 1 <- X -> 1 *)
Definition Susp (X : Type) := Pushout@{_ Set Set _} (const_tt X) (const_tt X).
Definition North {X} : Susp X := pushl tt.
Definition South {X} : Susp X := pushr tt.
Definition merid {X} (x : X) : North = South := pglue x.

(** We think of this as the HIT with two points [North] and [South] and a path [merid] between them *)

(** We can derive an induction principle for the suspension *)
Definition Susp_ind {X : Type} (P : Susp X -> Type)
  (H_N : P North) (H_S : P South)
  (H_merid : forall x:X, (merid x) # H_N = H_S)
  : forall (y : Susp X), P y.
Proof.
  srapply Pushout_ind.
  - exact (Unit_ind H_N).
  - exact (Unit_ind H_S).
  - exact (H_merid).
Defined. (* computes: on the poles *)

(** We can also derive the computation rule *)
Definition Susp_ind_beta_merid {X : Type}
  (P : Susp X -> Type) (H_N : P North) (H_S : P South)
  (H_merid : forall x:X, (merid x) # H_N = H_S) (x : X)
  : apD (Susp_ind P H_N H_S H_merid) (merid x) = H_merid x.
Proof.
  srapply Pushout_ind_beta_pglue.
Defined. (* data: a path *)

(** We want to allow the user to forget that we've defined suspension as a pushout and make it look like it was defined directly as a HIT. This has the advantage of not having to assume any new HITs but allowing us to have conceptual clarity. *)
Arguments Susp : simpl never.
Arguments North : simpl never.
Arguments South : simpl never.
Arguments merid : simpl never.
Arguments Susp_ind_beta_merid : simpl never.

(** * 2. Homotopies out of a suspension *)

(** A version of [Susp_ind] specifically for proving that two functions defined on a suspension are homotopic. *)
Definition Susp_ind_FlFr {X Y : Type} (f g : Susp X -> Y)
  (HN : f North = g North)
  (HS : f South = g South)
  (Hmerid : forall x, ap f (merid x) @ HS = HN @ ap g (merid x))
  : f == g.
Proof.
  snapply (Susp_ind _ HN HS).
  intros x.
  transport_paths FlFr.
  exact (Hmerid x).
Defined. (* data: a homotopy *)

(** A version of [Susp_ind] specifically for proving that the composition of two functions to and from a suspension are homotopic to the identity map. *)
Definition Susp_ind_FFlr {X Y : Type} (f : Susp X -> Y) (g : Y -> Susp X)
  (HN : g (f North) = North)
  (HS : g (f South) = South)
  (Hmerid : forall x, ap g (ap f (merid x)) @ HS = HN @ merid x)
  : g o f == idmap.
Proof.
  snapply (Susp_ind _ HN HS).
  intros x; cbn beta.
  transport_paths FFlr.
  exact (Hmerid x).
Defined. (* data: a homotopy *)

Definition Susp_ind_FFlFr {X Y Z : Type}
  (f : Susp X -> Y) (g : Y -> Z) (h : Susp X -> Z)
  (HN : g (f North) = h North)
  (HS : g (f South) = h South)
  (Hmerid : forall x, ap g (ap f (merid x)) @ HS = HN @ ap h (merid x))
  : g o f == h.
Proof.
  snapply (Susp_ind _ HN HS).
  intros x; cbn beta.
  transport_paths FFlFr.
  exact (Hmerid x).
Defined. (* data: a homotopy *)

(** A version of [Susp_ind] specifically for proving a composition square from a suspension. *)
Definition Susp_ind_FFlFFr {X Y Y' Z : Type}
  (f : Susp X -> Y) (f' : Susp X -> Y') (g : Y -> Z) (g' : Y' -> Z)
  (HN : g (f North) = g' (f' North)) (HS : g (f South) = g' (f' South))
  (Hmerid : forall x, ap g (ap f (merid x)) @ HS = HN @ ap g' (ap f' (merid x)))
  : g o f == g' o f'.
Proof.
  snapply (Susp_ind _ HN HS).
  intros x; cbn beta.
  transport_paths FFlFFr.
  exact (Hmerid x).
Defined. (* data: a homotopy *)

(** * 3. The non-dependent eliminator *)

Definition Susp_rec {X Y : Type}
  (H_N H_S : Y) (H_merid : X -> H_N = H_S)
  : Susp X -> Y
  := Pushout_rec (f:=const_tt X) (g:=const_tt X) Y (Unit_ind H_N) (Unit_ind H_S) H_merid.

Global Arguments Susp_rec {X Y}%_type_scope H_N H_S H_merid%_function_scope _.

Definition Susp_rec_beta_merid {X Y : Type}
  {H_N H_S : Y} {H_merid : X -> H_N = H_S} (x:X)
  : ap (Susp_rec H_N H_S H_merid) (merid x) = H_merid x.
Proof.
  srapply Pushout_rec_beta_pglue.
Defined. (* data: a path *)

Definition Susp_rec_beta_zigzag {X Y : Type}
  {H_N H_S : Y} {H_merid : X -> H_N = H_S} (x x' : X)
  : ap (Susp_rec H_N H_S H_merid) (merid x @ (merid x')^) = H_merid x @ (H_merid x')^.
Proof.
  lhs napply ap_pV.
  exact (Susp_rec_beta_merid x @@ inverse2 (Susp_rec_beta_merid x')).
Defined. (* data: a path *)

(** A variant of [Susp_ind_FlFr] specifically for two functions both defined using [Susp_rec]. *)
Definition Susp_rec_homotopic {X Y : Type} (N S N' S' : Y)
  (f : X -> N = S) (f' : X -> N' = S')
  (p : N = N') (q : S = S') (H : forall x, f x @ q = p @ f' x)
  : Susp_rec N S f == Susp_rec N' S' f'.
Proof.
  snapply Susp_ind_FlFr.
  - exact p.
  - exact q.
  - intro x.
    lhs napply (Susp_rec_beta_merid x @@ 1).
    rhs napply (1 @@ Susp_rec_beta_merid x).
    apply H.
Defined. (* data: a homotopy *)

(** And the special case where the two functions agree definitionally on [North] and [South]. *)
Definition Susp_rec_homotopic' {X Y : Type} (N S : Y)
  (f g : X -> N = S) (H : f == g)
  : Susp_rec N S f == Susp_rec N S g.
Proof.
  snapply Susp_rec_homotopic.
  1, 2: reflexivity.
  intro x; apply equiv_p1_1q, H.
Defined. (* data: a homotopy *)

(** * 4. Eta rules *)

(** The eta-rule for suspension states that any function out of a suspension is equal to one defined by [Susp_ind] in the obvious way. We give it first in a weak form, producing just a pointwise equality, and then turn this into an actual equality using [Funext]. *)
Definition Susp_ind_eta_homotopic {X : Type} {P : Susp X -> Type} (f : forall y, P y)
  : f == Susp_ind P (f North) (f South) (fun x => apD f (merid x)).
Proof.
  unfold pointwise_paths. refine (Susp_ind _ 1 1 _).
  intros x.
  refine (transport_paths_FlFr_D
    (g := Susp_ind P (f North) (f South) (fun x : X => apD f (merid x)))
    _ _ @ _); simpl.
  apply moveR_pM.
  apply equiv_p1_1q.
  apply ap, inverse. exact (Susp_ind_beta_merid _ _ _ _ _).
Defined. (* data: a homotopy *)

Definition Susp_rec_eta_homotopic {X Y : Type} (f : Susp X -> Y)
  : f == Susp_rec (f North) (f South) (fun x => ap f (merid x)).
Proof.
  snapply Susp_ind_FlFr.
  1, 2: reflexivity.
  intro x.
  apply equiv_p1_1q.
  exact (Susp_rec_beta_merid _)^.
Defined. (* data: a homotopy *)

Definition Susp_ind_eta `{Funext}
  {X : Type} {P : Susp X -> Type} (f : forall y, P y)
  : f = Susp_ind P (f North) (f South) (fun x => apD f (merid x))
  := path_forall _ _ (Susp_ind_eta_homotopic f).

Definition Susp_rec_eta `{Funext} {X Y : Type} (f : Susp X -> Y)
  : f = Susp_rec (f North) (f South) (fun x => ap f (merid x))
  := path_forall _ _ (Susp_rec_eta_homotopic f).

(** * 5. Examples *)

Example north_pushl (X : Type) : @North X = pushl tt := idpath.

Example merid_pglue {X : Type} (x : X) : merid x = pglue x := idpath.

(** The eliminators compute on the poles. *)
Example Susp_ind_north {X : Type} (P : Susp X -> Type) (H_N : P North)
  (H_S : P South) (H_merid : forall x : X, merid x # H_N = H_S)
  : Susp_ind P H_N H_S H_merid North = H_N := idpath.

Example Susp_rec_south {X Y : Type} (H_N H_S : Y) (H_merid : X -> H_N = H_S)
  : Susp_rec H_N H_S H_merid South = H_S := idpath.

Example Susp_rec_homotopic_north {X Y : Type} (N S N' S' : Y)
  (f : X -> N = S) (f' : X -> N' = S') (p : N = N') (q : S = S')
  (H : forall x, f x @ q = p @ f' x)
  : Susp_rec_homotopic N S N' S' f f' p q H North = p := idpath.

Example Susp_rec_eta_homotopic_north {X Y : Type} (f : Susp X -> Y)
  : Susp_rec_eta_homotopic f North = idpath := idpath.
