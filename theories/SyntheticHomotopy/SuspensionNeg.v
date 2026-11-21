(** The negation map on a suspension, exchanging the poles and
    reversing the meridians: an involution, so an equivalence; on a
    double suspension the suspension of negation is negation; and
    negation is natural in the suspended type.

    Re-proved from Coq-HoTT (commit fd312335), module
    Homotopy.Suspension, lines 589–end; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); the rest of it is
    Hierarchy/Suspension and SyntheticHomotopy/SuspensionFunctor.

    Contents:
    1. The negation map
    2. Examples

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Suspension (lines 589–end:
    susp_neg, susp_neg_inv, isequiv_susp_neg, equiv_susp_neg, susp_neg_stable,
    susp_neg_natural); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 65
    upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.

Local Open Scope path_scope.

(** * 1. The negation map *)

(** The negation map on the suspension is defined by sending [North] to [South] and vice versa, and acting by flipping on the meridians. *)
Definition susp_neg (A : Type) : Susp A -> Susp A
  := Susp_rec South North (fun a => (merid a)^).

(** The negation map is an involution. *)
Definition susp_neg_inv (A : Type) : susp_neg A o susp_neg A == idmap.
Proof.
  snapply Susp_ind_FFlr.
  1, 2: reflexivity.
  intro a.
  apply equiv_p1_1q.
  lhs napply ap.
  1: snapply Susp_rec_beta_merid.
  lhs napply (ap_V _ (merid a)).
  lhs napply ap.
  1: snapply Susp_rec_beta_merid.
  napply inv_V.
Defined. (* data: a homotopy *)

#[export] Instance isequiv_susp_neg (A : Type) : IsEquiv (susp_neg A)
  := isequiv_involution (susp_neg A) (susp_neg_inv A).

Definition equiv_susp_neg (A : Type) : Susp A <~> Susp A
  := Build_Equiv _ _ (susp_neg A) _.

(** By using the suspension functor, we can also define another negation map on [Susp (Susp A))]. It turns out these are homotopic. *)
Definition susp_neg_stable (A : Type)
  : functor_susp (susp_neg A) == susp_neg (Susp A).
Proof.
  snapply Susp_ind_FlFr; simpl.
  - exact (merid North).
  - exact (merid South)^.
  - intro x.
    lhs napply whiskerR.
    1: napply functor_susp_beta_merid.
    rhs napply whiskerL.
    2: napply Susp_rec_beta_merid.
    revert x; snapply Susp_ind_FlFr; simpl.
    + exact (concat_pV _ @ (concat_pV _)^).
    + reflexivity.
    + intro a.
      lhs napply concat_p1.
      lhs napply (ap_compose _ (fun y => merid y @ _) (merid a)).
      lhs napply ap.
      1: napply Susp_rec_beta_merid.
      simpl.
      generalize (merid a) as p.
      generalize (@South A) as s.
      intros s p; destruct p.
      simpl.
      symmetry.
      lhs napply concat_p1.
      apply concat_pV.
Defined. (* data: a homotopy *)

(** [susp_neg] is a natural equivalence on the suspension functor. *)
Definition susp_neg_natural {A B : Type} (f : A -> B)
  : susp_neg B o functor_susp f == functor_susp f o susp_neg A.
Proof.
  snapply Susp_ind_FFlFFr.
  1, 2: reflexivity.
  intro a.
  apply equiv_p1_1q.
  lhs napply (ap _ (Susp_rec_beta_merid _)).
  rhs napply (ap _ (Susp_rec_beta_merid _)).
  rhs napply (ap_V _ (merid a)).
  rhs napply (ap _ (Susp_rec_beta_merid _)).
  napply Susp_rec_beta_merid.
Defined. (* data: a homotopy *)

(** * 2. Examples *)

(** Negation exchanges the poles. *)
Example susp_neg_north (A : Type) : susp_neg A North = South := idpath.

Example susp_neg_south (A : Type) : susp_neg A South = North := idpath.

Example equiv_susp_neg_apply (A : Type) (x : Susp A)
  : equiv_susp_neg A x = susp_neg A x := idpath.
