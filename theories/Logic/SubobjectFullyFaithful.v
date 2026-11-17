(** Subobjects along a fully faithful functor [F : C -> D] whose every
    object of [D] is merely an image ([FFOnto] of
    Categories/FullyFaithfulPullbacks.v). The image of a subobject is a
    subobject ([sub_ff]), since [F] keeps monics, and an arrow [h] of
    [C] factors through [M] exactly when [F h] factors through [F M]
    ([factors_ff_iff]): a factor [F c -> F (dom M)] is the image of one
    in [C], and the equation is carried by [fmor_comp]. So [F] keeps
    and reflects the order on subobjects ([sub_ff_le_iff]).

    Original: no source for the proofs; written for the generic model
    of Logic/RegularGeneric.v in a regular category the syntactic
    category embeds into.

    Contents:
    1. Subobjects and factoring
    2. Examples

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Categories Require Import Category Functor FullyFaithful MonicEpi
  FullyFaithfulLimits FullyFaithfulPullbacks.
From Quince.Logic Require Import Subobject SubobjectImage.

Local Open Scope hierarchy_scope.

(** * 1. Subobjects and factoring *)

Section SubFF.

  Context `{Funext} {C D : PreCategory} (E : FFOnto C D).

  Local Notation F := (ffo_functor E).

  Definition sub_ff {a : C} (M : Subobject a) : Subobject (F a)
    := Build_Subobject (F (sub_dom M)) (fmor F (sub_mor M))
         (ff_ismonic F (ffo_ff E) (ffo_surj E) (sub_monic M)).

  Lemma factors_ff_iff {c a : C} (h : hom c a) (M : Subobject a)
    : FactorsThrough (fmor F h) (sub_ff M) <-> FactorsThrough h M.
  Proof.
    split.
    - intros [k p]. revert k p. refine (ff_hom_ind F (ffo_ff E) _ _). intros k p.
      exact (k; (ff_comp_equiv' F (ffo_ff E) k (sub_mor M) h)^-1 p).
    - intros [k p]. exact (fmor F k; ff_comp_equiv' F (ffo_ff E) k (sub_mor M) h p).
  Qed.

  Lemma sub_ff_le_iff {a : C} (M N : Subobject a) : sub_ff M ≤ sub_ff N <-> M ≤ N.
  Proof. exact (factors_ff_iff (sub_mor M) N). Qed.

End SubFF.

(** * 2. Examples *)

Example sub_ff_mor `{Funext} {C D : PreCategory} (E : FFOnto C D) {a : C} (M : Subobject a)
  : sub_mor (sub_ff E M) = fmor (ffo_functor E) (sub_mor M) := idpath.

(** Along the identity, a subobject keeps its domain. *)
Example sub_ff_identity_dom `{Funext} {C : PreCategory} {a : C} (M : Subobject a)
  : sub_dom (sub_ff (ffo_identity C) M) = sub_dom M := idpath.
