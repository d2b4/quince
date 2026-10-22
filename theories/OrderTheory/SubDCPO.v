(** Sub-DCPOs: the elements of a DCPO satisfying a predicate closed
    under directed suprema form a DCPO, and the inclusion is
    Scott-continuous.  Also the DCPO structure transported along an
    equivalence of carriers, which lets a sub-DCPO of a function space
    be presented on a record instead of a sigma type.

    Translated from UniMath.OrderTheory.DCPOs.Examples.SubDCPO
    (Niels van der Weide) into the Coq-HoTT foundation.  The subtype
    partial order reuses [sub_rel] from Preorders.v.  Section 3 is
    original.

    Contents:
    1. The sub-DCPO [sub_dcpo]
    2. The first projection is Scott-continuous [pr1_sub_scm]
    3. Transport along an equivalence of carriers [equiv_dcpo]

    Layer: OrderTheory.
    Dependencies: Preorders, DirectedSets, DCPOs, ScottContinuous,
    ScottContinuousMaps; Hierarchy Subsets; HoTT Basics, Types,
    Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Subsets.
From Quince.OrderTheory Require Import
  Preorders DirectedSets LeastUpperBounds DCPOs ScottContinuous
  ScottContinuousMaps.

Local Open Scope dcpo_scope.

Section SubDCPO.

  Context `{Funext}.
  Context (X : DCPO) (P : X -> HProp).
  Context (HP : forall D : DirectedSet (dcpo_rel X),
              (forall i, P (ds_map D i)) -> P (dcpo_lub D)).

  (** * 1. The sub-DCPO *)

  Let R : Relation (subset_carrier P) := sub_rel (dcpo_rel X) P.

  Local Instance ishprop_sub_rel_dcpo (a b : subset_carrier P) : IsHProp (R a b).
  Proof.
    unfold R, sub_rel. exact _.
  Qed.

  Lemma antisymm_sub_rel (a b : subset_carrier P) : R a b -> R b a -> a = b.
  Proof.
    intros p q. apply path_sigma_hprop. exact (dcpo_antisymm X _ _ p q).
  Qed.

  Lemma is_monotone_pr1_sub : forall a b : subset_carrier P, R a b -> a.1 ⊑ b.1.
  Proof.
    intros a b p. exact p.
  Qed.

  (** The image of a directed family of the subtype in X. *)
  Definition sub_directed_set (D : DirectedSet R)
    : DirectedSet (dcpo_rel X) :=
    Build_DirectedSet (ds_index D) (fun i => (ds_map D i).1)
      (is_directed_comp pr1 is_monotone_pr1_sub (ds_is_directed D)).

  Definition sub_dcpo_lub (D : DirectedSet R) : Lub R (ds_map D).
  Proof.
    exists (dcpo_lub (sub_directed_set D);
            HP (sub_directed_set D) (fun i => (ds_map D i).2)).
    split.
    - intro i. exact (lub_is_ub (dcpo_lub_is_least_ub (sub_directed_set D)) i).
    - intros y Hy.
      exact (lub_is_least (dcpo_lub_is_least_ub (sub_directed_set D)) Hy).
  Defined. (* data: its value is computed with *)

  Lemma is_dcpo_sub : is_dcpo R.
  Proof.
    intros I D HD. exact (sub_dcpo_lub (Build_DirectedSet I D HD)).
  Defined. (* data: the least upper bounds, which later proofs reduce *)

  Definition sub_dcpo : DCPO :=
    make_dcpo (subset_carrier P) R _ antisymm_sub_rel _ is_dcpo_sub.

  (** * 2. The first projection is Scott-continuous *)

  Lemma is_scott_continuous_pr1_sub
    : is_scott_continuous (pr1 : sub_dcpo -> X).
  Proof.
    apply (is_scott_continuous_chosen_lub (pr1 : sub_dcpo -> X)
             is_monotone_pr1_sub).
    intro D. reflexivity.
  Qed.

  Definition pr1_sub_scm : ScottContinuousMap sub_dcpo X :=
    Build_ScottContinuousMap (pr1 : sub_dcpo -> X) is_scott_continuous_pr1_sub.

  Example sub_dcpo_lub_pr1 (D : DirectedSet R)
    : (dcpo_lub (X := sub_dcpo) D).1 = dcpo_lub (sub_directed_set D).
  Proof.
    reflexivity.
  Qed.

End SubDCPO.

(** * 3. Transport along an equivalence of carriers *)

Section EquivDCPO.

  Context `{Funext} (X : DCPO) {Y : Type} (e : Y <~> X).

  (** The order of [X] pulled back along [e]. *)
  Definition equiv_rel : Relation Y := fun a b => e a ⊑ e b.

  Local Instance preorder_equiv_rel : PreOrder equiv_rel.
  Proof.
    constructor.
    - intro a. exact (reflexivity (e a)).
    - intros a b c p q. exact (transitivity (x := e a) p q).
  Qed.

  Local Instance ishprop_equiv_rel (a b : Y) : IsHProp (equiv_rel a b).
  Proof.
    unfold equiv_rel. exact _.
  Qed.

  Lemma antisymm_equiv_rel (a b : Y) : equiv_rel a b -> equiv_rel b a -> a = b.
  Proof.
    intros p q. apply (equiv_inj e). exact (dcpo_antisymm X _ _ p q).
  Qed.

  (** The image in [X] of a directed family of [Y]. *)
  Definition equiv_directed_set (D : DirectedSet equiv_rel)
    : DirectedSet (dcpo_rel X) :=
    Build_DirectedSet (ds_index D) (fun i => e (ds_map D i))
      (is_directed_comp e (fun a b p => p) (ds_is_directed D)).

  Definition equiv_dcpo_lub (D : DirectedSet equiv_rel) : Lub equiv_rel (ds_map D).
  Proof.
    exists (e^-1 (dcpo_lub (equiv_directed_set D))).
    split.
    - intro i. unfold equiv_rel.
      refine (transport (fun z => _ ⊑ z) (eisretr e _)^ _).
      exact (le_dcpo_lub (equiv_directed_set D) i).
    - intros y Hy. unfold equiv_rel.
      refine (transport (fun z => z ⊑ _) (eisretr e _)^ _).
      exact (dcpo_lub_le (equiv_directed_set D) Hy).
  Defined. (* data: its value is computed with *)

  Lemma is_dcpo_equiv : is_dcpo equiv_rel.
  Proof.
    intros I D HD. exact (equiv_dcpo_lub (Build_DirectedSet I D HD)).
  Defined. (* data: the least upper bounds, which later proofs reduce *)

  Definition equiv_dcpo : DCPO :=
    make_dcpo Y equiv_rel _ antisymm_equiv_rel _ is_dcpo_equiv.

  Example equiv_dcpo_lub_eq (D : DirectedSet (dcpo_rel equiv_dcpo))
    : e (dcpo_lub D) = dcpo_lub (equiv_directed_set D).
  Proof.
    exact (eisretr e _).
  Qed.

End EquivDCPO.
