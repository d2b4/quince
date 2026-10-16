(** Sub-DCPOs: the elements of a DCPO satisfying a predicate closed
    under directed suprema form a DCPO, and the inclusion is
    Scott-continuous.

    Translated from UniMath.OrderTheory.DCPOs.Examples.SubDCPO
    (Niels van der Weide) into the Coq-HoTT foundation.  The subtype
    partial order reuses [sub_rel] from Preorders.v.

    Contents:
    1. The sub-DCPO [sub_dcpo]
    2. The first projection is Scott-continuous [pr1_sub_scm]

    Layer: OrderTheory.
    Dependencies: Preorders, DirectedSets, DCPOs, ScottContinuous,
    ScottContinuousMaps, HoTT Basics, Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  Preorders DirectedSets DCPOs ScottContinuous ScottContinuousMaps.

Local Open Scope dcpo_scope.

Section SubDCPO.

  Context `{Funext}.
  Context (X : DCPO) (P : hsubtype X).
  Context (HP : forall D : directed_set (dcpo_rel X),
              (forall i, P (ds_map D i)) -> P (dcpo_lub D)).

  (** * 1. The sub-DCPO *)

  Let R : Relation (carrier P) := sub_rel (dcpo_rel X) P.

  Local Instance ishprop_sub_rel_dcpo (a b : carrier P) : IsHProp (R a b).
  Proof.
    unfold R, sub_rel. exact _.
  Qed.

  Lemma antisymm_sub_rel (a b : carrier P) : R a b -> R b a -> a = b.
  Proof.
    intros p q. apply path_sigma_hprop. exact (dcpo_antisymm X _ _ p q).
  Qed.

  Lemma is_monotone_pr1_sub : forall a b : carrier P, R a b -> a.1 ⊑ b.1.
  Proof.
    intros a b p. exact p.
  Qed.

  (** The image of a directed family of the subtype in X. *)
  Definition sub_directed_set (D : directed_set R)
    : directed_set (dcpo_rel X) :=
    Build_directed_set (ds_index D) (fun i => (ds_map D i).1)
      (is_directed_comp pr1 is_monotone_pr1_sub (ds_is_directed D)).

  Definition sub_dcpo_lub (D : directed_set R) : Lub R (ds_map D).
  Proof.
    exists (dcpo_lub (sub_directed_set D);
            HP (sub_directed_set D) (fun i => (ds_map D i).2)).
    split.
    - intro i. exact (lub_is_ub (dcpo_lub_is_least_ub (sub_directed_set D)) i).
    - intros y Hy.
      exact (lub_is_least (dcpo_lub_is_least_ub (sub_directed_set D)) Hy).
  Defined.

  Lemma is_dcpo_sub : is_dcpo R.
  Proof.
    intros I D HD. exact (sub_dcpo_lub (Build_directed_set I D HD)).
  Defined.

  Definition sub_dcpo : DCPO :=
    Build_DCPO (carrier P) R _ antisymm_sub_rel _ is_dcpo_sub.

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

  Example sub_dcpo_lub_pr1 (D : directed_set R)
    : (dcpo_lub (X := sub_dcpo) D).1 = dcpo_lub (sub_directed_set D).
  Proof.
    reflexivity.
  Qed.

End SubDCPO.
