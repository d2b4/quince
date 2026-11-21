(** The least fixpoint as a Scott-continuous map: on the function space
    of a pointed DCPO, the assignment f ↦ least fixpoint of f is itself
    Scott-continuous, being the supremum of the maps f ↦ fⁿ(⊥).

    Translated from UniMath.OrderTheory.DCPOs.FixpointTheorems.LeastFixpoint
    (Niels van der Weide), section 3, into the Coq-HoTT foundation;
    upstream credits the construction to the proof of Theorem 1.2.17
    of Barendregt's "The Lambda Calculus, its Syntax and Semantics".
    Sections 1 and 2 are in LeastFixpoint.v.

    Contents:
    1. Iteration on a point as a Scott-continuous map [iterate_on_pt]
    2. Iteration as a map of the function space [iterate_scm]
    3. The chain f ↦ fⁿ(⊥) and its supremum [least_fixpoint_scm]
    4. The supremum computes the least fixpoint

    Layer: OrderTheory.

    Provenance: UniMath; module
    UniMath.OrderTheory.DCPOs.FixpointTheorems.LeastFixpoint (section 3);
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 251 upstream lines;
    adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.OrderTheory Require Import
  DirectedSets DCPOs ScottContinuousMaps ProductDCPO
  ExponentialDCPO LeastFixpoint.

Local Open Scope dcpo_scope.

Section LeastFixpointMap.

  Context `{Funext} (X : PointedDCPO).

  Let F : DCPO := funspace_dcpo X X.

  (** * 1. Iteration on a point *)

  Fixpoint iterate_on_pt (n : nat) : ScottContinuousMap (X × F) X :=
    match n with
    | O => pr1_scm
    | S n => ⟨ eval_scm X X , pr2_scm ⟩ · iterate_on_pt n
    end.

  Lemma iterate_on_pt_fun_pt (n : nat) (f : F) (x : X)
    : iterate_on_pt n (f x, f) = f (iterate_on_pt n (x, f)).
  Proof.
    revert x. induction n as [|n IH]; intro x.
    - reflexivity.
    - exact (IH (f x)).
  Qed.

  (** * 2. Iteration as a map of the function space *)

  Definition iterate_scm (n : nat) : ScottContinuousMap F F :=
    lam_scm (iterate_on_pt n).

  Lemma iterate_scm_S (n : nat) (f : F) (x : X)
    : iterate_scm (S n) f x = f (iterate_scm n f x).
  Proof.
    exact (iterate_on_pt_fun_pt n f x).
  Qed.

  (** * 3. The chain and its supremum *)

  Definition least_fixpoint_on_N (n : nat) : ScottContinuousMap F X :=
    ⟨ const_scm F (pdcpo_bottom X) , iterate_scm n ⟩ · eval_scm X X.

  Lemma least_fixpoint_on_N_le_S (n : nat)
    : scm_rel F X (least_fixpoint_on_N n) (least_fixpoint_on_N (S n)).
  Proof.
    intro f.
    exact (scm_monotone (iterate_on_pt n)
             (x := (pdcpo_bottom X, f)) (y := (f (pdcpo_bottom X), f))
             (pdcpo_is_bottom X _, reflexivity f)).
  Qed.

  Definition least_fixpoint_chain : DirectedSet (dcpo_rel (funspace_dcpo F X)) :=
    nat_directed_set least_fixpoint_on_N least_fixpoint_on_N_le_S.

  Definition least_fixpoint_scm : ScottContinuousMap F X :=
    dcpo_lub least_fixpoint_chain.

  (** * 4. The supremum computes the least fixpoint *)

  Lemma least_fixpoint_on_N_eq (f : ScottContinuousMap X X) (n : nat)
    : least_fixpoint_on_N n f = bot_iteration_map f n.
  Proof.
    induction n as [|n IH].
    - reflexivity.
    - exact (iterate_on_pt_fun_pt n f (pdcpo_bottom X) @ ap f IH).
  Qed.

  Theorem least_fixpoint_scm_eq (f : ScottContinuousMap X X)
    : least_fixpoint_scm f = least_fixpoint f.
  Proof.
    refine (dcpo_lub_eq_cofinal
              (D := app_scm_directed_set F X least_fixpoint_chain f)
              (D' := bot_iteration_directed_set f) _ _).
    - intro n. exists n. exact (eq_to_le_dcpo (least_fixpoint_on_N_eq f n)).
    - intro n. exists n. exact (eq_to_le_dcpo (least_fixpoint_on_N_eq f n)^).
  Qed.

End LeastFixpointMap.
