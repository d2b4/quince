(** The σ-algebra of the first [n] points of an independent sample in
    any measurable space, and its independence from each later point.
    The intersections of [z k⁻¹(A k)] over [k < n], for measurable
    [A k], form a π-system; on it the finite measures [U ↦ P (U ∩ W)]
    and [U ↦ P U · P W] agree for [W = z j⁻¹(B)] with [n ≤ j], by mutual
    independence; so they agree on the σ-algebra it generates
    ([block_independent]), for which every [z k] with [k < n] is
    measurable ([measurable_block_term]). This is IndependentSelection's
    block for a sample with values in any measurable space [Z], where
    that file takes real random variables.

    As there, Dynkin's theorem at the universe of the generated
    σ-algebra goes through [measure_unique_choice], so this file takes
    [HasTrChoice 0 nat] as a section hypothesis.

    Original; Durrett, *Probability: Theory and Examples*, 5th edition
    (version of January 11, 2019), Theorems 2.1.7 and 2.1.9, pp. 46-47
    (the π-λ route to grouping independent σ-fields), for the route;
    here one block against one later point.

    Contents:
    1. The block events
    2. Independence of a later point
    3. Measurability for the block's σ-algebra

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations BoundedLattice HPropLattice Subsets Update
  Projective CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap FiniteMeasure PiLambda SigmaGenerated
  MeasureUnique.
From Quince.Probability Require Import ProbabilityMeasure FiniteSelection Independence
  IndependentSelection IndependentSample.

Local Open Scope hierarchy_scope.

(** * 1. The block events *)

(** The events [∩ z k⁻¹(A k)] over [k < n], for measurable [A]. *)
Definition block_event {X Z : Type} `{Measurable Z} (z : nat -> X -> Z) (n : nat)
  (U : X -> HProp) : Type
  := {A : nat -> Z -> HProp & ((forall k, is_measurable (A k))
        * (U = sel_inter (fun k => preimage (z k) (A k)) (fun _ => true) n))%type}.

Example block_event_zero {X Z : Type} `{IsSigmaAlgebra Z} (z : nat -> X -> Z)
  : block_event z 0 ⊤
  := ((fun _ => ⊤); ((fun _ => measurable_top), idpath)).

Section Block.

  Global Instance ispisystem_block `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Z : Type} {H1 : Measurable Z} `{H2 : !IsSigmaAlgebra Z} (z : nat -> X -> Z) (n : nat)
      : IsPiSystem (block_event z n).
  Proof.
    intros U V [A [mA eU]] [B [mB eV]].
    refine ((fun k => A k ⊓ B k); ((fun k => measurable_meet _ _ (mA k) (mB k)), _)).
    rewrite eU, eV. exact (sel_inter_meet _ _ _ n).
  Qed.

  Lemma measurable_block_event `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Z : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Z}
      (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k)) (n : nat)
      (U : X -> HProp) (b : block_event z n U) : is_measurable U.
  Proof.
    destruct b as [A [mA e]]. rewrite e.
    exact (measurable_sel_inter _ (fun k => mz k _ (mA k)) _ n).
  Qed.

  (** * 2. Independence of a later point *)

  Lemma block_event_independent `{ua : Univalence}
      {X Z : Type} {H1 : Measurable Z} (P : (X -> HProp) -> R) (z : nat -> X -> Z)
      (hi : IndependentSeq P z) (n : nat) (j : nat) (le : (n <= j)%nat) (B : Z -> HProp)
    (mB : is_measurable B) (U : X -> HProp) (b : block_event z n U)
    : P (U ⊓ preimage (z j) B) = P (preimage (z j) B) * P U.
  Proof.
    set (s := fun _ : nat => true).
    pose proof (leaves_out_ge s n j le) as hj.
    destruct b as [A [mA e]].
    set (A' := update A j B).
    assert (mA' : forall k, is_measurable (A' k)).
    { intros k. unfold A', update. destruct (dec_paths j k) as [q | _]; [destruct q; exact mB | exact (mA k)]. }
    assert (lj : (j < n + S j)%nat) by exact (leq_add_l (S j) n).
    assert (agree : forall k, (k < n + S j)%nat -> sel_drop (sel_with s n j) j k = true
                    -> preimage (z k) (A' k) = preimage (z k) (A k)).
    { intros k _ t. unfold A'. rewrite update_other; [reflexivity |].
      intros q. rewrite <- q in t. unfold sel_drop in t.
      destruct (dec (j = j)) as [_ | c]; [exact (false_ne_true t) | exact (c idpath)]. }
    pose proof (hi A' mA' (sel_with s n j) (n + S j)%nat) as M1.
    pose proof (hi A mA (sel_drop (sel_with s n j) j) (n + S j)%nat) as M0.
    rewrite (sel_inter_drop _ _ j _ (sel_with_at s n j) lj) in M1.
    rewrite (sel_prod_drop _ _ j _ (sel_with_at s n j) lj) in M1.
    rewrite (sel_inter_congr _ _ _ _ agree) in M1.
    rewrite (sel_prod_congr _ (fun k => P (preimage (z k) (A k))) _ _
               (fun k l t => ap P (agree k l t))) in M1.
    rewrite <- M0 in M1.
    rewrite (sel_with_drop _ s n j _ hj (leq_add_r n (S j))), <- e in M1.
    unfold A' in M1. rewrite update_same in M1.
    rewrite M1. apply Rmult_comm.
  Qed.

  Theorem block_independent `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X Z : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      {H1 : Measurable Z} `{H2 : !IsSigmaAlgebra Z} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (z : nat -> X -> Z)
      (mz : forall k, IsMeasurableMap (z k)) (hi : IndependentSeq P z) (n : nat)
      (j : nat) (le : (n <= j)%nat) (B : Z -> HProp)
    (mB : is_measurable B) (U : X -> HProp) (g : measurable_generated (block_event z n) U)
    : P (U ⊓ preimage (z j) B) = P U * P (preimage (z j) B).
  Proof.
    set (W := preimage (z j) B).
    assert (mW : is_measurable W) by exact (mz j B mB).
    assert (pW : 0 ≤ P W) by exact (measure_nonneg W mW).
    pose proof (isfinitemeasure_restrict W mW P) as i1.
    pose proof (isfinitemeasure_scal (P W) pW P) as i2.
    assert (htop : P (⊤ ⊓ W) = P W * P ⊤).
    { rewrite probability_top.
      rewrite meet_top_l. cring_paths. }
    pose proof (measure_unique_choice (fun U => P (U ⊓ W)) (fun U => P W * P U)
                  (block_event z n) (measurable_block_event z mz n)
                  (fun V b => (block_event_independent P z hi n) j le B mB V b) htop U g) as q.
    cbv beta in q. rewrite q. apply Rmult_comm.
  Qed.

  (** * 3. Measurability for the block's σ-algebra *)

  Lemma measurable_block_term `{ua : Univalence}
      {X Z : Type} {H1 : Measurable Z} `{H2 : !IsSigmaAlgebra Z} (z : nat -> X -> Z) (n : nat)
      (k : nat) (lk : (k < n)%nat)
    : @IsMeasurableMap X Z (measurable_generated (block_event z n)) _ (z k).
  Proof.
    intros A mA. apply generated_base.
    set (A' := update (fun _ : nat => ⊤) k A).
    refine (A'; (_, _)).
    - intros j. unfold A', update. destruct (dec_paths k j) as [q | _]; [destruct q; exact mA | exact measurable_top].
    - apply path_subset; intros x a.
      + apply (snd (sel_inter_iff _ _ n x)). intros j _ _. unfold A', update.
        destruct (dec_paths k j) as [q | q]; [destruct q; exact a | exact tt].
      + pose proof (fst (sel_inter_iff _ _ n x) a k lk idpath) as w. cbn in w.
        unfold A' in w. rewrite update_same in w. exact w.
  Qed.

End Block.
