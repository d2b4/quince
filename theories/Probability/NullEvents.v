(** Null events. The union of two null events, and of a sequence of null
    events, is null. A sequence of measurable events whose probabilities
    have bounded partial sums happens infinitely often only on a null
    set (the first Borel-Cantelli lemma, through monotone convergence of
    the partial sums), and off [limsup Uₖ] the events [Uₖ] stop
    happening. Used by Etemadi's strong law of large numbers. A property
    holding off an event of probability zero holds almost everywhere for
    [pmeasure P] ([ae_pmeasure_intro]), the form in which Statistics
    states its almost sure limits.

    Original.

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders
 HPropLattice Subsets RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series MonotoneConvergence.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal ExtendedSeries ExtendedArith Measure
  FiniteMeasure MeasureMonotone AlmostEverywhere.
From Quince.Probability Require Import ProbabilityMeasure BorelCantelli UnionBound
  LebesgueExpectation.

Local Open Scope hierarchy_scope.

Lemma summable_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : nat -> R) (hp : forall k, 0 ≤ p k) (B : R)
  (hB : forall N, sum_range p N ≤ B)
  : {l : R & infinite_sum p l}.
Proof.
  refine (growing_cv _ _ _).
  - intro n. change (sum_range p (S n) ≤ sum_range p (S n) + p (S n)).
    pose proof (hp (S n)). linarith.
  - refine (tr (B; _)). intros y w. strip_truncations. destruct w as [n e].
    rewrite e. exact (hB (S n)).
Qed.

Section NullEvents.

  Lemma limsup_null_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (U : nat -> X -> HProp) (mU : forall k, is_measurable (U k))
    (B : R) (hB : forall N, sum_range (fun k => P (U k)) N ≤ B)
    : P (limsup_event U) = 0.
  Proof.
    assert (hp : forall k, 0 ≤ P (U k)) by (intro k; apply measure_nonneg; exact (mU k)).
    destruct (summable_bounded _ hp B hB) as [l hl].
    exact (borel_cantelli_1 P U mU l hl).
  Qed.

  Lemma null_join `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    (pU : P U = 0) (pV : P V = 0)
    : P (U ⊔ V) = 0.
  Proof.
    pose proof (measure_join_meet P U V mU mV) as e.
    assert (z : 0 ≤ P (U ⊓ V)) by (apply measure_nonneg; exact (measurable_meet U V mU mV)).
    assert (z' : 0 ≤ P (U ⊔ V)) by (apply measure_nonneg; exact (measurable_join U V mU mV)).
    rewrite pU, pV in e. apply Rle_antisym; [| exact z'].
    assert (w : P (U ⊔ V) ≤ P (U ⊔ V) + P (U ⊓ V)) by linarith.
    rewrite e in w. refine (Rle_trans _ _ _ w (transport (fun t => t ≤ 0) _ (Rle_refl 0))).
    cring_paths.
  Qed.

  Lemma null_sup `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (U : nat -> X -> HProp) (mU : forall n, is_measurable (U n))
    (pU : forall n, P (U n) = 0)
    : P (sup U) = 0.
  Proof.
    assert (zs : forall n, sum_f_R0 (fun k => P (U k)) n = 0).
    { induction n as [| n IH].
      - change (0 + P (U 0%nat) = 0). rewrite pU. cring_paths.
      - change (sum_f_R0 (fun k => P (U k)) n + P (U (S n)) = 0). rewrite IH, pU. cring_paths. }
    apply Rle_antisym.
    - exact (prob_sup_le P _ mU 0 (Un_cv_ext _ _ _ (fun n => (zs n)^) (Un_cv_const 0))).
    - apply measure_nonneg. exact (measurable_sup _ mU).
  Qed.

  Lemma eventually_not `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (U : nat -> X -> HProp) (x : X) (hx : ~ limsup_event U x)
    : merely {m : nat & forall k, (m <= k)%nat -> ~ U k x}.
  Proof.
    destruct (LEM (merely {m : nat & ~ sup (fun k => U (m + k)%nat) x}) _) as [w | nw].
    2:{ destruct hx. intro m.
        destruct (LEM (sup (fun k => U (m + k)%nat) x) _) as [s | ns].
        - exact s.
        - destruct (nw (tr (m; ns))). }
    strip_truncations. destruct w as [m hm']. apply tr. exists m. intros k hk u.
    apply hm'. rewrite <- (nat_add_sub_r_cancel hk) in u. exact (tr (k - m; u)).
  Qed.

  (** * Almost surely *)

  (** A property holding off an event of probability zero holds almost
      everywhere for [pmeasure P]; the null event of such a statement
      has probability zero. *)
  Definition ae_pmeasure_intro `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R)
      (Q : X -> Type) (N : X -> HProp) (mN : is_measurable N)
    (pN : P N = 0) (h : forall x, ~ N x -> Q x)
    : ae (pmeasure P) Q
    := Build_ae (pmeasure P) N mN (ap of_real pN @ of_real_zero) h.

  Example ae_pmeasure_intro_null `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R)
      (Q : X -> Type) (N : X -> HProp) (mN : is_measurable N)
    (pN : P N = 0) (h : forall x, ~ N x -> Q x)
    : ae_null (ae_pmeasure_intro P Q N mN pN h) = N := idpath.

  Lemma ae_pmeasure_null `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (Q : X -> Type) (a : ae (pmeasure P) Q) : P (ae_null a) = 0.
  Proof.
    exact (of_real_eq_zero _ (probability_nonneg P _ (ae_measurable a)) (ae_zero a)).
  Qed.

End NullEvents.
