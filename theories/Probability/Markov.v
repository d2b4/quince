(** Markov's and Chebyshev's inequalities on a finite probability
    space. The variance of a random variable is the expectation of its
    squared deviation from its mean. The event that [X] is at least [a]
    is decidable, the order of the reals being decidable. If [X ≥ 0]
    and [a > 0], then [a] times the indicator of [X ≥ a] lies below
    [X], so [P (X ≥ a) ≤ E X / a] (Markov). Since [|X - E X| ≥ a]
    implies [(X - E X)² ≥ a²], Markov's inequality for the squared
    deviation gives [P (|X - E X| ≥ a) ≤ Var X / a²] (Chebyshev).

    Original; standard statements.

    Contents:
    1. Variance
    2. Threshold events
    3. Markov's inequality
    4. Chebyshev's inequality

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations OrderedSquares CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Probability Require Import FiniteSpace Expectation.
Local Open Scope hierarchy_scope.

Section Markov.

  (** * 1. Variance *)

  Definition variance `{ua : Univalence} (P : FinProbSpace) (X : random_variable P) : R
    := expect P (fun w => (X w - expect P X) * (X w - expect P X)).

  Example variance_const `{ua : Univalence}
      (P : FinProbSpace) (c : R) : variance P (fun _ => c) = 0.
  Proof.
    unfold variance. rewrite (expect_const P c).
    rewrite (expect_const P ((c - c) * (c - c))). cring_paths.
  Qed.

  Lemma variance_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : FinProbSpace) (X : random_variable P) : 0 ≤ (variance P) X.
  Proof. exact (expect_nonneg P _ (fun w => Rle_0_sqr _)). Qed.

  (** * 2. Threshold events *)

  Definition ev_ge `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : FinProbSpace) (X : random_variable P) (a : R) : event P
    := fun w => if Rle_lt_dec a (X w) then true else false.

  Example ev_ge_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : FinProbSpace) (X : random_variable P) (a : R) (w : fp_outcome P)
    : ev_ge P X a w = if Rle_lt_dec a (X w) then true else false := idpath.

  (** * 3. Markov's inequality *)

  Theorem markov `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : FinProbSpace) (X : random_variable P) (hX : forall w, 0 ≤ X w) (a : R) (ha : 0 < a)
    : prob P (ev_ge P X a) ≤ expect P X / a.
  Proof.
    apply (le_div_of_mult _ _ _ ha).
    rewrite <- expect_indicator, <- expect_scal. apply expect_le. intro w.
      unfold indicator, ev_ge. destruct (Rle_lt_dec a (X w)) as [h | h].
    - exact (Rle_rewrite_l (Rmult_1_r a)^ h).
    - exact (Rle_rewrite_l (ltac:(cring_paths) : 0 = a * 0) (hX w)).
  Qed.

  (** * 4. Chebyshev's inequality *)

  Theorem chebyshev `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : FinProbSpace) (X : random_variable P) (a : R) (ha : 0 < a)
    : prob P (ev_ge P (fun w => Rabs (X w - expect P X)) a) ≤ (variance P) X / (a * a).
  Proof.
    refine (Rle_trans _ _ _ _ (markov P (fun w => (X w - expect P X) * (X w - expect P X))
                                 (fun w => Rle_0_sqr _) (a * a) (Rmult_lt_0_compat _ _ ha ha))).
    apply prob_mono. intro w. unfold ev_ge.
    destruct (Rle_lt_dec a (Rabs (X w - expect P X))) as [h | h]; [| intro e; exact (Empty_rec (false_ne_true e))].
    intros _. destruct (Rle_lt_dec (a * a) ((X w - expect P X) * (X w - expect P X))) as [_ | h'].
    - reflexivity.
    - exact (Empty_rec (Rlt_not_le _ _ h' (sqr_le_of_abs _ _ (Rlt_le_incl _ _ ha) h))).
  Qed.

End Markov.
