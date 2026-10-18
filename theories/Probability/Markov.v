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
    Dependencies: FiniteSpace, Expectation; Reals Axioms, Ring, Order,
    Inequalities, Abs, AbsTriangle; Hierarchy Operations, Notations;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Quince.Probability Require Import FiniteSpace Expectation.
Local Open Scope hierarchy_scope.

Section Markov.

  Context (P : FinProbSpace).

  (** * 1. Variance *)

  Definition variance (X : random_variable P) : R
    := expect P (fun w => (X w - expect P X) * (X w - expect P X)).

  Example variance_const (c : R) : variance (fun _ => c) = 0.
  Proof.
    unfold variance. rewrite (expect_const P c).
    rewrite (expect_const P ((c - c) * (c - c))). ring_paths.
  Qed.

  Lemma variance_nonneg (X : random_variable P) : 0 ≤ variance X.
  Proof. exact (expect_nonneg P _ (fun w => Rle_0_sqr _)). Qed.

  (** * 2. Threshold events *)

  Definition ev_ge (X : random_variable P) (a : R) : event P
    := fun w => if Rle_lt_dec a (X w) then true else false.

  Example ev_ge_unfold (X : random_variable P) (a : R) (w : fp_outcome P)
    : ev_ge X a w = if Rle_lt_dec a (X w) then true else false := idpath.

  (** * 3. Markov's inequality *)

  Lemma le_div_of_mult (x y a : R) (ha : 0 < a) (h : a * x ≤ y) : x ≤ y / a.
  Proof.
    refine (Rle_rewrite_l _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ ha)) h)).
    field_paths. exact (Rlt_Req_neq' _ ha).
  Qed.

  Theorem markov (X : random_variable P) (hX : forall w, 0 ≤ X w) (a : R) (ha : 0 < a)
    : prob P (ev_ge X a) ≤ expect P X / a.
  Proof.
    apply (le_div_of_mult _ _ _ ha).
    rewrite <- expect_indicator, <- expect_scal. apply expect_le. intro w.
      unfold indicator, ev_ge. destruct (Rle_lt_dec a (X w)) as [h | h].
    - exact (Rle_rewrite_l (Rmult_1_r a)^ h).
    - exact (Rle_rewrite_l (ltac:(ring_paths) : 0 = a * 0) (hX w)).
  Qed.

  (** * 4. Chebyshev's inequality *)

  Lemma sqr_le_of_abs (a d : R) (ha : 0 ≤ a) (h : a ≤ Rabs d) : a * a ≤ d * d.
  Proof.
    refine (Rle_rewrite_r ((Rabs_mult d d)^ @ Rabs_pos_eq _ (Rle_0_sqr d)) _).
    exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ ha h)
             (Rmult_le_compat_l _ _ _ (Rabs_pos d) h)).
  Qed.

  Theorem chebyshev (X : random_variable P) (a : R) (ha : 0 < a)
    : prob P (ev_ge (fun w => Rabs (X w - expect P X)) a) ≤ variance X / (a * a).
  Proof.
    refine (Rle_trans _ _ _ _ (markov (fun w => (X w - expect P X) * (X w - expect P X))
                                 (fun w => Rle_0_sqr _) (a * a) (Rmult_lt_0_compat _ _ ha ha))).
    apply prob_mono. intro w. unfold ev_ge.
    destruct (Rle_lt_dec a (Rabs (X w - expect P X))) as [h | h]; [| intro e; exact (Empty_rec (false_ne_true e))].
    intros _. destruct (Rle_lt_dec (a * a) ((X w - expect P X) * (X w - expect P X))) as [_ | h'].
    - reflexivity.
    - exact (Empty_rec (Rlt_not_le _ _ h' (sqr_le_of_abs _ _ (Rlt_le_incl _ _ ha) h))).
  Qed.

End Markov.
