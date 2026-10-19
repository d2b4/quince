(** Lower limits in [[0, ∞]] of real sequences. A value strictly below
    the supremum of a sequence is strictly below one of its terms, under
    excluded middle. For a real sequence [a] eventually above [L - ε] for
    every [ε > 0], in particular one converging to [L], the lower limit
    of [of_real (a n)] is at least [of_real L]: [m / (m + 1)] times
    [of_real L] lies below the infimum of a tail (ExtendedScaling).
    Conversely, when [of_real L] is at most the lower limit of the
    non-negative [a], every [L - ε] is eventually below [a]. An
    increasing sequence of non-negative reals converges to [l] exactly
    when [of_real l] is the supremum of its terms.

    Original; Folland, *Real Analysis*, section 2.2 (lower limits, as
    used in Fatou's lemma 2.18 and the dominated convergence theorem
    2.24), for the statements.

    Contents:
    1. Suprema and terms
    2. Lower limits of real sequences
    3. Increasing real sequences

    Layer: Measure.
    Dependencies: IntegralScaling, LebesgueHalfLine, SimpleRep,
    SimpleFunction, MeasurableExtended, ExtendedSupSet, ExtendedScaling,
    ExtendedReal, ExtendedSup, ExtendedSeries; Analysis Sequences,
    LimitOrder;
    Numbers Linarith; Reals Axioms, Ring, Order, Inequalities, Abs, Dist;
    Hierarchy Operations, Notations, Orders, OrderedRing; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist.
From Quince.Analysis Require Import Sequences LimitOrder.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedReal ExtendedSup ExtendedSeries ExtendedSupSet
  ExtendedScaling MeasurableExtended SimpleFunction SimpleRep LebesgueHalfLine IntegralScaling.

Local Open Scope hierarchy_scope.

Section Limits.

  Context `{Funext} `{ExcludedMiddle}.

  (** * 1. Suprema and terms *)

  Lemma lt_sup_seq (w : nat -> ennreal) (a : ennreal) (h : ~ (sup_seq w ≤ a))
    : merely {n : nat & ~ (w n ≤ a)}.
  Proof.
    destruct (LEM (merely {n : nat & ~ (w n ≤ a)}) _) as [p | p]; [exact p |].
    apply Empty_rec, h, sup_seq_le. intros n.
    destruct (LEM (w n ≤ a) _) as [q | q]; [exact q |].
    exact (Empty_rec (p (tr (n; q)))).
  Qed.

  Lemma lt_inf_e (w : nat -> ennreal) (a : ennreal) (h : ~ (inf_e w ≤ a)) (k : nat)
    : ~ (w k ≤ a).
  Proof. intros q. exact (h (transitivity (inf_e_le w k) q)). Qed.

  Example lt_sup_seq_const (a : ennreal) (h : ~ (a ≤ 0)) : merely {n : nat & ~ ((fun _ => a) n ≤ 0)}.
  Proof. refine (lt_sup_seq _ 0 _). rewrite sup_seq_const. exact h. Qed.

  (** * 2. Lower limits of real sequences *)

  Theorem of_real_le_liminf (a : nat -> R) (L : R)
    (h : forall eps, 0 < eps -> merely {N : nat & forall k, L - eps ≤ a (k + N)%nat})
    : of_real L ≤ liminf_e (fun n => of_real (a n)).
  Proof.
    destruct (Rle_lt_dec L 0) as [l | l].
    { rewrite (of_real_nonpos L l). exact (zero_le _). }
    apply le_of_frac. intros m.
    pose (eps := L * / INR (S m)).
    assert (pe : 0 < eps) by exact (Rmult_lt_0_compat _ _ l (Rinv_pos _ (INR_S_pos m))).
    assert (e : (frac m).1 * L = L - eps) by (unfold eps; rewrite frac_eq; ring_paths).
    rewrite <- of_real_scale, e.
    pose proof (h eps pe) as hN. strip_truncations. destruct hN as [N hN].
    refine (transitivity _ (le_sup_seq _ N)).
    apply le_inf_e. intros k. exact (of_real_le _ _ (hN k)).
  Qed.

  Corollary of_real_le_liminf_cv (a : nat -> R) (L : R) (c : Un_cv a L)
    : of_real L ≤ liminf_e (fun n => of_real (a n)).
  Proof.
    apply of_real_le_liminf. intros eps pe.
    pose proof (c eps pe) as cN. strip_truncations. destruct cN as [N cN].
    refine (tr (N; fun k => _)).
    pose proof (cN (k + N)%nat (leq_add_l _ _)) as d. unfold Rdist in d.
    pose proof (Rle_abs (L - a (k + N)%nat)) as q. rewrite Rabs_minus_sym in q.
    apply Rlt_le_incl. linarith.
  Qed.

  Theorem liminf_ge_of_real (a : nat -> R) (ha : forall n, 0 ≤ a n) (L : R)
    (h : of_real L ≤ liminf_e (fun n => of_real (a n))) (eps : R) (pe : 0 < eps)
    : merely {N : nat & forall k, L - eps < a (k + N)%nat}.
  Proof.
    destruct (Rle_lt_dec 0 (L - eps)) as [l | l].
    2: { refine (tr (0%nat; fun k => _)). pose proof (ha (k + 0)%nat). linarith. }
    assert (s : ~ (liminf_e (fun n => of_real (a n)) ≤ of_real (L - eps))).
    { intros q. pose proof (transitivity h q) as r.
      assert (hL : 0 ≤ L) by linarith.
      rewrite (of_real_fin _ l), (of_real_fin L hL) in r.
      change (L ≤ L - eps) in r. linarith. }
    pose proof (lt_sup_seq _ _ s) as t. strip_truncations. destruct t as [N t].
    refine (tr (N; fun k => _)).
    pose proof (lt_inf_e _ _ t k) as r.
    destruct (Rle_lt_dec (a (k + N)%nat) (L - eps)) as [q | q]; [| exact q].
    exact (Empty_rec (r (of_real_le _ _ q))).
  Qed.

  (** * 3. Increasing real sequences *)

  Lemma increasing_le_add (a : nat -> R) (inc : forall n, a n ≤ a (S n)) (N k : nat)
    : a N ≤ a (k + N)%nat.
  Proof.
    induction k as [| k IH]; [exact (Rle_refl _) |]. exact (Rle_trans _ _ _ IH (inc _)).
  Qed.

  Lemma increasing_le (a : nat -> R) (inc : forall n, a n ≤ a (S n)) (N n : nat)
    (p : (N <= n)%nat)
    : a N ≤ a n.
  Proof.
    destruct (equiv_leq_add N n p) as [k e]. destruct e. exact (increasing_le_add a inc N k).
  Qed.

  (** An increasing sequence of non-negative reals with limit [l] has
      supremum [l] in [[0, ∞]], and conversely. *)
  Theorem is_sup_of_real_cv (a : nat -> R) (ha : forall n, 0 ≤ a n)
    (inc : forall n, a n ≤ a (S n)) (l : R) (c : Un_cv a l)
    : is_sup (fun n => of_real (a n)) (of_real l).
  Proof.
    assert (below : forall N, a N ≤ l).
    { intro N. exact (Un_cv_ge_const _ l _ (Un_cv_shift _ l N c) (increasing_le_add a inc N)). }
    assert (hl : 0 ≤ l) by exact (Rle_trans _ _ _ (ha 0%nat) (below 0%nat)).
    rewrite (of_real_fin l hl). split.
    - intros n. rewrite (of_real_fin _ (ha n)). exact (below n).
    - intros [[y hy] | []] ht; [| exact tt].
      refine (Un_cv_le_const _ l y c (fun n => _)).
      pose proof (ht n) as hn. rewrite (of_real_fin _ (ha n)) in hn. exact hn.
  Qed.

  Theorem cv_of_is_sup_of_real (a : nat -> R) (ha : forall n, 0 ≤ a n)
    (inc : forall n, a n ≤ a (S n)) (l : R) (hl : 0 ≤ l)
    (s : is_sup (fun n => of_real (a n)) (of_real l))
    : Un_cv a l.
  Proof.
    destruct s as [ub least].
    assert (below : forall n, a n ≤ l).
    { intros n. pose proof (ub n) as q. rewrite (of_real_fin _ (ha n)), (of_real_fin l hl) in q.
      exact q. }
    intros eps pe.
    destruct (LEM (merely {N : nat & l - eps < a N}) _) as [w | nw].
    - strip_truncations. destruct w as [N hN]. refine (tr (N; fun n p => _)).
      pose proof (increasing_le a inc N n p). pose proof (below n).
      unfold Rdist. rewrite Rabs_minus_sym, (Rabs_pos_eq (l - a n)); linarith.
    - assert (h : forall n, a n ≤ l - eps).
      { intros n. destruct (Rle_lt_dec (a n) (l - eps)) as [q | q]; [exact q |].
        exact (Empty_rec (nw (tr (n; q)))). }
      pose proof (least (of_real (l - eps)) (fun n => of_real_le _ _ (h n))) as r.
      assert (l' : 0 ≤ l - eps) by exact (Rle_trans _ _ _ (ha 0%nat) (h 0%nat)).
      rewrite (of_real_fin _ l'), (of_real_fin l hl) in r. change (l ≤ l - eps) in r.
      exact (Empty_rec (Rlt_not_le _ _ (ltac:(linarith) : l - eps < l) r)).
  Qed.

End Limits.
