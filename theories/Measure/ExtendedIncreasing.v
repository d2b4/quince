(** Increasing sequences of non-negative reals and their suprema in
    [[0, ∞]]. On non-negative reals [of_real] reflects the order and is
    injective, so a statement about [of_real x] and [of_real y] is one
    about [x] and [y]. An increasing sequence of non-negative reals
    converges to [l] exactly when [of_real l] is the supremum of its
    terms, the second direction under excluded middle. Through these, a
    law of a measure valued in [[0, ∞]] gives the same law of a finite
    measure.

    Original; Folland, *Real Analysis*, section 2.2, for the statements.

    Contents:
    1. Order reflection
    2. Increasing real sequences

    Layer: Measure.
    Dependencies: ExtendedReal, ExtendedSup, ExtendedSeries; Analysis
    Sequences, LimitOrder, MonotoneConvergence; Numbers Linarith; Reals Axioms, Ring, Order,
    Inequalities, Abs, Dist; Hierarchy Operations, Notations, Orders,
    OrderedRing; HoTT Basics, Types, Truncations, ExcludedMiddle,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist.
From Quince.Analysis Require Import Sequences LimitOrder MonotoneConvergence.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedReal ExtendedSup ExtendedSeries.

Local Open Scope hierarchy_scope.

(** * 1. Order reflection *)

Lemma of_real_le_reflect (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (p : of_real x ≤ of_real y)
  : x ≤ y.
Proof. rewrite (of_real_fin x hx), (of_real_fin y hy) in p. exact p. Qed.

Lemma of_real_inj (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : of_real x = of_real y) : x = y.
Proof. rewrite (of_real_fin x hx), (of_real_fin y hy) in e. exact (fin_inj x y hx hy e). Qed.

(** * 2. Increasing real sequences *)

Section Increasing.

  Context `{Funext} `{ExcludedMiddle}.

  Lemma increasing_le_add (a : nat -> R) (inc : forall n, a n ≤ a (S n)) (N k : nat)
    : a N ≤ a (k + N)%nat.
  Proof.
    induction k as [| k IH]; [exact (Rle_refl _) |]. exact (Rle_trans _ _ _ IH (inc _)).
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
      pose proof (Un_growing_le a inc N n p). pose proof (below n).
      unfold Rdist. rewrite Rabs_minus_sym, (Rabs_pos_eq (l - a n)); linarith.
    - assert (h : forall n, a n ≤ l - eps).
      { intros n. destruct (Rle_lt_dec (a n) (l - eps)) as [q | q]; [exact q |].
        exact (Empty_rec (nw (tr (n; q)))). }
      assert (l' : 0 ≤ l - eps) by exact (Rle_trans _ _ _ (ha 0%nat) (h 0%nat)).
      pose proof (least (fin (l - eps) l')
                    (fun n => transport (fun w => w ≤ _) (of_real_fin _ (ha n))^ (h n))) as r.
      rewrite (of_real_fin l hl) in r. change (l ≤ l - eps) in r.
      exact (Empty_rec (Rlt_not_le _ _ (ltac:(linarith) : l - eps < l) r)).
  Qed.

End Increasing.
