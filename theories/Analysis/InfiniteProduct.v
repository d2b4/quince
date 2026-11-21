(** Products of reals over a range. [prod_range a n] is the product of
    the first [n] terms of a real sequence (Hierarchy/RangeSum). With
    positive factors it is positive, and with factors in [[0, 1]] it is
    at most 1 and decreasing in [n]. A product splits at any index,
    grows with its factors, and is multiplicative termwise. The exponential of a
    sum is the product of the exponentials, and the logarithm of a
    product of positive factors is the sum of their logarithms. If the
    products of a positive sequence tend to zero, so do the products of
    its squares and the products started at any index. A product is
    linear in each factor, and the products of convergent sequences tend
    to the product of the limits. Example: the product of [x, y] is
    [x y].

    Re-proved from FormalML QLearn/infprod ([part_prod_n],
    [part_prod], [pos_part_prod_n], [pos_part_prod], [part_prod_n_S],
    [ln_part_prod_n], [ln_part_prod], [initial_seg_prod],
    [initial_seg_prod2], [part_prod_n_shift], [pos_sq_fun],
    [part_prod_pos_sq_pos], [inf_prod_sq_0], [inf_prod_m_0],
    [inf_prod_n_m_0], [exp_sum_prod_f_R0], [prod_sq_bounded_1],
    [exp_sum], [part_prod_le2]; lines 135-404, 678-690 and 916-1010;
    Koundinya Vajjha, Avraham Shinnar, Barry Trager, Vasily Pestun,
    Nathan Fulton; IBM's FormalML project).
    Changes: one product, [prod_range] over the first [n] terms, with
    the products from [m] those of the shifted sequence, rather than
    [part_prod_n] over an interval and [part_prod] up to an index;
    positivity a hypothesis on a real sequence rather than [posreal]
    values; limits as [Un_cv] rather than Coquelicot's [is_lim_seq];
    [prod_sq_bounded_1], for squares of factors at most [1], as
    [prod_range_le_1] for any factors in [[0, 1]], and [pos_sq_fun]
    written out as [a k * a k]. The
    decrease in [n] for factors in [[0, 1]], the sign from the factors
    below [n] only, linearity in one factor and the limit of products
    are added (original).

    Contents:
    1. Signs and bounds
    2. Splitting
    3. Exponentials and logarithms
    4. Limits
    5. Examples

    Layer: Analysis.

    Provenance: FormalML; module QLearn/infprod (`part_prod_n`, `part_prod`,
    `pos_part_prod_n`, `pos_part_prod`, `part_prod_n_S`, `ln_part_prod_n`,
    `ln_part_prod`, `initial_seg_prod`, `initial_seg_prod2`,
    `part_prod_n_shift`, `pos_sq_fun`, `part_prod_pos_sq_pos`,
    `inf_prod_sq_0`, `inf_prod_m_0`, `inf_prod_n_m_0`, `exp_sum_prod_f_R0`,
    `prod_sq_bounded_1`, `exp_sum`, `part_prod_le2`, lines 1-404, 678-690 and
    916-1010 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 2035
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations RangeSum OrderedSquares CRingTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Analysis Require Import Exp Ln Sequences LimitAlgebra.
Local Open Scope hierarchy_scope.

(** * 1. Signs and bounds *)

Definition prod_range_S (a : nat -> R) (n : nat) : prod_range a (S n) = prod_range a n * a n
  := idpath.

Lemma prod_range_pos `{ua : Univalence}
  (a : nat -> R) (h : forall k, 0 < a k) (n : nat) : 0 < prod_range a n.
Proof.
  induction n as [| n IH]; [exact Rlt_0_1 |]. exact (Rmult_lt_0_compat _ _ IH (h n)).
Qed.

Lemma prod_range_nonneg `{ua : Univalence}
  (a : nat -> R) (h : forall k, 0 ≤ a k) (n : nat) : 0 ≤ prod_range a n.
Proof.
  induction n as [| n IH]; [exact (Rlt_le_incl _ _ Rlt_0_1) |]. exact (Rmult_le_pos _ _ IH (h n)).
Qed.

(** A product with a factor [0] is [0]. *)
Lemma prod_range_zero `{ua : Univalence}
  (a : nat -> R) (j n : nat) (hj : (j < n)%nat) (h0 : a j = 0)
  : prod_range a n = 0.
Proof.
  induction n as [|m IH]; [destruct (not_lt_zero_r _ hj) |].
  rewrite prod_range_S. destruct (leq_succ_dichotomy hj) as [e | l].
  - pose proof (path_nat_succ _ _ e) as e'. destruct e'. rewrite h0. cring_paths.
  - rewrite (IH l). cring_paths.
Qed.

Lemma prod_range_le `{ua : Univalence}
  (a b : nat -> R) (h0 : forall k, 0 ≤ a k) (h : forall k, a k ≤ b k) (n : nat)
  : prod_range a n ≤ prod_range b n.
Proof.
  induction n as [| n IH]; [exact (Rle_refl _) |].
  exact (mult_le_both _ _ _ _ (prod_range_nonneg a h0 n) (h0 n) IH (h n)).
Qed.

Lemma prod_range_le_1 `{ua : Univalence}
  (a : nat -> R) (h0 : forall k, 0 ≤ a k) (h1 : forall k, a k ≤ 1) (n : nat)
  : prod_range a n ≤ 1.
Proof.
  induction n as [| n IH]; [exact (Rle_refl _) |].
  refine (Rle_trans _ _ _ (mult_le_both _ _ _ _ (prod_range_nonneg a h0 n) (h0 n) IH
                             (h1 n)) _).
  rewrite Rmult_1_l. exact (Rle_refl _).
Qed.

Lemma prod_range_decr `{ua : Univalence}
  (a : nat -> R) (h0 : forall k, 0 ≤ a k) (h1 : forall k, a k ≤ 1) (n : nat)
  : prod_range a (S n) ≤ prod_range a n.
Proof.
  rewrite prod_range_S. refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ _ (h1 n)) _).
  - exact (prod_range_nonneg a h0 n).
  - rewrite Rmult_1_r. exact (Rle_refl _).
Qed.

(** Only the factors below [n] need be non-negative. *)
Lemma prod_range_nonneg_lt `{ua : Univalence}
  (a : nat -> R) (N : nat) (h : forall k, (k < N)%nat -> 0 ≤ a k)
  : 0 ≤ prod_range a N.
Proof.
  induction N as [| N IH]; [exact (Rlt_le_incl _ _ Rlt_0_1) |].
  exact (Rmult_le_pos _ _ (IH (fun k lt => h k (leq_succ_r lt))) (h N (leq_refl _))).
Qed.

(** Positive factors below [N] give a positive product. *)
Lemma prod_range_pos_lt `{ua : Univalence}
  (a : nat -> R) (N : nat) (ha : forall i, (i < N)%nat -> 0 < a i)
  : 0 < prod_range a N.
Proof.
  induction N as [| N IH].
  - exact Rlt_0_1.
  - exact (Rmult_lt_0_compat _ _ (IH (fun i p => ha i (leq_succ_r p))) (ha N (leq_refl _))).
Qed.

(** * 2. Splitting *)

(** The first [k + m] terms: the first [m], then [k] more from [m]. *)
Lemma prod_range_split `{ua : Univalence} (a : nat -> R) (k m : nat)
  : prod_range a (k + m) = prod_range a m * prod_range (fun i => a (i + m)%nat) k.
Proof.
  induction k as [| k IH].
  - exact (Rmult_1_r _)^.
  - change (prod_range a (k + m) * a (k + m)%nat
            = prod_range a m * (prod_range (fun i => a (i + m)%nat) k * a (k + m)%nat)).
    rewrite IH. cring_paths.
Qed.

(** [Π_{i<n} (a i c i) = Π_{i<n} a i Π_{i<n} c i]. *)
Lemma prod_range_mult `{ua : Univalence} (a c : nat -> R) (n : nat)
  : prod_range (fun i => a i * c i) n = prod_range a n * prod_range c n.
Proof.
  induction n as [|n IH]; [cbn; cring_paths | rewrite !prod_range_S, IH; cring_paths].
Qed.

Lemma prod_range_sqr `{ua : Univalence} (a : nat -> R) (n : nat)
  : prod_range (fun k => a k * a k) n = prod_range a n * prod_range a n.
Proof. exact (prod_range_mult a a n). Qed.

(** If [p n = a p₁ n + b p₂ n] and [p₁], [p₂] agree with [p] elsewhere,
    then [Π_{k<N} p = a Π_{k<N} p₁ + b Π_{k<N} p₂] for [n < N]. *)
Lemma prod_range_linear `{ua : Univalence} (p p1 p2 : nat -> R) (a b : R) (n : nat)
  (hn : p n = a * p1 n + b * p2 n) (h1 : forall k, k <> n -> p1 k = p k)
  (h2 : forall k, k <> n -> p2 k = p k) (N : nat) (lt : (n < N)%nat)
  : prod_range p N = a * prod_range p1 N + b * prod_range p2 N.
Proof.
  induction N as [| N IH]; [destruct (not_lt_zero_r _ lt) |].
  change (prod_range p N * p N = a * (prod_range p1 N * p1 N) + b * (prod_range p2 N * p2 N)).
  destruct (dec (n = N)) as [e | ne].
  - destruct e.
    assert (q1 : prod_range p1 n = prod_range p n).
    { apply fold_range_ext. intros k l. apply h1. intros q. destruct q. exact (lt_irrefl _ l). }
    assert (q2 : prod_range p2 n = prod_range p n).
    { apply fold_range_ext. intros k l. apply h2. intros q. destruct q. exact (lt_irrefl _ l). }
    rewrite q1, q2, hn. cring_paths.
  - assert (l : (n < N)%nat).
    { pose proof (leq_pred' lt) as l. destruct (dec (n < N)%nat) as [q | q]; [exact q |].
      destruct (ne (leq_antisym l (fst leq_iff_not_gt q))). }
    assert (ne' : N <> n) by (intros q; exact (ne q^)).
    rewrite (IH l), (h1 N ne'), (h2 N ne'). cring_paths.
Qed.

(** * 3. Exponentials and logarithms *)

Lemma exp_sum_range `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (n : nat)
  : exp (sum_range a n) = prod_range (fun k => exp (a k)) n.
Proof. exact (fold_range_hom _ _ _ _ exp exp_0 exp_plus a n). Qed.

Lemma ln_prod_range `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (h : forall k, 0 < a k) (n : nat)
  : ln (prod_range a n) = sum_range (fun k => ln (a k)) n.
Proof.
  induction n as [| n IH]; [exact ln_1 |].
  rewrite prod_range_S, (ln_mult _ _ (prod_range_pos a h n) (h n)), IH. reflexivity.
Qed.

(** * 4. Limits *)

Lemma prod_lim_sqr `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (l : Un_cv (prod_range a) 0)
  : Un_cv (prod_range (fun k => a k * a k)) 0.
Proof.
  refine (Un_cv_ext _ _ _ (fun n => (prod_range_sqr a n)^) _).
  assert (e : 0 * 0 = 0) by cring_paths.
  exact (transport (Un_cv _) e (CV_mult _ _ _ _ l l)).
Qed.

Lemma prod_lim_tail `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (h : forall k, 0 < a k) (l : Un_cv (prod_range a) 0) (m : nat)
  : Un_cv (fun k => prod_range (fun i => a (i + m)%nat) k) 0.
Proof.
  pose proof (prod_range_pos a h m) as p.
  refine (Un_cv_ext (fun k => / prod_range a m * prod_range a (k + m)) _ _ (fun k => _) _).
  - rewrite prod_range_split, Rmult_assoc, (Rinv_l_left _ (Rlt_neq _ p)). exact (Rmult_1_l _).
  - assert (e : / prod_range a m * 0 = 0) by cring_paths.
    exact (transport (Un_cv _) e (CV_scal _ _ _ (Un_cv_shift _ _ m l))).
Qed.

(** The products of convergent sequences tend to the product of the
    limits. *)
Lemma cv_prod_range `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> nat -> R) (l : nat -> R) (N : nat)
  (h : forall k, (k < N)%nat -> Un_cv (u k) (l k))
  : Un_cv (fun m => prod_range (fun k => u k m) N) (prod_range l N).
Proof.
  induction N as [| N IH]; [exact (Un_cv_const 1) |].
  exact (CV_mult _ _ _ _ (IH (fun k lt => h k (leq_succ_r lt))) (h N (leq_refl _))).
Qed.

(** * 5. Examples *)

Example prod_range_two `{ua : Univalence} (x y : R)
  : prod_range (fun k => match k with O => x | _ => y end) 2 = x * y.
Proof. cbn. cring_paths. Qed.

Example exp_sum_range_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  : exp (sum_range (fun _ => 0) 0) = 1.
Proof. exact exp_0. Qed.

Example prod_range_linear_two `{ua : Univalence} (a b c : R)
  : prod_range (fun k => match k with O => a + b | _ => c end) 2
    = 1 * prod_range (fun k => match k with O => a | _ => c end) 2
      + 1 * prod_range (fun k => match k with O => b | _ => c end) 2.
Proof.
  refine (prod_range_linear _ _ _ 1 1 0 _ _ _ 2 _).
  - cbn. cring_paths.
  - intros [| k] ne; [destruct (ne idpath) | reflexivity].
  - intros [| k] ne; [destruct (ne idpath) | reflexivity].
Qed.
