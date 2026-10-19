(** Products of reals over a range. [prod_range a n] is the product of
    the first [n] terms of a real sequence (Hierarchy/RangeSum). With
    positive factors it is positive, and with factors in [[0, 1]] it is
    at most 1 and decreasing in [n]. A product splits at any index,
    grows with its factors, and squares termwise. The exponential of a
    sum is the product of the exponentials, and the logarithm of a
    product of positive factors is the sum of their logarithms. If the
    products of a positive sequence tend to zero, so do the products of
    its squares and the products started at any index. Example: the
    product of [x, y] is [x y].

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
    values; limits as [Un_cv] rather than Coquelicot's [is_lim_seq]. The
    decrease in [n] for factors in [[0, 1]] is added (original).

    Contents:
    1. Signs and bounds
    2. Splitting
    3. Exponentials and logarithms
    4. Limits zero
    5. Examples

    Layer: Analysis.
    Dependencies: Exp, Ln, Sequences, LimitAlgebra; Reals Axioms, Ring,
    Order, Inequalities; Hierarchy Operations, Notations, RangeSum; HoTT
    Basics, Types, Spaces.Nat.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Analysis Require Import Exp Ln Sequences LimitAlgebra.
Local Open Scope hierarchy_scope.

(** * 1. Signs and bounds *)

Definition prod_range_S (a : nat -> R) (n : nat) : prod_range a (S n) = prod_range a n * a n
  := idpath.

Lemma prod_range_pos (a : nat -> R) (h : forall k, 0 < a k) (n : nat) : 0 < prod_range a n.
Proof.
  induction n as [| n IH]; [exact Rlt_0_1 |]. exact (Rmult_lt_0_compat _ _ IH (h n)).
Qed.

Lemma prod_range_nonneg (a : nat -> R) (h : forall k, 0 ≤ a k) (n : nat) : 0 ≤ prod_range a n.
Proof.
  induction n as [| n IH]; [exact (Rlt_le_incl _ _ Rlt_0_1) |]. exact (Rmult_le_pos _ _ IH (h n)).
Qed.

Lemma Rmult_le_compat_nonneg (x y u v : R) (hx : 0 ≤ x) (hu : 0 ≤ u) (hxy : x ≤ y) (huv : u ≤ v)
  : x * u ≤ y * v.
Proof.
  refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ hu hxy) _).
  exact (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ hx hxy) huv).
Qed.

Lemma prod_range_le (a b : nat -> R) (h0 : forall k, 0 ≤ a k) (h : forall k, a k ≤ b k) (n : nat)
  : prod_range a n ≤ prod_range b n.
Proof.
  induction n as [| n IH]; [exact (Rle_refl _) |].
  exact (Rmult_le_compat_nonneg _ _ _ _ (prod_range_nonneg a h0 n) (h0 n) IH (h n)).
Qed.

Lemma prod_range_le_1 (a : nat -> R) (h0 : forall k, 0 ≤ a k) (h1 : forall k, a k ≤ 1) (n : nat)
  : prod_range a n ≤ 1.
Proof.
  induction n as [| n IH]; [exact (Rle_refl _) |].
  refine (Rle_trans _ _ _ (Rmult_le_compat_nonneg _ _ _ _ (prod_range_nonneg a h0 n) (h0 n) IH
                             (h1 n)) _).
  rewrite Rmult_1_l. exact (Rle_refl _).
Qed.

Lemma prod_range_decr (a : nat -> R) (h0 : forall k, 0 ≤ a k) (h1 : forall k, a k ≤ 1) (n : nat)
  : prod_range a (S n) ≤ prod_range a n.
Proof.
  rewrite prod_range_S. refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ _ (h1 n)) _).
  - exact (prod_range_nonneg a h0 n).
  - rewrite Rmult_1_r. exact (Rle_refl _).
Qed.

(** * 2. Splitting *)

(** The first [k + m] terms: the first [m], then [k] more from [m]. *)
Lemma prod_range_split (a : nat -> R) (k m : nat)
  : prod_range a (k + m) = prod_range a m * prod_range (fun i => a (i + m)%nat) k.
Proof.
  induction k as [| k IH].
  - exact (Rmult_1_r _)^.
  - change (prod_range a (k + m) * a (k + m)%nat
            = prod_range a m * (prod_range (fun i => a (i + m)%nat) k * a (k + m)%nat)).
    rewrite IH. ring_paths.
Qed.

Lemma prod_range_sqr (a : nat -> R) (n : nat)
  : prod_range (fun k => a k * a k) n = prod_range a n * prod_range a n.
Proof.
  induction n as [| n IH]; [exact (Rmult_1_r _)^ |].
  rewrite !prod_range_S, IH. ring_paths.
Qed.

(** * 3. Exponentials and logarithms *)

Lemma exp_sum_range (a : nat -> R) (n : nat)
  : exp (sum_range a n) = prod_range (fun k => exp (a k)) n.
Proof.
  induction n as [| n IH]; [exact exp_0 |].
  change (exp (sum_range a n + a n) = prod_range (fun k => exp (a k)) n * exp (a n)).
  rewrite exp_plus, IH. reflexivity.
Qed.

Lemma ln_prod_range (a : nat -> R) (h : forall k, 0 < a k) (n : nat)
  : ln (prod_range a n) = sum_range (fun k => ln (a k)) n.
Proof.
  induction n as [| n IH]; [exact ln_1 |].
  rewrite prod_range_S, (ln_mult _ _ (prod_range_pos a h n) (h n)), IH. reflexivity.
Qed.

(** * 4. Limits zero *)

Lemma prod_lim_sqr (a : nat -> R) (l : Un_cv (prod_range a) 0)
  : Un_cv (prod_range (fun k => a k * a k)) 0.
Proof.
  refine (Un_cv_ext _ _ _ (fun n => (prod_range_sqr a n)^) _).
  assert (e : 0 * 0 = 0) by ring_paths.
  exact (transport (Un_cv _) e (CV_mult _ _ _ _ l l)).
Qed.

Lemma prod_lim_tail (a : nat -> R) (h : forall k, 0 < a k) (l : Un_cv (prod_range a) 0) (m : nat)
  : Un_cv (fun k => prod_range (fun i => a (i + m)%nat) k) 0.
Proof.
  pose proof (prod_range_pos a h m) as p.
  refine (Un_cv_ext (fun k => / prod_range a m * prod_range a (k + m)) _ _ (fun k => _) _).
  - rewrite prod_range_split, Rmult_assoc, (Rinv_l_left _ (Rlt_neq _ p)). exact (Rmult_1_l _).
  - assert (e : / prod_range a m * 0 = 0) by ring_paths.
    exact (transport (Un_cv _) e (CV_scal _ _ _ (Un_cv_shift _ _ m l))).
Qed.

(** * 5. Examples *)

Example prod_range_two (x y : R)
  : prod_range (fun k => match k with O => x | _ => y end) 2 = x * y.
Proof. cbn. ring_paths. Qed.

Example exp_sum_range_zero : exp (sum_range (fun _ => 0) 0) = 1.
Proof. exact exp_0. Qed.
