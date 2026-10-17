(** Inequalities for the axiomatic reals: positivity of sums, products,
    inverses and squares, cancellation of addition and multiplication,
    the sign of the naturals, opposites, two-sided addition and right
    multiplication.

    Original. The statements follow Rocq Stdlib's RIneq.v in name
    where a name exists there; the proofs are written against the
    axioms of Axioms.v, with [ring_paths] for the algebra.

    Layer: Reals.
    Dependencies: Axioms, Ring, Order, Hierarchy Operations and Notations,
    HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * Rewriting with the order *)

Lemma Rlt_rewrite_l {x x' y : R} (p : x = x') : x < y -> x' < y.
Proof. intro H. exact (transport (fun w => w < y) p H). Defined.

Lemma Rlt_rewrite_r {x y y' : R} (p : y = y') : x < y -> x < y'.
Proof. intro H. exact (transport (fun w => x < w) p H). Defined.

Lemma Rlt_asym (x y : R) : x < y -> y < x -> Empty.
Proof. intros H1 H2. exact (Rlt_irrefl x (Rlt_trans x y x H1 H2)). Defined.

Lemma Rlt_not_le (x y : R) : x < y -> y ≤ x -> Empty.
Proof.
  intros H [H' | p].
  - exact (Rlt_asym x y H H').
  - destruct p. exact (Rlt_irrefl _ H).
Defined.

(** * Addition *)

Lemma Rplus_lt_compat_r (x y z : R) : x < y -> x + z < y + z.
Proof.
  intro H.
  refine (Rlt_rewrite_l (Rplus_comm z x) (Rlt_rewrite_r (Rplus_comm z y) _)).
  exact (Rplus_lt_compat_l z x y H).
Defined.

Lemma Rplus_lt_reg_l (x y z : R) : x + y < x + z -> y < z.
Proof.
  intro H. pose proof (Rplus_lt_compat_l (- x) _ _ H) as H'.
  assert (p : - x + (x + y) = y) by ring_paths.
  assert (q : - x + (x + z) = z) by ring_paths.
  exact (Rlt_rewrite_l p (Rlt_rewrite_r q H')).
Defined.

Lemma Rlt_plus_pos (x d : R) : 0 < d -> x < x + d.
Proof.
  intro H. exact (Rlt_rewrite_l (Rplus_0_r x) (Rplus_lt_compat_l x 0 d H)).
Defined.

Lemma Rplus_lt_0_compat (x y : R) : 0 < x -> 0 < y -> 0 < x + y.
Proof.
  intros Hx Hy. exact (Rlt_trans 0 x (x + y) Hx (Rlt_plus_pos x y Hy)).
Defined.

Lemma Rlt_minus_pos (x y : R) : x < y -> 0 < y - x.
Proof.
  intro H. pose proof (Rplus_lt_compat_l (- x) x y H) as H'.
  assert (p : - x + x = 0) by ring_paths.
  assert (q : - x + y = y - x) by ring_paths.
  exact (Rlt_rewrite_l p (Rlt_rewrite_r q H')).
Defined.

Lemma Ropp_lt_0 (x : R) : x < 0 -> 0 < - x.
Proof.
  intro H. pose proof (Rlt_minus_pos x 0 H) as H'.
  assert (p : 0 - x = - x) by ring_paths.
  exact (Rlt_rewrite_r p H').
Defined.

Lemma Ropp_0_lt (x : R) : 0 < x -> - x < 0.
Proof.
  intro H. pose proof (Rplus_lt_compat_l (- x) 0 x H) as H'.
  assert (p : - x + 0 = - x) by ring_paths.
  assert (q : - x + x = 0) by ring_paths.
  exact (Rlt_rewrite_l p (Rlt_rewrite_r q H')).
Defined.

(** * Multiplication *)

Lemma Rmult_lt_0_compat (x y : R) : 0 < x -> 0 < y -> 0 < x * y.
Proof.
  intros Hx Hy. refine (Rlt_rewrite_l _ (Rmult_lt_compat_l x 0 y Hx Hy)). ring_paths.
Defined.

Lemma Rmult_lt_reg_l (x y z : R) : 0 < x -> x * y < x * z -> y < z.
Proof.
  intros Hx H.
  destruct (Rlt_trichotomy y z) as [[Hlt | Heq] | Hgt].
  - exact Hlt.
  - destruct Heq. exact (Empty_rec (Rlt_irrefl _ H)).
  - exact (Empty_rec (Rlt_asym _ _ H (Rmult_lt_compat_l x z y Hx Hgt))).
Defined.

Lemma Rmult_le_compat_l (x y z : R) : 0 ≤ x -> y ≤ z -> x * y ≤ x * z.
Proof.
  intros [Hx | Hx] [H | H].
  - left. exact (Rmult_lt_compat_l x y z Hx H).
  - right. exact (ap (mult x) H).
  - right. destruct Hx. ring_paths.
  - right. exact (ap (mult x) H).
Defined.

Lemma Rlt_0_1 : 0 < (1 : R).
Proof.
  destruct (Rlt_trichotomy 0 1) as [[H | H] | H].
  - exact H.
  - exact (Empty_rec (R1_neq_R0 H^)).
  - pose proof (Ropp_lt_0 1 H) as H1.
    pose proof (Rmult_lt_0_compat _ _ H1 H1) as H2.
    assert (p : - (1 : R) * - (1 : R) = 1) by ring_paths.
    exact (Rlt_rewrite_r p H2).
Defined.

Lemma Rlt_0_2 : 0 < (2 : R).
Proof. exact (Rplus_lt_0_compat 1 1 Rlt_0_1 Rlt_0_1). Defined.

Lemma Rsqr_pos (x : R) : x <> 0 -> 0 < x * x.
Proof.
  intro Hne.
  destruct (Rlt_trichotomy 0 x) as [[H | H] | H].
  - exact (Rmult_lt_0_compat x x H H).
  - exact (Empty_rec (Hne H^)).
  - pose proof (Ropp_lt_0 x H) as H1.
    pose proof (Rmult_lt_0_compat _ _ H1 H1) as H2.
    assert (p : - x * - x = x * x) by ring_paths.
    exact (Rlt_rewrite_r p H2).
Defined.

Lemma Rinv_pos (x : R) : 0 < x -> 0 < / x.
Proof.
  intro Hx.
  destruct (Rlt_trichotomy 0 (/ x)) as [[H | H] | H].
  - exact H.
  - pose proof (Rinv_l x (Rlt_neq x Hx)) as H1.
    assert (p : x * / x = 0) by (rewrite <- H; ring_paths).
    exact (Empty_rec (R1_neq_R0 (H1^ @ p))).
  - pose proof (Rmult_lt_compat_l x _ _ Hx H) as H1.
    assert (p : x * 0 = 0) by ring_paths.
    pose proof (Rlt_rewrite_l (Rinv_l x (Rlt_neq x Hx)) (Rlt_rewrite_r p H1)) as H2.
    exact (Empty_rec (Rlt_asym _ _ H2 Rlt_0_1)).
Defined.

Lemma Rdiv_pos (x y : R) : 0 < x -> 0 < y -> 0 < x / y.
Proof.
  intros Hx Hy. exact (Rmult_lt_0_compat x (/ y) Hx (Rinv_pos y Hy)).
Defined.

(** * The naturals *)

Lemma INR_nonneg (n : nat) : 0 ≤ INR n.
Proof.
  induction n as [| n IH].
  - right. reflexivity.
  - left. exact (Rle_lt_trans 0 (INR n) (1 + INR n) IH
                   (Rlt_rewrite_r (Rplus_comm (INR n) 1) (Rlt_plus_pos (INR n) 1 Rlt_0_1))).
Defined.

Lemma INR_S_pos (n : nat) : 0 < INR (S n).
Proof.
  exact (Rlt_le_trans 0 1 (1 + INR n) Rlt_0_1
           (Rle_plus_nonneg 1 (INR n) (INR_nonneg n))).
Defined.

(** * Rewriting along paths in a non-strict inequality *)

Lemma Rle_rewrite_l {x x' y : R} (p : x = x') : x ≤ y -> x' ≤ y.
Proof. intro H. exact (transport (fun w => w ≤ y) p H). Defined.

Lemma Rle_rewrite_r {x y y' : R} (p : y = y') : x ≤ y -> x ≤ y'.
Proof. intro H. exact (transport (fun w => x ≤ w) p H). Defined.

(** * Opposites *)

Lemma Ropp_involutive (x : R) : - - x = x.
Proof. ring_paths. Qed.

Lemma Ropp_0 : - (0 : R) = 0.
Proof. ring_paths. Qed.

Lemma Ropp_eq_0 (x : R) : - x = 0 -> x = 0.
Proof. intro e. exact ((Ropp_involutive x)^ @ ap Ropp e @ Ropp_0). Qed.

Lemma Ropp_lt_contravar (x y : R) : x < y -> - y < - x.
Proof.
  intro H.
  refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rplus_lt_compat_l (- x - y) x y H))); ring_paths.
Qed.

Lemma Ropp_le_contravar (x y : R) : x ≤ y -> - y ≤ - x.
Proof.
  intros [H | e].
  - left. exact (Ropp_lt_contravar x y H).
  - right. exact (ap Ropp e^).
Qed.

Lemma Ropp_le_0 (x : R) : 0 ≤ x -> - x ≤ 0.
Proof. intro H. exact (Rle_rewrite_r Ropp_0 (Ropp_le_contravar 0 x H)). Qed.

Lemma Ropp_0_le (x : R) : x ≤ 0 -> 0 ≤ - x.
Proof. intro H. exact (Rle_rewrite_l Ropp_0 (Ropp_le_contravar x 0 H)). Qed.

(** * Two-sided addition, right multiplication *)

Lemma Rplus_le_compat (x y z w : R) (H1 : x ≤ y) (H2 : z ≤ w) : x + z ≤ y + w.
Proof. exact (Rle_trans _ _ _ (Rplus_le_compat_r x y z H1) (Rplus_le_compat_l y z w H2)). Qed.

Lemma Rplus_lt_le_compat (x y z w : R) (H1 : x < y) (H2 : z ≤ w) : x + z < y + w.
Proof. exact (Rlt_le_trans _ _ _ (Rplus_lt_compat_r x y z H1) (Rplus_le_compat_l y z w H2)). Qed.

Lemma Rplus_lt_compat (x y z w : R) (H1 : x < y) (H2 : z < w) : x + z < y + w.
Proof. exact (Rlt_trans _ _ _ (Rplus_lt_compat_r x y z H1) (Rplus_lt_compat_l y z w H2)). Qed.

Lemma Rmult_le_pos (x y : R) : 0 ≤ x -> 0 ≤ y -> 0 ≤ x * y.
Proof.
  intros Hx Hy. refine (Rle_rewrite_l _ (Rmult_le_compat_l x 0 y Hx Hy)). ring_paths.
Qed.

Lemma Rmult_le_compat_r (x y z : R) : 0 ≤ x -> y ≤ z -> y * x ≤ z * x.
Proof.
  intros Hx H.
  refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rmult_le_compat_l x y z Hx H))); ring_paths.
Qed.

Lemma Rmult_lt_compat_r (x y z : R) : 0 < x -> y < z -> y * x < z * x.
Proof.
  intros Hx H.
  refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rmult_lt_compat_l x y z Hx H))); ring_paths.
Qed.

Lemma Rle_0_sqr (x : R) : 0 ≤ x * x.
Proof.
  destruct (Rle_lt_dec 0 x) as [H | H]; [exact (Rmult_le_pos x x H H) | left].
  refine (Rlt_rewrite_r _ (Rmult_lt_0_compat _ _ (Ropp_lt_0 x H) (Ropp_lt_0 x H))). ring_paths.
Qed.
