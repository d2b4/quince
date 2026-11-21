(** Inequalities for the reals: positivity of sums, products,
    inverses and squares, cancellation of addition and multiplication,
    the sign of the naturals, opposites, two-sided addition and right
    multiplication, halves, and [x ≤ y] from [x ≤ y + ε] for every
    [ε > 0].

    Original. The statements follow Rocq Stdlib's RIneq.v in name
    where a name exists there; the proofs are written against the
    laws Axioms.v re-exports, with [cring_paths] for the algebra. A statement
    that Hierarchy/OrderedRing, OrderedField or OrderedSquares proves
    for every ordered field is that lemma at [R] (since 2026-10-19).

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations OrderedRing OrderedField OrderedSquares
  CRingTactic.
From Quince.Reals Require Import Axioms Derived Ring Order.
Local Open Scope hierarchy_scope.

(** * Rewriting with the order *)

Lemma Rlt_rewrite_l {x x' y : R} (p : x = x') : x < y -> x' < y.
Proof. intro H. exact (transport (fun w => w < y) p H). Qed.

Lemma Rlt_rewrite_r {x y y' : R} (p : y = y') : x < y -> x < y'.
Proof. intro H. exact (transport (fun w => x < w) p H). Qed.

Lemma Rlt_asym (x y : R) : x < y -> y < x -> Empty.
Proof. intros H1 H2. exact (Rlt_irrefl x (Rlt_trans x y x H1 H2)). Qed.

Lemma Rlt_not_le (x y : R) : x < y -> y ≤ x -> Empty.
Proof.
  intros H [H' | p].
  - exact (Rlt_asym x y H H').
  - destruct p. exact (Rlt_irrefl _ H).
Qed.

(** * Addition *)

Lemma Rplus_lt_compat_r `{ua : Univalence} (x y z : R) : x < y -> x + z < y + z.
Proof. exact (strict_ordered_ring_plus_lt_r x y z). Qed.

Lemma Rplus_lt_reg_l `{ua : Univalence} (x y z : R) : x + y < x + z -> y < z.
Proof.
  intro H. pose proof (Rplus_lt_compat_l (- x) _ _ H) as H'.
  assert (p : - x + (x + y) = y) by cring_paths.
  assert (q : - x + (x + z) = z) by cring_paths.
  exact (Rlt_rewrite_l p (Rlt_rewrite_r q H')).
Qed.

Lemma Rlt_plus_pos `{ua : Univalence} (x d : R) : 0 < d -> x < x + d.
Proof. exact (strict_ordered_ring_lt_plus_pos x d). Qed.

Lemma Rplus_lt_0_compat `{ua : Univalence} (x y : R) : 0 < x -> 0 < y -> 0 < x + y.
Proof.
  intros Hx Hy. exact (Rlt_trans 0 x (x + y) Hx (Rlt_plus_pos x y Hy)).
Qed.

Lemma Rlt_minus_pos `{ua : Univalence} (x y : R) : x < y -> 0 < y - x.
Proof. exact (sub_pos_of_lt x y). Qed.

Lemma Ropp_lt_0 `{ua : Univalence} (x : R) : x < 0 -> 0 < - x.
Proof. exact (neg_pos_of_neg x). Qed.

Lemma Ropp_0_lt `{ua : Univalence} (x : R) : 0 < x -> - x < 0.
Proof.
  intro H. pose proof (Rplus_lt_compat_l (- x) 0 x H) as H'.
  assert (p : - x + 0 = - x) by cring_paths.
  assert (q : - x + x = 0) by cring_paths.
  exact (Rlt_rewrite_l p (Rlt_rewrite_r q H')).
Qed.

(** * Multiplication *)

Lemma Rmult_lt_0_compat `{ua : Univalence} (x y : R) : 0 < x -> 0 < y -> 0 < x * y.
Proof. exact (strict_ordered_ring_mult_pos x y). Qed.

(** From the sign of a positive product (Reals/Laws'
    [Rmult_pos_apart]), not by trichotomy. *)
Lemma Rmult_lt_reg_l `{ua : Univalence} (x y z : R) : 0 < x -> x * y < x * z -> y < z.
Proof.
  intros Hx H.
  assert (p : x * z - x * y = (z - y) * x) by cring_paths.
  destruct (Rmult_pos_apart (z - y) x (Rlt_rewrite_r p (sub_pos_of_lt _ _ H))) as [n | q].
  - assert (r : - (z - y) = y - z) by cring_paths.
    pose proof (lt_of_sub_pos _ _ (Rlt_rewrite_r r (Ropp_lt_0 _ n))) as zy.
    exact (Empty_rec (Rlt_asym _ _ H (Rmult_lt_compat_l x z y Hx zy))).
  - exact (lt_of_sub_pos _ _ q).
Qed.

(** By the inverse of a positive real (Reals/Laws' [Rpos_inverse]),
    not [Rinv], which takes excluded middle. *)
Lemma Rmult_eq_reg_l `{ua : Univalence} (x y z : R) : 0 < x -> x * y = x * z -> y = z.
Proof.
  intros Hx e. destruct (Rpos_inverse x Hx) as [w pw].
  refine ((Rmult_1_l y)^ @ ap (fun t => t * y) pw^ @ _ @ ap (mult w) e @ _
          @ ap (fun t => t * z) pw @ Rmult_1_l z); cring_paths.
Qed.

Lemma Rmult_le_compat_l `{ua : Univalence} (x y z : R) : 0 ≤ x -> y ≤ z -> x * y ≤ x * z.
Proof. exact (mult_le_l x y z). Qed.

(** From the constructive strictly ordered ring, not by trichotomy. *)
Lemma Rlt_0_1 `{ua : Univalence} : 0 < (1 : R).
Proof. exact strict_ordered_ring_zero_lt_one. Qed.

Lemma Rlt_0_2 `{ua : Univalence} : 0 < (2 : R).
Proof. exact (Rplus_lt_0_compat 1 1 Rlt_0_1 Rlt_0_1). Qed.

Lemma Rsqr_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : x <> 0 -> 0 < x * x.
Proof.
  intro Hne.
  destruct (Rlt_trichotomy 0 x) as [[H | H] | H].
  - exact (Rmult_lt_0_compat x x H H).
  - exact (Empty_rec (Hne H^)).
  - pose proof (Ropp_lt_0 x H) as H1.
    pose proof (Rmult_lt_0_compat _ _ H1 H1) as H2.
    assert (p : - x * - x = x * x) by cring_paths.
    exact (Rlt_rewrite_r p H2).
Qed.

Lemma Rinv_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 < x -> 0 < / x.
Proof. exact (inv_pos x). Qed.

Lemma Rdiv_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : 0 < x -> 0 < y -> 0 < x / y.
Proof.
  intros Hx Hy. exact (Rmult_lt_0_compat x (/ y) Hx (Rinv_pos y Hy)).
Qed.

(** * The naturals *)

Lemma INR_nonneg `{ua : Univalence} (n : nat) : 0 ≤ INR n.
Proof. exact (transport (fun r => 0 ≤ r) (INR_of_nat n)^ (of_nat_nonneg n)). Qed.

Lemma INR_S_pos `{ua : Univalence} (n : nat) : 0 < INR (S n).
Proof. exact (transport (fun r => 0 < r) (INR_of_nat (S n))^ (of_nat_pos n)). Qed.

(** A positive natural is a positive real. *)
Lemma INR_pos `{ua : Univalence} (n : nat) : (0 < n)%nat -> 0 < INR n.
Proof.
  intro h. destruct n as [| n]; [elim (not_lt_zero_r _ h) | exact (INR_S_pos n)].
Qed.

(** * Rewriting along paths in a non-strict inequality *)

Lemma Rle_rewrite_l {x x' y : R} (p : x = x') : x ≤ y -> x' ≤ y.
Proof. intro H. exact (transport (fun w => w ≤ y) p H). Qed.

Lemma Rle_rewrite_r {x y y' : R} (p : y = y') : x ≤ y -> x ≤ y'.
Proof. intro H. exact (transport (fun w => x ≤ w) p H). Qed.

(** * Opposites *)

Lemma Ropp_involutive `{ua : Univalence} (x : R) : - - x = x.
Proof. cring_paths. Qed.

Lemma Ropp_0 `{ua : Univalence} : - (0 : R) = 0.
Proof. cring_paths. Qed.

Lemma Ropp_eq_0 `{ua : Univalence} (x : R) : - x = 0 -> x = 0.
Proof. intro e. exact ((Ropp_involutive x)^ @ ap Ropp e @ Ropp_0). Qed.

Lemma Ropp_lt_contravar `{ua : Univalence} (x y : R) : x < y -> - y < - x.
Proof.
  intro H.
  refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rplus_lt_compat_l (- x - y) x y H))); cring_paths.
Qed.

Lemma Ropp_le_contravar `{ua : Univalence} (x y : R) : x ≤ y -> - y ≤ - x.
Proof.
  intros [H | e].
  - left. exact (Ropp_lt_contravar x y H).
  - right. exact (ap Ropp e^).
Qed.

Lemma Ropp_le_0 `{ua : Univalence} (x : R) : 0 ≤ x -> - x ≤ 0.
Proof. intro H. exact (Rle_rewrite_r Ropp_0 (Ropp_le_contravar 0 x H)). Qed.

Lemma Ropp_0_le `{ua : Univalence} (x : R) : x ≤ 0 -> 0 ≤ - x.
Proof. intro H. exact (Rle_rewrite_l Ropp_0 (Ropp_le_contravar x 0 H)). Qed.

Lemma Rminus_le_self `{ua : Univalence} (a y : R) : 0 ≤ y -> a - y ≤ a.
Proof. intro H. exact (Rle_rewrite_r (Rplus_0_r a) (Rplus_le_compat_l a (- y) 0 (Ropp_le_0 y H))). Qed.

Lemma Rminus_lt_self `{ua : Univalence} (c d : R) : 0 < d -> c - d < c.
Proof. intro H. exact (Rlt_rewrite_r (Rplus_0_r c) (Rplus_lt_compat_l c (- d) 0 (Ropp_0_lt d H))). Qed.

(** * Two-sided addition, right multiplication *)

Lemma Rplus_le_compat `{ua : Univalence} (x y z w : R) (H1 : x ≤ y) (H2 : z ≤ w) : x + z ≤ y + w.
Proof. exact (ordered_ring_plus_le x y z w H1 H2). Qed.

Lemma Rplus_lt_le_compat `{ua : Univalence} (x y z w : R) (H1 : x < y) (H2 : z ≤ w) : x + z < y + w.
Proof. exact (Rlt_le_trans _ _ _ (Rplus_lt_compat_r x y z H1) (Rplus_le_compat_l y z w H2)). Qed.

Lemma Rplus_le_lt_compat `{ua : Univalence} (x y z w : R) (H1 : x ≤ y) (H2 : z < w) : x + z < y + w.
Proof. exact (Rle_lt_trans _ _ _ (Rplus_le_compat_r x y z H1) (Rplus_lt_compat_l y z w H2)). Qed.

Lemma Rplus_lt_compat `{ua : Univalence} (x y z w : R) (H1 : x < y) (H2 : z < w) : x + z < y + w.
Proof. exact (Rlt_trans _ _ _ (Rplus_lt_compat_r x y z H1) (Rplus_lt_compat_l y z w H2)). Qed.

(** A positive real plus a natural is positive. *)
Lemma Rplus_INR_pos `{ua : Univalence} (a : R) (ha : 0 < a) (k : nat) : 0 < a + INR k.
Proof. exact (Rlt_rewrite_l (Rplus_0_l 0) (Rplus_lt_le_compat 0 a 0 (INR k) ha (INR_nonneg k))). Qed.

Lemma Rmult_le_pos `{ua : Univalence} (x y : R) : 0 ≤ x -> 0 ≤ y -> 0 ≤ x * y.
Proof.
  intros Hx Hy. refine (Rle_rewrite_l _ (Rmult_le_compat_l x 0 y Hx Hy)). cring_paths.
Qed.

Lemma Rmult_le_compat_r `{ua : Univalence} (x y z : R) : 0 ≤ x -> y ≤ z -> y * x ≤ z * x.
Proof. exact (mult_le_r x y z). Qed.

Lemma Rmult_lt_compat_r `{ua : Univalence} (x y z : R) : 0 < x -> y < z -> y * x < z * x.
Proof.
  intros Hx H.
  refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rmult_lt_compat_l x y z Hx H))); cring_paths.
Qed.

Lemma Rmult_le_reg_l `{ua : Univalence} (x y z : R) : 0 < x -> x * y ≤ x * z -> y ≤ z.
Proof.
  intros Hx [H | e].
  - exact (inl (Rmult_lt_reg_l x y z Hx H)).
  - exact (inr (Rmult_eq_reg_l x y z Hx e)).
Qed.

Lemma Rmult_le_reg_r `{ua : Univalence} (a b c : R) : 0 < c -> a * c ≤ b * c -> a ≤ b.
Proof.
  intros Hc H. refine (Rmult_le_reg_l c a b Hc _).
  exact (transport (fun t => t ≤ c * b) (Rmult_comm a c)
           (transport (fun t => a * c ≤ t) (Rmult_comm b c) H)).
Qed.

Lemma Rle_0_sqr `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 ≤ x * x.
Proof. exact (square_nonneg x). Qed.

(** * Halves and bounds up to every [ε] *)

Lemma Rhalf_lt_self `{lem : ExcludedMiddle} `{ua : Univalence} (d : R) : 0 < d -> d / 2 < d.
Proof.
  intro h. refine (Rlt_rewrite_r _ (Rlt_plus_pos (d / 2) _ (Rdiv_pos d 2 h Rlt_0_2))).
  refine (_ @ ap (mult d) (Rinv_l_left 2 (Rlt_neq 2 Rlt_0_2)) @ Rmult_1_r d). cring_paths.
Qed.

Lemma Rle_of_lt_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : (forall eps, 0 < eps -> x < y + eps) -> x ≤ y.
Proof.
  intro h. destruct (Rle_lt_dec x y) as [p | p]; [exact p |].
  refine (Empty_rec (Rlt_irrefl x (Rlt_rewrite_r _ (h _ (Rlt_minus_pos _ _ p))))). cring_paths.
Qed.

Lemma Rle_of_le_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : (forall eps, 0 < eps -> x ≤ y + eps) -> x ≤ y.
Proof.
  intro h. apply Rle_of_lt_plus. intros eps he.
  exact (Rle_lt_trans _ _ _ (h _ (Rdiv_pos eps 2 he Rlt_0_2))
           (Rplus_lt_compat_l y _ _ (Rhalf_lt_self eps he))).
Qed.
