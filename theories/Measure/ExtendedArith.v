(** Order and arithmetic in [[0, ∞]], and the map [of_real], gathered
    from the integration files that first needed them. The order is
    total: [~ (a ≤ b)] gives [b ≤ a]. The right-hand laws of [+] and
    [⬝] follow from commutativity; [+] cancels a finite term, and two
    parts below two parts with the same finite sum are equal. Partial
    sums commute with [+] and with a constant factor. [of_real] takes
    [0] to [0], [1] to [1] and non-positive reals to [0], reflects the
    order and is injective on non-negative reals, and scales:
    [of_real (c y) = c ⬝ of_real y] for [c ≥ 0]. What is below [a] plus
    every positive real is below [a], in two forms: [a] finite in
    [[0, ∞]], and [a] real with the bound [a + ε + ε]. Examples: the
    right-hand laws at [1], and [of_real] at [2].

    Original.

    Contents:
    1. Order and arithmetic
    2. Partial sums
    3. The map [of_real]
    4. Below [a] plus every [ε > 0]
    5. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedReal ExtendedSeries.

Local Open Scope hierarchy_scope.

(** * 1. Order and arithmetic *)

(** The order of [[0, ∞]] is total. *)
Lemma ennreal_not_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : ennreal) (n : ~ (a ≤ b)) : b ≤ a.
Proof.
  destruct a as [x | []], b as [y | []].
  - destruct (Rle_lt_dec x.1 y.1) as [l | l]; [elim (n l) | exact (Rlt_le_incl _ _ l)].
  - elim (n tt).
  - exact tt.
  - elim (n tt).
Qed.

Lemma ennreal_plus_zero_r `{ua : Univalence} (a : ennreal) : a + 0 = a.
Proof. exact (ennreal_plus_comm _ _ @ ennreal_plus_zero_l a). Qed.

Lemma ennreal_mult_zero_r `{lem : ExcludedMiddle} `{ua : Univalence} (a : ennreal) : a * 0 = 0.
Proof. exact (ennreal_mult_comm _ _ @ ennreal_mult_zero_l a). Qed.

Lemma ennreal_mult_one_r `{lem : ExcludedMiddle} `{ua : Univalence} (a : ennreal) : a * 1 = a.
Proof. exact (ennreal_mult_comm _ _ @ ennreal_mult_one_l a). Qed.

Lemma ennreal_mult_plus_distr_r `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b c : ennreal) : (a + b) * c = a * c + b * c.
Proof.
  rewrite ennreal_mult_comm, ennreal_mult_plus_distr_l, (ennreal_mult_comm c a),
    (ennreal_mult_comm c b).
  reflexivity.
Qed.

Lemma ennreal_mult_le_compat_l `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b c : ennreal) (p : b ≤ c) : a * b ≤ a * c.
Proof. rewrite !(ennreal_mult_comm a). exact (ennreal_mult_le_compat_r _ _ _ p). Qed.

Lemma ennreal_plus_swap `{ua : Univalence}
  (a b c d : ennreal) : (a + b) + (c + d) = (a + c) + (b + d).
Proof.
  rewrite <- !ennreal_plus_assoc. apply ap. rewrite !ennreal_plus_assoc.
  apply (ap (fun w => w + d)). apply ennreal_plus_comm.
Qed.

Lemma ennreal_plus_eq_zero_l `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : ennreal) (e : a + b = 0) : a = 0.
Proof. apply le_zero_eq. rewrite <- e. exact (ennreal_le_plus_r a b). Qed.

Lemma ennreal_plus_eq_zero_r `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : ennreal) (e : a + b = 0) : b = 0.
Proof. rewrite ennreal_plus_comm in e. exact (ennreal_plus_eq_zero_l b a e). Qed.

Lemma ennreal_plus_cancel_r `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b c : ennreal) (hc : c <> infty) (e : a + c = b + c) : a = b.
Proof.
  destruct c as [[z hz] | []]; [| destruct (hc idpath)].
  destruct a as [[x hx] | []], b as [[y hy] | []]; cbn in e.
  - apply path_fin. pose proof (fin_inj _ _ _ _ e). linarith.
  - destruct (inl_ne_inr _ _ e).
  - destruct (inl_ne_inr _ _ e^).
  - reflexivity.
Qed.

(** Two parts below two parts with the same finite sum are equal. *)
Lemma ennreal_eq_of_le_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  (a a' b b' : ennreal) (p : a ≤ a') (q : b ≤ b')
  (e : a + b = a' + b') (f : a' + b' <> infty)
  : a = a'.
Proof.
  destruct a' as [[x' hx'] | []], b' as [[y' hy'] | []]; try (elim (f idpath)).
  destruct a as [[x hx] | []], b as [[y hy] | []]; try solve [destruct p | destruct q].
  apply path_fin. pose proof (fin_inj _ _ _ _ e) as e'. change (x + y = x' + y') in e'.
  change (x ≤ x') in p. change (y ≤ y') in q. linarith.
Qed.

Lemma ennreal_le_cancel_fin `{lem : ExcludedMiddle} `{ua : Univalence}
  (r e : R) (hr : 0 ≤ r) (he : 0 ≤ e) (hre : 0 ≤ r + e)
  (x : ennreal) (h : fin r hr + x ≤ fin (r + e) hre)
  : x ≤ fin e he.
Proof. destruct x as [[y hy] | []]; cbn in *. 1: linarith. destruct h. Qed.

(** A positive multiple of [a] at most [0] makes [a] zero. *)
Lemma ennreal_mult_pos_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : nonneg_real) (ht : 0 < t.1) (a : ennreal) (h : inl t * a ≤ 0)
  : a = 0.
Proof.
  destruct a as [[s hs] | []].
  - destruct (Rle_lt_dec s 0) as [l | l].
    + exact (path_fin s 0 hs _ (Rle_antisym _ _ l hs)).
    + destruct (mult_pos_le_zero _ _ ht l h).
  - cbn in h. unfold scale_infty in h. destruct (Rle_lt_dec t.1 0) as [l | l].
    + destruct (Rlt_not_le _ _ ht l).
    + destruct h.
Qed.

(** * 2. Partial sums *)

Lemma sum_range_ennreal_plus `{ua : Univalence} (u v : nat -> ennreal) (k : nat)
  : sum_range (fun n => u n + v n) k = sum_range u k + sum_range v k.
Proof.
  induction k as [| k IH]; [exact (ennreal_plus_zero_l 0)^ |].
  change (sum_range (fun n => u n + v n) k + (u k + v k)
          = (sum_range u k + u k) + (sum_range v k + v k)).
  rewrite IH. apply ennreal_plus_swap.
Qed.

Lemma sum_range_ennreal_mult_l `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : ennreal) (u : nat -> ennreal) (k : nat)
  : sum_range (fun n => c * u n) k = c * sum_range u k.
Proof.
  induction k as [|k IH].
  - exact ((ennreal_mult_comm _ _) @ ennreal_mult_zero_l c)^.
  - change (sum_range (fun n => c * u n) k + c * u k = c * (sum_range u k + u k)).
    rewrite IH. exact (ennreal_mult_plus_distr_l _ _ _)^.
Qed.

(** * 3. The map [of_real] *)

Lemma of_real_zero `{lem : ExcludedMiddle} `{ua : Univalence} : of_real 0 = 0.
Proof. exact (of_real_fin 0 (Rle_refl 0)). Qed.

Lemma of_real_one `{lem : ExcludedMiddle} `{ua : Univalence} : of_real 1 = 1.
Proof. rewrite (of_real_fin 1 (Rlt_le_incl _ _ Rlt_0_1)). reflexivity. Qed.

Lemma of_real_nonpos `{lem : ExcludedMiddle} `{ua : Univalence} (q : R) (p : q ≤ 0) : of_real q = 0.
Proof.
  unfold of_real. destruct (Rle_lt_dec q 0) as [_ | l]; [reflexivity |].
  elim (Rlt_not_le _ _ l p).
Qed.

Lemma of_real_eq_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : R) (hy : 0 ≤ y) (e : of_real y = 0) : y = 0.
Proof. exact (fin_inj y 0 hy _ ((of_real_fin y hy)^ @ e)). Qed.

Lemma of_real_le_reflect `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (p : of_real x ≤ of_real y)
  : x ≤ y.
Proof. rewrite (of_real_fin x hx), (of_real_fin y hy) in p. exact p. Qed.

Lemma of_real_inj `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : of_real x = of_real y) : x = y.
Proof. rewrite (of_real_fin x hx), (of_real_fin y hy) in e. exact (fin_inj x y hx hy e). Qed.

Lemma of_real_le_iff `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : R) (t : nonneg_real) : of_real y ≤ inl t <-> y ≤ t.1.
Proof.
  unfold of_real. destruct (Rle_lt_dec y 0) as [l | l]; split; intros p.
  - exact (Rle_trans _ _ _ l t.2).
  - exact t.2.
  - exact p.
  - exact p.
Qed.

Lemma of_real_scale `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : nonneg_real) (y : R) : of_real (c.1 * y) = inl c * of_real y.
Proof.
  destruct c as [c hc]. destruct (Rle_lt_dec y 0) as [l | l].
  - rewrite (of_real_nonpos y l), ennreal_mult_zero_r.
    apply of_real_nonpos. cbn. assert (e : c * 0 = 0) by cring_paths.
    rewrite <- e. exact (Rmult_le_compat_l _ _ _ hc l).
  - rewrite (of_real_fin y (Rlt_le_incl _ _ l)).
    exact (of_real_fin _ (Rmult_le_pos _ _ hc (Rlt_le_incl _ _ l))).
Qed.

Lemma of_real_mult_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (c y : R) (hc : 0 ≤ c) : of_real c * of_real y = of_real (c * y).
Proof. rewrite (of_real_fin c hc). exact (of_real_scale (c; hc) y)^. Qed.

Lemma of_real_inv_cancel `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : R) (hk : 0 < k) (x : ennreal)
  : of_real (/ k) * (of_real k * x) = x.
Proof.
  rewrite ennreal_mult_assoc, (of_real_mult_nonneg _ _ (Rlt_le_incl _ _ (Rinv_pos _ hk))).
  assert (p : / k * k = 1) by (cfield_paths; exact ((Rlt_neq _ hk))).
  rewrite p, of_real_one. exact (ennreal_mult_one_l x).
Qed.

(** * 4. Below [a] plus every [ε > 0] *)

(** What is below [a] plus every positive real is below [a]. *)
Lemma ennreal_le_of_le_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : ennreal) (a : R) (ha : 0 ≤ a)
  (h : forall eps, 0 < eps -> x ≤ of_real (a + eps + eps))
  : x ≤ fin a ha.
Proof.
  assert (pos : forall eps, 0 < eps -> 0 ≤ a + eps + eps).
  { intros eps pe. pose proof (Rlt_le_incl _ _ pe). linarith. }
  destruct x as [[y hy] | []].
  - change (y ≤ a). apply Rle_of_le_plus. intros eps pe.
    pose proof (h (eps / 2) (Rhalf_pos _ pe)) as hl.
    rewrite (of_real_fin _ (pos _ (Rhalf_pos _ pe))) in hl.
    change (y ≤ a + eps / 2 + eps / 2) in hl.
    refine (transport (fun w => y ≤ w) _ hl).
    refine (_ @ ap (plus a) (Rhalf_sum eps)). cring_paths.
  - pose proof (h 1 Rlt_0_1) as hl. rewrite (of_real_fin _ (pos _ Rlt_0_1)) in hl. destruct hl.
Qed.

(** The same for [a] finite in [[0, ∞]]. *)
Lemma ennreal_le_of_le_plus_eps `{lem : ExcludedMiddle} `{ua : Univalence}
  (x a : ennreal) (fa : a <> infty)
  (h : forall eps, 0 < eps -> x ≤ a + of_real eps)
  : x ≤ a.
Proof.
  destruct a as [[r hr] | []]; [| elim (fa idpath)].
  apply ennreal_le_of_le_plus. intros eps pe. pose proof (Rlt_le_incl _ _ pe) as pe'.
  refine (Overture.transitivity (h eps pe) _).
  change (fin r hr + of_real eps ≤ of_real (r + eps + eps)).
  rewrite <- (of_real_fin r hr), <- (of_real_plus r eps hr pe').
  apply of_real_le. linarith.
Qed.

Lemma ennreal_plus_eps_not_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : ennreal) (fa : a <> infty) (eps : R) (pe : 0 < eps)
  (l : a + of_real eps ≤ a)
  : Empty.
Proof.
  destruct a as [[r hr] | []]; [| elim (fa idpath)].
  rewrite (of_real_fin eps (Rlt_le_incl _ _ pe)) in l. change (r + eps ≤ r) in l. linarith.
Qed.

(** * 5. Examples *)

Example ennreal_mult_one_r_one `{lem : ExcludedMiddle} `{ua : Univalence}
  : (1 : ennreal) * 1 = 1 := ennreal_mult_one_r 1.

Example of_real_two `{lem : ExcludedMiddle} `{ua : Univalence} : of_real (1 + 1) = 1 + 1.
Proof.
  rewrite (of_real_plus 1 1 (Rlt_le_incl _ _ Rlt_0_1) (Rlt_le_incl _ _ Rlt_0_1)), of_real_one.
  reflexivity.
Qed.
