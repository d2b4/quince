(** Real powers of a real base, zero at a non-positive base:
    [power b e] is [Rpower b e = exp (e * ln b)] for [0 < b] and [0]
    for [b ≤ 0]. This is the power the [Lᵖ] spaces raise [|f|] to,
    where [|f x| = 0] must give [0]. On the non-negative reals it obeys
    the exponent laws, is multiplicative in the base, strictly
    increasing in the base for a positive exponent, and monotone in the
    exponent above and below [1]. Continuity is in PowerContinuity.

    Re-proved from FormalML utils/RealAdd, section [power] ([power],
    [power_Rpower], [power_nonneg], [power_pos], [power_mult],
    [power_mult_distr], [power_1], [power_O], [power_base_1],
    [Rle_power_l], [Rlt_power_l], [power_inv_cancel],
    [power_increasing]; the module names no author; IBM's FormalML
    project).
    Changes: re-proved over Quince's [Rpower] on the exponential and
    logarithm stubs in place of Rocq Stdlib's; the case split is
    [Rle_lt_dec] rather than [Rle_dec]; exponent monotonicity in
    place of upstream's [Rle_power].

    Contents:
    1. The definition
    2. Exponent laws
    3. Monotonicity

    Layer: Analysis.
    Dependencies: Rpower, Exp, Ln; Numbers Linarith; Reals Axioms,
    Ring, Order, Inequalities; Hierarchy Operations, Notations, Orders,
    OrderedRing; HoTT Basics, Types.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Rpower.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. The definition *)

Definition power (b e : R) : R :=
  match Rle_lt_dec b 0 with
  | inl _ => 0
  | inr _ => Rpower b e
  end.

Lemma power_nonpos_base (b e : R) : b ≤ 0 -> power b e = 0.
Proof.
  intros h. unfold power. destruct (Rle_lt_dec b 0) as [l | l].
  - reflexivity.
  - exact (Empty_rec (Rlt_not_le _ _ l h)).
Qed.

Lemma power_pos_base (b e : R) : 0 < b -> power b e = Rpower b e.
Proof.
  intros h. unfold power. destruct (Rle_lt_dec b 0) as [l | l].
  - exact (Empty_rec (Rlt_not_le _ _ h l)).
  - reflexivity.
Qed.

Example power_zero_base (e : R) : power 0 e = 0.
Proof. exact (power_nonpos_base 0 e (Rle_refl 0)). Qed.

Lemma power_nonneg (b e : R) : 0 ≤ power b e.
Proof.
  destruct (Rle_lt_dec b 0) as [l | l].
  - rewrite (power_nonpos_base b e l). exact (Rle_refl 0).
  - rewrite (power_pos_base b e l). exact (Rlt_le_incl _ _ (Rpower_pos b e)).
Qed.

Lemma power_pos (b e : R) : 0 < b -> 0 < power b e.
Proof. intros h. rewrite (power_pos_base b e h). exact (Rpower_pos b e). Qed.

(** * 2. Exponent laws *)

Lemma power_zero_exp (b : R) : 0 < b -> power b 0 = 1.
Proof. intros h. rewrite (power_pos_base b 0 h). exact (Rpower_O b). Qed.

Lemma power_one (b : R) : 0 ≤ b -> power b 1 = b.
Proof.
  intros h. destruct (Rle_lt_dec b 0) as [l | l].
  - rewrite (power_nonpos_base b 1 l). exact (Rle_antisym _ _ h l).
  - rewrite (power_pos_base b 1 l). exact (Rpower_1 b l).
Qed.

Example power_one_one : power 1 1 = 1.
Proof. exact (power_one 1 (Rlt_le_incl _ _ Rlt_0_1)). Qed.

Lemma power_base_one (e : R) : power 1 e = 1.
Proof.
  rewrite (power_pos_base 1 e Rlt_0_1). unfold Rpower. rewrite ln_1.
  refine (ap exp _ @ exp_0). ring_paths.
Qed.

Lemma power_plus (b x y : R) : 0 < b -> power b (x + y) = power b x * power b y.
Proof.
  intros h. rewrite !(power_pos_base b _ h). exact (Rpower_plus x y b).
Qed.

Lemma power_mult (b x y : R) : power (power b x) y = power b (x * y).
Proof.
  destruct (Rle_lt_dec b 0) as [l | l].
  - rewrite (power_nonpos_base b x l), (power_nonpos_base b _ l).
    exact (power_nonpos_base 0 y (Rle_refl 0)).
  - rewrite (power_pos_base b x l), (power_pos_base _ y (Rpower_pos b x)),
      (power_pos_base b _ l).
    exact (Rpower_mult b x y).
Qed.

Lemma power_mult_distr (a b e : R) : 0 ≤ a -> 0 ≤ b -> power (a * b) e = power a e * power b e.
Proof.
  intros ha hb. destruct (Rle_lt_dec a 0) as [la | la].
  - assert (a0 : a = 0) by exact (Rle_antisym _ _ la ha). destruct a0^.
    rewrite (power_nonpos_base 0 e (Rle_refl 0)).
    assert (z : 0 * b = 0) by ring_paths. rewrite z, (power_nonpos_base 0 e (Rle_refl 0)).
    ring_paths.
  - destruct (Rle_lt_dec b 0) as [lb | lb].
    + assert (b0 : b = 0) by exact (Rle_antisym _ _ lb hb). destruct b0^.
      rewrite (power_nonpos_base 0 e (Rle_refl 0)).
      assert (z : a * 0 = 0) by ring_paths. rewrite z, (power_nonpos_base 0 e (Rle_refl 0)).
      ring_paths.
    + rewrite (power_pos_base _ e (Rmult_lt_0_compat a b la lb)), (power_pos_base a e la),
        (power_pos_base b e lb).
      unfold Rpower. rewrite (ln_mult a b la lb). refine (ap exp _ @ exp_plus _ _). ring_paths.
Qed.

Lemma power_inv_base (c e : R) : 0 < c -> power (/ c) e = / power c e.
Proof.
  intros hc. rewrite (power_pos_base _ e (Rinv_pos c hc)), (power_pos_base c e hc).
  unfold Rpower. rewrite (ln_Rinv c hc), <- exp_Ropp. refine (ap exp _). ring_paths.
Qed.

Lemma power_pred (b e : R) : 0 < b -> power b e = power b (e - 1) * b.
Proof.
  intros hb. assert (q : e = e - 1 + 1) by ring_paths.
  refine (ap (power b) q @ _).
  rewrite (power_plus b _ 1 hb), (power_one b (Rlt_le_incl _ _ hb)). reflexivity.
Qed.

(** The [e]-th root undoes the [e]-th power on the non-negative reals. *)
Lemma power_inv_cancel (b e : R) : 0 ≤ b -> 0 < e -> power (power b e) (/ e) = b.
Proof.
  intros hb he. rewrite power_mult.
  assert (q : e * / e = 1) by field_lra.
  rewrite q. exact (power_one b hb).
Qed.

Lemma power_cancel_inv (b e : R) : 0 ≤ b -> 0 < e -> power (power b (/ e)) e = b.
Proof.
  intros hb he. rewrite power_mult.
  assert (q : / e * e = 1) by field_lra.
  rewrite q. exact (power_one b hb).
Qed.

(** * 3. Monotonicity *)

Lemma power_lt_base (a b e : R) : 0 ≤ a -> a < b -> 0 < e -> power a e < power b e.
Proof.
  intros ha hab he.
  assert (hb : 0 < b) by linarith.
  destruct (Rle_lt_dec a 0) as [la | la].
  - rewrite (power_nonpos_base a e la). exact (power_pos b e hb).
  - rewrite (power_pos_base a e la), (power_pos_base b e hb).
    apply exp_increasing. apply Rmult_lt_compat_l; [exact he |].
    exact (ln_increasing a b la hab).
Qed.

Lemma power_le_base (a b e : R) : 0 ≤ e -> a ≤ b -> power a e ≤ power b e.
Proof.
  intros he hab. destruct (Rle_lt_dec a 0) as [la | la].
  - rewrite (power_nonpos_base a e la). exact (power_nonneg b e).
  - assert (hb : 0 < b) by linarith.
    rewrite (power_pos_base a e la), (power_pos_base b e hb).
    apply exp_le. apply Rmult_le_compat_l; [exact he |].
    exact (ln_le a b la hab).
Qed.

Lemma power_le_base_inv (a b e : R) : 0 ≤ b -> 0 < e -> power a e ≤ power b e -> a ≤ b.
Proof.
  intros hb he h. destruct (Rle_lt_dec a b) as [l | l]; [exact l |].
  exact (Empty_rec (Rlt_not_le _ _ (power_lt_base b a e hb l he) h)).
Qed.

Lemma power_lt_base_inv (a b e : R) : 0 ≤ a -> 0 < e -> power a e < power b e -> a < b.
Proof.
  intros ha he h. destruct (Rle_lt_dec b a) as [l | l]; [| exact l].
  destruct (Rle_lt_dec b 0) as [lb | lb].
  - rewrite (power_nonpos_base b e lb) in h.
    exact (Empty_rec (Rlt_not_le _ _ h (power_nonneg a e))).
  - exact (Empty_rec (Rlt_not_le _ _ h (power_le_base b a e (Rlt_le_incl _ _ he) l))).
Qed.

(** Above [1] the power grows with the exponent, below [1] it shrinks. *)
Lemma power_le_exp (b x y : R) : 1 ≤ b -> x ≤ y -> power b x ≤ power b y.
Proof.
  intros hb hxy. assert (hb0 : 0 < b) by (pose proof Rlt_0_1; linarith).
  rewrite (power_pos_base b x hb0), (power_pos_base b y hb0).
  apply exp_le. assert (hl : 0 ≤ ln b).
  { rewrite <- ln_1. exact (ln_le 1 b Rlt_0_1 hb). }
  refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rmult_le_compat_l (ln b) x y hl hxy))); ring_paths.
Qed.

Lemma power_le_exp_anti (b x y : R) : 0 < b -> b ≤ 1 -> x ≤ y -> power b y ≤ power b x.
Proof.
  intros hb hb1 hxy.
  rewrite (power_pos_base b x hb), (power_pos_base b y hb).
  apply exp_le. assert (hl : 0 ≤ - ln b).
  { pose proof (ln_le_0 b hb hb1). linarith. }
  pose proof (Rmult_le_compat_l (- ln b) x y hl hxy) as H.
  assert (e1 : - ln b * x = - (x * ln b)) by ring_paths.
  assert (e2 : - ln b * y = - (y * ln b)) by ring_paths.
  rewrite e1, e2 in H. linarith.
Qed.

Lemma power_le_self (b e : R) : 0 ≤ b -> b ≤ 1 -> 1 ≤ e -> power b e ≤ b.
Proof.
  intros hb hb1 he. destruct (Rle_lt_dec b 0) as [l | l].
  - rewrite (power_nonpos_base b e l). exact hb.
  - refine (Rle_rewrite_r (power_one b hb) _). exact (power_le_exp_anti b 1 e l hb1 he).
Qed.

Lemma power_ge_self (b e : R) : 1 ≤ b -> 1 ≤ e -> b ≤ power b e.
Proof.
  intros hb he. assert (hb0 : 0 ≤ b) by (pose proof Rlt_0_1; linarith).
  refine (Rle_rewrite_l (power_one b hb0) _). exact (power_le_exp b 1 e hb he).
Qed.

Lemma power_le_one (b e : R) : 0 ≤ e -> b ≤ 1 -> power b e ≤ 1.
Proof.
  intros he hb. refine (Rle_rewrite_r (power_base_one e) _). exact (power_le_base b 1 e he hb).
Qed.
