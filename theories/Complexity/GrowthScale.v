(** The growth scale. Along [n], a smaller real
    power is [o] of a larger one, a logarithm is [o] of every positive
    power, and every power is [o] of every exponential [aⁿ] with [a >
    1]. The power case divides: [n^b = n^a n^(b-a)] and [n^(b-a) ≥ 1/ε]
    from a start found by [archimedes]. The logarithm is [O] of
    [n^(ε/2)], by [ε/2 · ln n = ln (n^(ε/2)) ≤ n^(ε/2)] ([ln_le_sub1]),
    which is [o] of [n^ε]. For the exponential, [exp_ge_pow] at
    [n ln a] bounds [n^(k+1)] by a constant times [aⁿ], and [n^k] is
    [o] of [n^(k+1)]; a real power [n^b] is [O] of [n^k] for a natural
    [k > b].

    Original, following Lehman, Leighton and Meyer, "Mathematics for
    Computer Science" (revised 2018-06-06), section 14.7: Lemma 14.7.2
    ((14.30), [x^a = o(x^b)] for [0 ≤ a < b]) and Lemma 14.7.3
    ([log_a x = o(x^ε)] for [a > 1], [ε > 0]), page 630, and Corollary
    14.7.4 ([x^b = o(a^x)] for [a > 1]), page 631, read in the rendered
    pages. Statements only; the proofs are written here. The statements here drop the hypotheses [0 ≤ a] of (14.30)
    and [a > 1] of Lemma 14.7.3, which the proofs do not use.

    Contents:
    1. Powers
    2. Logarithms
    3. Exponentials

    Layer: Complexity.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Ring Order Inequalities Abs AbsTriangle
  Archimedean Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln Rpower RealPower ExpPolyDecay.
From Quince.Complexity Require Import Asymptotic AsymptoticSmall.

Local Open Scope hierarchy_scope.

(** * 1. Powers *)

(** [n^a = o(n^b)] for [a < b] (Lemma 14.7.2, (14.30)). *)
Lemma power_little_o `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R) (hab : a < b)
  : little_o (fun n => power (INR n) a) (fun n => power (INR n) b).
Proof.
  intros eps he.
  assert (hd : 0 < b - a) by linarith.
  assert (hi : 0 < / eps) by exact (Rinv_pos _ he).
  pose proof (power_pos (/ eps) (/ (b - a)) hi) as hX.
  pose proof (archimedes (power (/ eps) (/ (b - a)))) as k. strip_truncations. destruct k as [k hk].
  refine (tr (k; fun n hn => _)); cbn.
  pose proof (INR_le _ _ hn) as hkn.
  assert (hx : 0 < INR n) by linarith.
  rewrite !(Rabs_pos_eq _ (power_nonneg _ _)).
  assert (eb : b = a + (b - a)) by cring_paths.
  rewrite eb, (power_plus _ _ _ hx).
  (* [n^(b-a) ≥ (ε^(-1/(b-a)))^(b-a) = 1/ε]. *)
  assert (h1 : / eps ≤ power (INR n) (b - a)).
  { rewrite <- (power_cancel_inv (/ eps) (b - a) (Rlt_le_incl _ _ hi) hd).
    exact (power_le_base _ _ _ (Rlt_le_incl _ _ hd) (Rlt_le_incl _ _ (Rlt_le_trans _ _ _ hk hkn))). }
  assert (h2 : 1 ≤ eps * power (INR n) (b - a)).
  { rewrite <- (Rinv_l eps (Rlt_neq _ he)).
    exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ he) h1). }
  pose proof (Rmult_le_compat_l _ _ _ (power_nonneg (INR n) a) h2) as h3.
  rewrite Rmult_1_r in h3.
  rewrite Rmult_assoc, (Rmult_comm eps), <- Rmult_assoc. exact h3.
Qed.

(** [n^0 = 1] is [o] of [n]. *)
Example one_little_o_id `{lem : ExcludedMiddle} `{ua : Univalence}
  : little_o (fun n => power (INR n) 0) (fun n => power (INR n) 1)
  := power_little_o 0 1 Rlt_0_1.

(** * 2. Logarithms *)

(** [ln n ≤ n^ε / ε] from [n = 1] on. *)
Lemma ln_big_o_power `{lem : ExcludedMiddle} `{ua : Univalence} (eps : R) (he : 0 < eps)
  : big_o (fun n => ln (INR n)) (fun n => power (INR n) eps).
Proof.
  refine (big_o_intro _ _ (/ eps) 1 (fun n hn => _)).
  pose proof (INR_le _ _ hn) as h1.
  assert (e1 : INR 1 = 1) by (cbn; cring_paths).
  rewrite e1 in h1.
  assert (hx : 0 < INR n) by linarith.
  pose proof (ln_le _ _ Rlt_0_1 h1) as hl. rewrite ln_1 in hl.
  pose proof (power_pos (INR n) eps hx) as hp.
  rewrite (Rabs_pos_eq _ hl), (Rabs_pos_eq _ (Rlt_le_incl _ _ hp)).
  pose proof (ln_le_sub1 _ hp) as h2.
  rewrite (power_pos_base _ _ hx), ln_Rpower, <- (power_pos_base _ _ hx) in h2.
  assert (h3 : eps * ln (INR n) ≤ power (INR n) eps) by linarith.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ he)) h3) as h4.
  rewrite Rmult_assoc in h4.
  rewrite Ring.Rinv_l_left, Rmult_1_l in h4; [exact h4 | exact (Rlt_neq _ he)].
Qed.

(** [ln n = o(n^ε)] for [ε > 0] (Lemma 14.7.3, base [e]): [O(n^(ε/2))]
    and [n^(ε/2) = o(n^ε)]. *)
Lemma ln_little_o_power `{lem : ExcludedMiddle} `{ua : Univalence} (eps : R) (he : 0 < eps)
  : little_o (fun n => ln (INR n)) (fun n => power (INR n) eps).
Proof.
  assert (h2 : 0 < eps / 2) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ Rlt_0_2)).
  assert (h3 : eps / 2 < eps).
  { assert (e : eps / 2 + eps / 2 = eps) by (cfield_paths; repeat split; positivity).
    linarith. }
  exact (big_o_little_o_trans _ _ _ (ln_big_o_power _ h2) (power_little_o _ _ h3)).
Qed.

(** [log_a n = ln n / ln a = o(n^ε)] (Lemma 14.7.3), by (14.29). *)
Lemma log_little_o_power `{lem : ExcludedMiddle} `{ua : Univalence} (a eps : R) (he : 0 < eps)
  : little_o (fun n => ln (INR n) / ln a) (fun n => power (INR n) eps).
Proof.
  intros d hd.
  refine (eventually_map _ _ (fun n h => _)
            (little_o_scal (/ ln a) _ _ (ln_little_o_power eps he) d hd)); cbn in h |- *.
  rewrite Rmult_comm. exact h.
Qed.

(** * 3. Exponentials *)

(** [n^k = o(n^(k+1))]: eventually [ε n ≥ 1]. *)
Lemma pow_little_o_pow_S `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat)
  : little_o (fun n => pow (INR n) k) (fun n => pow (INR n) (S k)).
Proof.
  intros eps he.
  pose proof (archimedes (/ eps)) as N. strip_truncations. destruct N as [N hN].
  refine (tr (N; fun n hn => _)); cbn.
  pose proof (INR_le _ _ hn) as h1.
  rewrite Rabs_mult, (Rabs_pos_eq (INR n) (INR_nonneg _)).
  assert (h2 : 1 ≤ eps * INR n).
  { rewrite <- (Rinv_l eps (Rlt_neq _ he)).
    exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ he)
             (Rlt_le_incl _ _ (Rlt_le_trans _ _ _ hN h1))). }
  pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos (pow (INR n) k)) h2) as h3.
  rewrite Rmult_1_l, <- Rmult_assoc in h3. exact h3.
Qed.

(** [n^(k+1) ≤ C⁻¹ aⁿ] for every [n], with [C = (ln a / (k+1))^(k+1)]:
    [exp_ge_pow] at [n ln a]. *)
Lemma pow_big_o_exp `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (a : R) (ha : 1 < a)
  : big_o (fun n => pow (INR n) (S k)) (fun n => pow a n).
Proof.
  assert (ha0 : 0 < a) by linarith.
  assert (hL : 0 < ln a) by (rewrite <- ln_1; exact (ln_increasing _ _ Rlt_0_1 ha)).
  pose proof (INR_S_pos k) as hm.
  assert (hC : 0 < pow (ln a / INR (S k)) (S k))
    by exact (pow_lt _ _ (Rmult_lt_0_compat _ _ hL (Rinv_pos _ hm))).
  refine (big_o_intro _ _ (/ pow (ln a / INR (S k)) (S k)) 0 (fun n _ => _)).
  rewrite (Rabs_pos_eq _ (pow_le _ _ (INR_nonneg _))),
    (Rabs_pos_eq _ (pow_le _ _ (Rlt_le_incl _ _ ha0))).
  pose proof (exp_ge_pow (INR n * ln a) k
                (Rmult_le_pos _ _ (INR_nonneg _) (Rlt_le_incl _ _ hL))) as h.
  rewrite exp_nat_mult, (exp_ln _ ha0) in h.
  assert (e : INR n * ln a / INR (S k) = INR n * (ln a / INR (S k))) by cring_paths.
  rewrite e, pow_mult_distrib in h.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hC)) h) as h2.
  refine (Rle_trans _ _ _ (Rle_of_eq _ _ _) h2).
  cfield_paths. repeat split; positivity.
Qed.

(** [n^k = o(aⁿ)] for [a > 1] (Corollary 14.7.4, natural exponents). *)
Lemma pow_little_o_exp `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (a : R) (ha : 1 < a)
  : little_o (fun n => pow (INR n) k) (fun n => pow a n).
Proof. exact (little_o_big_o_trans _ _ _ (pow_little_o_pow_S k) (pow_big_o_exp k a ha)). Qed.

(** [n^b = o(aⁿ)] for real [b] and [a > 1] (Corollary 14.7.4): [n^b ≤
    n^k] for [n ≥ 1] and a natural [k > b]. *)
Lemma power_little_o_exp `{lem : ExcludedMiddle} `{ua : Univalence} (b a : R) (ha : 1 < a)
  : little_o (fun n => power (INR n) b) (fun n => pow a n).
Proof.
  intros eps he.
  pose proof (archimedes b) as k. strip_truncations. destruct k as [k hk].
  refine (big_o_little_o_trans _ _ _ _ (pow_little_o_exp k a ha) eps he).
  refine (big_o_intro _ _ 1 1 (fun n hn => _)).
  pose proof (INR_le _ _ hn) as h1.
  assert (e1 : INR 1 = 1) by (cbn; cring_paths).
  rewrite e1 in h1.
  assert (hx : 0 < INR n) by linarith.
  rewrite (Rabs_pos_eq _ (power_nonneg _ _)), (Rabs_pos_eq _ (pow_le _ _ (INR_nonneg _))),
    Rmult_1_l, <- (Rpower_pow _ _ hx), <- (power_pos_base _ _ hx).
  exact (power_le_exp _ _ _ h1 (Rlt_le_incl _ _ hk)).
Qed.
