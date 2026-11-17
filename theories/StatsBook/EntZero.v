(** Shannon entropy and Kullback-Leibler divergence for mass functions
    that may vanish. This file asks only [0 ≤ p i] of the masses on
    {0, ..., n}, and for the divergence that [q] be positive wherever
    [p] is, so that [KL[P ‖ Q]] is finite; StatsBook/EntNonneg, KlEnt,
    KlNonneg and DuniMaxent state the pages for positive masses, as
    instances of these theorems. The convention [0 ln 0 = 0] of
    P57 needs no definition: [StatsLibEntropy]'s sums have the terms
    [p i * ln (p i)], [p i * ln (q i)] and [p i * ln (p i / q i)], each
    [0] where [p i = 0], whatever [ln 0] is.

    It proves: P57, the entropy non-negative for masses in [[0, 1]],
    on {0, ..., n} ([ent_nonneg0]) and for countable support, as the sum
    of a convergent series ([ent_series_nonneg]); P113,
    [KL[P ‖ Q] = H(P, Q) - H(P)] ([kl_ent0]); P117, [KL[P ‖ Q] ≥ 0] for
    mass functions summing to one ([kl_nonneg0]), and [KL[P ‖ Q] = 0]
    iff [P = Q] ([kl_zero_iff]), through the equality case of
    [ln x ≤ x - 1] ([ln_eq_sub1]); and P411, the uniform entropy
    [ln (n + 1)] maximal ([duni_maxent0]). P117 gives the equality case
    through Gibbs' inequality, whose equality case it states without
    proof; here it is proved term by term.

    Source: StatProofBook P57 (ent-nonneg), "Non-negativity of the
    Shannon entropy", Joram Soch, 2020-02-19,
    https://statproofbook.github.io/P/ent-nonneg; P113 (kl-ent),
    "Relation of discrete Kullback-Leibler divergence to Shannon
    entropy", Joram Soch, 2020-05-27, https://statproofbook.github.io/P/kl-ent; P117
    (kl-nonneg), "Non-negativity of the Kullback-Leibler divergence",
    Joram Soch, 2020-05-31, https://statproofbook.github.io/P/kl-nonneg;
    P411 (duni-maxent), "Discrete uniform distribution maximizes entropy
    for finite support", Joram Soch, 2023-08-18,
    https://statproofbook.github.io/P/duni-maxent; read at commit
    c93146bf.

    Contents:
    1. The equality case of ln x ≤ x - 1
    2. Terms and sums
    3. Entropy
    4. Divergence
    5. The uniform distribution

    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorems); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Sum.
From Quince.Analysis Require Import Exp Ln Series.
From Quince.StatsBook Require Import StatsLibEntropy DuniPmf DuniEnt.
Local Open Scope hierarchy_scope.

(** * 1. The equality case of ln x ≤ x - 1 *)

(** [ln x = x - 1] only at [x = 1]: with [y = x - 1],
    [(1 + y/2)² ≤ exp (y/2)² = exp y = x = (1 + y/2)² - (y/2)²]. *)
Lemma ln_eq_sub1 (x : R) : 0 < x -> ln x = x - 1 -> x = 1.
Proof.
  intros Hx He.
  assert (Ha : 0 ≤ 1 + (x - 1) / 2).
  { refine (Rle_rewrite_r (y := (x + 1) * / 2) _
              (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (Rplus_lt_0_compat _ _ Hx Rlt_0_1)
                                  (Rinv_pos _ Rlt_0_2)))).
    field_lra. exact (Rlt_Req_neq' _ Rlt_0_2). }
  pose proof (exp_ineq1_le ((x - 1) / 2)) as Hz.
  pose proof (Rmult_le_compat_l _ _ _ Ha Hz) as H1.
  pose proof (Rmult_le_compat_r _ _ _ (Rle_trans _ _ _ Ha Hz) Hz) as H2.
  pose proof (Rle_trans _ _ _ H1 H2) as H3.
  assert (Ee : exp (x - 1) = x) by (rewrite <- He; exact (exp_ln x Hx)).
  rewrite <- exp_half, Ee in H3.
  pose proof (Rplus_le_compat_r _ _ (- x) H3) as H4.
  assert (H5 : ((x - 1) / 2) * ((x - 1) / 2) ≤ 0).
  { refine (Rle_rewrite_l _ (Rle_rewrite_r _ H4)); [ | ring_paths].
    field_lra. exact (Rlt_Req_neq' _ Rlt_0_2). }
  destruct (R_decpaths ((x - 1) / 2) 0) as [e | ne].
  - assert (Ex : x = 2 * ((x - 1) / 2) + 1).
    { field_lra. exact (Rlt_Req_neq' _ Rlt_0_2). }
    rewrite Ex, e. ring_paths.
  - destruct (Rlt_irrefl _ (Rle_lt_trans _ _ _ H5 (Rsqr_pos _ ne))).
Qed.

(** * 2. Terms and sums *)

(** A term of the entropy sum, [0] at [a = 0]. *)
Lemma ent_term_nonpos (a : R) : 0 ≤ a -> a ≤ 1 -> a * ln a ≤ 0.
Proof.
  intros [Hlt | Heq] H1.
  - refine (Rle_rewrite_r _ (Rmult_le_compat_l a (ln a) 0
                               (Rlt_le_incl _ _ Hlt) (ln_le_0 _ Hlt H1))).
    ring_paths.
  - rewrite <- Heq. apply Rle_of_eq. ring_paths.
Qed.

(** A term of the divergence: [p - q ≤ p ln (p / q)], also at [p = 0]. *)
Lemma kl_term_lower0 (p q : R)
  : 0 ≤ p -> 0 ≤ q -> (0 < p -> 0 < q) -> p - q ≤ p * ln (p / q).
Proof.
  intros [Hlt | Heq] Hq Hpq.
  - exact (KL_term_lower _ _ Hlt (Hpq Hlt)).
  - rewrite <- Heq.
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Ropp_le_contravar _ _ Hq))); ring_paths.
Qed.

(** Equality in [kl_term_lower0] only at [p = q]. *)
Lemma kl_term_eq (p q : R)
  : 0 ≤ p -> 0 ≤ q -> (0 < p -> 0 < q) -> p * ln (p / q) = p - q -> p = q.
Proof.
  intros [Hlt | Heq] Hq Hpq He.
  - pose proof (Hpq Hlt) as Hq'.
    rewrite (ln_div _ _ Hlt Hq') in He.
    assert (Ht : ln (q / p) = q / p - 1).
    { rewrite (ln_div _ _ Hq' Hlt).
      refine (_ @ ap (fun w => - w / p) He @ _);
        (field_lra; exact (Rlt_Req_neq' _ Hlt)). }
    pose proof (ln_eq_sub1 _ (Rdiv_pos _ _ Hq' Hlt) Ht) as H1.
    refine (_ @ ap (fun w => w * p) H1^ @ _); [ring_paths | ].
    field_lra.
  - rewrite <- Heq in He |- *.
    refine (_ @ ap (fun w => - w) He @ _); ring_paths.
Qed.

(** Non-negative terms summing to [0] all vanish. *)
Lemma sum_nonneg_zero_le (f : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 ≤ f i) -> sum_f_R0 f n = 0
    -> forall i, (i <= n)%nat -> f i = 0.
Proof.
  induction n as [ | n IH]; intros Hf Hs i Hi.
  - rewrite (path_zero_leq_zero_r i Hi).
    apply Rle_antisym; [ | exact (Hf 0%nat (leq_refl _))].
    rewrite sum_f_R0_zero in Hs.
    exact (Rle_of_eq _ _ ((Rplus_0_l _)^ @ Hs)).
  - rewrite tech5 in Hs.
    assert (Hn : forall j, (j <= n)%nat -> 0 ≤ f j).
    { intros j Hj. exact (Hf j (leq_succ_r Hj)). }
    pose proof (sum_f_R0_nonneg_bounded f n Hn) as Ha.
    pose proof (Hf _ (leq_refl _)) as Hb.
    assert (Hb0 : f (S n) = 0).
    { apply Rle_antisym; [ | exact Hb].
      refine (Rle_rewrite_l _ (Rle_rewrite_r Hs (Rplus_le_compat_r _ _ (f (S n)) Ha))).
      ring_paths. }
    assert (Ha0 : sum_f_R0 f n = 0).
    { refine (_ @ Hs). rewrite Hb0. ring_paths. }
    destruct (leq_succ_dichotomy Hi) as [e | Hi'].
    + rewrite e. exact Hb0.
    + exact (IH Hn Ha0 i Hi').
Qed.

(** * 3. Entropy *)

(** P57 on {0, ..., n}, for masses in [[0, 1]]. *)
Theorem ent_nonneg0 (f : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 ≤ f i) -> (forall i, (i <= n)%nat -> f i ≤ 1)
    -> 0 ≤ H_disc f n.
Proof.
  intros H0 H1. unfold H_disc. apply Ropp_0_le, sum_f_R0_nonpos.
  intros i Hi. exact (ent_term_nonpos _ (H0 i Hi) (H1 i Hi)).
Qed.

(** P57 for countable support: the entropy [- Σᵢ f i ln (f i)], when the
    series converges, is non-negative. *)
Theorem ent_series_nonneg (f : nat -> R) (h : R)
  : (forall i, 0 ≤ f i) -> (forall i, f i ≤ 1)
    -> infinite_sum (fun i => - (f i * ln (f i))) h -> 0 ≤ h.
Proof.
  intros H0 H1 Hs. refine (infinite_sum_nonneg _ _ _ Hs).
  intro i. exact (Ropp_0_le _ (ent_term_nonpos _ (H0 i) (H1 i))).
Qed.

(** * 4. Divergence *)

(** P113, with [q] positive wherever [p] is. *)
Theorem kl_ent0 (p q : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 ≤ p i) -> (forall i, (i <= n)%nat -> 0 < p i -> 0 < q i)
    -> KL_disc p q n = H_cross_disc p q n - H_disc p n.
Proof.
  intros Hp Hpq. unfold KL_disc, H_cross_disc, H_disc.
  rewrite (sum_eq _ (fun i => p i * ln (p i) - p i * ln (q i)) n).
  - rewrite minus_sum. ring_paths.
  - intros i Hi. destruct (Hp i Hi) as [Hlt | Heq].
    + rewrite (ln_div _ _ Hlt (Hpq i Hi Hlt)). ring_paths.
    + rewrite <- Heq. ring_paths.
Qed.

(** P117, first part: Gibbs' inequality. *)
Theorem kl_nonneg0 (p q : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 ≤ p i) -> (forall i, (i <= n)%nat -> 0 ≤ q i)
    -> (forall i, (i <= n)%nat -> 0 < p i -> 0 < q i)
    -> sum_f_R0 p n = 1 -> sum_f_R0 q n = 1 -> 0 ≤ KL_disc p q n.
Proof.
  intros Hp Hq Hpq Hsp Hsq. unfold KL_disc.
  refine (Rle_rewrite_l _ (sum_Rle (fun i => p i - q i) _ n
                             (fun i Hi => kl_term_lower0 _ _ (Hp i Hi) (Hq i Hi) (Hpq i Hi)))).
  rewrite minus_sum, Hsp, Hsq. ring_paths.
Qed.

(** P117, second part: [KL[P ‖ Q] = 0] iff [P = Q] on {0, ..., n}. *)
Theorem kl_zero_iff (p q : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 ≤ p i) -> (forall i, (i <= n)%nat -> 0 ≤ q i)
    -> (forall i, (i <= n)%nat -> 0 < p i -> 0 < q i)
    -> sum_f_R0 p n = 1 -> sum_f_R0 q n = 1
    -> (KL_disc p q n = 0 -> forall i, (i <= n)%nat -> p i = q i)
       * ((forall i, (i <= n)%nat -> p i = q i) -> KL_disc p q n = 0).
Proof.
  intros Hp Hq Hpq Hsp Hsq. split.
  - intros HK.
    pose (d := fun i => p i * ln (p i / q i) - (p i - q i)).
    assert (Hd : forall i, (i <= n)%nat -> 0 ≤ d i).
    { intros i Hi. unfold d.
      refine (Rle_rewrite_l _ (Rplus_le_compat_r _ _ (- (p i - q i))
                                 (kl_term_lower0 _ _ (Hp i Hi) (Hq i Hi) (Hpq i Hi)))).
      ring_paths. }
    assert (Hs : sum_f_R0 d n = 0).
    { unfold d. rewrite minus_sum, minus_sum, Hsp, Hsq.
      unfold KL_disc in HK. rewrite HK. ring_paths. }
    intros i Hi.
    apply (kl_term_eq _ _ (Hp i Hi) (Hq i Hi) (Hpq i Hi)).
    pose proof (sum_nonneg_zero_le d n Hd Hs i Hi) as H0. unfold d in H0.
    refine (_ @ ap (fun w => w + (p i - q i)) H0 @ _); ring_paths.
  - intros He. unfold KL_disc.
    rewrite (sum_eq _ (fun _ => 0) n).
    + rewrite sum_cte. ring_paths.
    + intros i Hi. destruct (Hp i Hi) as [Hlt | Heq].
      * rewrite <- (He i Hi), (Rinv_l _ (Rlt_neq _ Hlt)), ln_1. ring_paths.
      * rewrite <- Heq. ring_paths.
Qed.

(** * 5. The uniform distribution *)

(** P411, for masses that may vanish. *)
Theorem duni_maxent0 (f : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 ≤ f i) -> sum_f_R0 f n = 1 -> H_disc f n ≤ ln (INR (S n)).
Proof.
  intros H0 Hs.
  assert (Hu : forall i, (i <= n)%nat -> 0 < duni_pmf n i).
  { intros i _. exact (Rdiv_pos _ _ Rlt_0_1 (INR_S_pos n)). }
  pose proof (kl_nonneg0 f (duni_pmf n) n H0 (fun i Hi => Rlt_le_incl _ _ (Hu i Hi))
                (fun i Hi _ => Hu i Hi) Hs (duni_pmf_sum_1 n)) as HKL.
  rewrite (kl_ent0 f (duni_pmf n) n H0 (fun i Hi _ => Hu i Hi)), (H_cross_duni f n Hs) in HKL.
  refine (Rle_rewrite_l _ (Rle_rewrite_r _
            (Rplus_le_compat (H_disc f n) (H_disc f n) 0 (ln (INR (S n)) - H_disc f n)
               (Rle_refl _) HKL))); ring_paths.
Qed.
