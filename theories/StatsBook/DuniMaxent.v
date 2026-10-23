(** The discrete uniform distribution maximises entropy for finite
    support: H(P) <= ln (n + 1) for every mass function on {0, ..., n}
    with positive values, since H(P) = ln (n + 1) - KL[P || U].
    StatProofBook P411 (duni-maxent).

    Source: StatProofBook P411 (duni-maxent), "Discrete uniform distribution maximizes entropy for finite support", Joram Soch, 2023-08-18,
    https://statproofbook.github.io/P/duni-maxent.
    Layer: StatsBook.
    Dependencies: Reals/Axioms, Derived, Ring, Order, Inequalities, Sum;
    Analysis/Ln; StatsBook/StatsLibEntropy, DuniPmf, DuniEnt.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Sum.
From Quince.Analysis Require Import Exp Ln.
From Quince.StatsBook Require Import StatsLibEntropy DuniPmf DuniEnt.
Local Open Scope hierarchy_scope.

(** The cross-entropy of any distribution against the uniform one. *)
Lemma H_cross_duni (f : nat -> R) (n : nat)
  : sum_f_R0 f n = 1 -> H_cross_disc f (duni_pmf n) n = ln (INR (S n)).
Proof.
  intro Hs. unfold H_cross_disc.
  rewrite (sum_eq _ (fun i => - ln (INR (S n)) * f i) n
             (fun i _ => ap (fun w => f i * w) (ln_duni_pmf n i) @ Rmult_comm _ _)).
  rewrite sum_f_R0_scal, Hs. ring_paths.
Qed.

Theorem duni_maxent (f : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 < f i) -> sum_f_R0 f n = 1 -> H_disc f n ≤ ln (INR (S n)).
Proof.
  intros Hpos Hs.
  assert (Hu : forall i, (i <= n)%nat -> 0 < duni_pmf n i).
  { intros i _. exact (Rdiv_pos _ _ Rlt_0_1 (INR_S_pos n)). }
  pose proof (KL_disc_nonneg f (duni_pmf n) n Hpos Hu Hs (duni_pmf_sum_1 n)) as HKL.
  rewrite (KL_eq_Hcross_minus_H f (duni_pmf n) n Hpos Hu), (H_cross_duni f n Hs) in HKL.
  refine (Rle_rewrite_l _ (Rle_rewrite_r _
            (Rplus_le_compat (H_disc f n) (H_disc f n) 0 (ln (INR (S n)) - H_disc f n)
               (Rle_refl _) HKL))); ring_paths.
Qed.
