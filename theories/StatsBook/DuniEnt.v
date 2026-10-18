(** Entropy of the discrete uniform distribution on {0, ..., n}:
    H(U) = ln (n + 1).
    StatProofBook P410 (duni-ent).

    Source: StatProofBook P410 (duni-ent), "Entropy of the discrete uniform distribution", Joram Soch, 2023-08-11,
    https://statproofbook.github.io/P/duni-ent.
    Layer: StatsBook.
    Dependencies: Reals/Axioms, Ring, Order, Inequalities, Sum;
    Analysis/Ln; StatsBook/StatsLibEntropy, DuniPmf.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities Sum.
From Quince.Analysis Require Import Exp Ln.
From Quince.StatsBook Require Import StatsLibEntropy DuniPmf.
Local Open Scope hierarchy_scope.

(** ln (1 / (n + 1)) = - ln (n + 1). *)
Lemma ln_duni_pmf (n k : nat) : ln (duni_pmf n k) = - ln (INR (S n)).
Proof.
  unfold duni_pmf. rewrite (ln_div _ _ Rlt_0_1 (INR_S_pos n)), ln_1. ring_paths.
Qed.

Theorem duni_ent (n : nat) : H_disc (duni_pmf n) n = ln (INR (S n)).
Proof.
  pose proof (INR_S_pos n) as Hn. unfold H_disc.
  rewrite (sum_eq _ (fun _ => duni_pmf n O * - ln (INR (S n))) n
             (fun i _ => ap (fun w => duni_pmf n i * w) (ln_duni_pmf n i))).
  rewrite sum_cte. unfold duni_pmf. field_lra.
Qed.
