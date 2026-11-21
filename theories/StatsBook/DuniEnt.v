(** Entropy of the discrete uniform distribution on {0, ..., n}:
    H(U) = ln (n + 1). Also the cross-entropy of any mass function
    against the uniform one, H(P, U) = ln (n + 1) ([H_cross_duni]), which
    StatsBook/EntZero's proof of P411 uses.
    StatProofBook P410 (duni-ent).

    Source: StatProofBook P410 (duni-ent), "Entropy of the discrete uniform distribution", Joram Soch, 2023-08-11,
    https://statproofbook.github.io/P/duni-ent.
    Layer: StatsBook.
    Provenance: StatProofBook; module P410 (duni-ent); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 24 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities Sum.
From Quince.Analysis Require Import Ln.
From Quince.StatsBook Require Import StatsLibEntropy DuniPmf.
Local Open Scope hierarchy_scope.

(** ln (1 / (n + 1)) = - ln (n + 1). *)
Lemma ln_duni_pmf `{lem : ExcludedMiddle} `{ua : Univalence}
  (n k : nat) : ln (duni_pmf n k) = - ln (INR (S n)).
Proof.
  unfold duni_pmf. rewrite (ln_div _ _ Rlt_0_1 (INR_S_pos n)), ln_1. cring_paths.
Qed.

(** The cross-entropy of any distribution against the uniform one. *)
Lemma H_cross_duni `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) (n : nat)
  : sum_f_R0 f n = 1 -> H_cross_disc f (duni_pmf n) n = ln (INR (S n)).
Proof.
  intro Hs. unfold H_cross_disc.
  rewrite (sum_eq _ (fun i => - ln (INR (S n)) * f i) n
             (fun i _ => ap (fun w => f i * w) (ln_duni_pmf n i) @ Rmult_comm _ _)).
  rewrite sum_f_R0_scal, Hs. cring_paths.
Qed.

Theorem duni_ent `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) : H_disc (duni_pmf n) n = ln (INR (S n)).
Proof.
  pose proof (INR_S_pos n) as Hn. unfold H_disc.
  rewrite (sum_eq _ (fun _ => duni_pmf n O * - ln (INR (S n))) n
             (fun i _ => ap (fun w => duni_pmf n i * w) (ln_duni_pmf n i))).
  rewrite sum_cte. unfold duni_pmf. cfield_lra.
Qed.
