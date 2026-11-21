(** Information measures of distributions on {0, ..., n}: the Shannon
    entropy [H_disc], the Kullback-Leibler divergence [KL_disc] and the
    cross-entropy [H_cross_disc] in nats, with the two bounds the
    entropy proofs share: a sum of non-positive terms is non-positive
    ([sum_f_R0_nonpos]), and each term of the divergence is at least
    [p - q] for positive [p], [q] ([KL_term_lower], from ln x <= x - 1).
    The divergence as cross-entropy minus entropy, the non-negativity of
    the entropy and Gibbs' inequality are StatsBook/EntZero's, for
    masses that may vanish.

    Source: StatProofBook, definitions shared by the entropy proofs in
    this directory (P57, P113, P117, P410, P411); no single page.
    Layer: StatsBook.
    Provenance: StatProofBook; module (shared library); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 131 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Sum.
From Quince.Analysis Require Import Ln.
Local Open Scope hierarchy_scope.

(** * 1. Entropy, divergence, cross-entropy *)

(** H(P) = - sum p(i) ln p(i). *)
Definition H_disc `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : nat -> R) (n : nat) : R := - sum_f_R0 (fun i => f i * ln (f i)) n.

(** KL(P || Q) = sum p(i) ln (p(i) / q(i)). *)
Definition KL_disc `{lem : ExcludedMiddle} `{ua : Univalence}
  (p q : nat -> R) (n : nat) : R := sum_f_R0 (fun i => p i * ln (p i / q i)) n.

(** H(P, Q) = - sum p(i) ln q(i). *)
Definition H_cross_disc `{lem : ExcludedMiddle} `{ua : Univalence}
  (p q : nat -> R) (n : nat) : R := - sum_f_R0 (fun i => p i * ln (q i)) n.

Example H_disc_O `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : nat -> R) : H_disc f O = - (0 + f O * ln (f O)) := idpath.
Example KL_disc_O `{lem : ExcludedMiddle} `{ua : Univalence}
  (p q : nat -> R) : KL_disc p q O = 0 + p O * ln (p O / q O) := idpath.
Example H_cross_disc_O `{lem : ExcludedMiddle} `{ua : Univalence}
  (p q : nat -> R) : H_cross_disc p q O = - (0 + p O * ln (q O)) := idpath.

(** * 2. Order *)

Lemma sum_f_R0_nonpos `{ua : Univalence} (f : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> f i ≤ 0) -> sum_f_R0 f n ≤ 0.
Proof.
  intro h. refine (Rle_rewrite_r _ (sum_Rle f (fun _ => 0) n h)).
  rewrite sum_cte. cring_paths.
Qed.

(** Each term of the divergence is at least p(i) - q(i). *)
Lemma KL_term_lower `{lem : ExcludedMiddle} `{ua : Univalence}
  (p q : R) : 0 < p -> 0 < q -> p - q ≤ p * ln (p / q).
Proof.
  intros Hp Hq.
  pose proof (ln_le_sub1 (q / p) (Rdiv_pos _ _ Hq Hp)) as Hln.
  rewrite (ln_div _ _ Hq Hp) in Hln.
  pose proof (Ropp_le_contravar _ _ (Rmult_le_compat_l p _ _ (Rlt_le_incl _ _ Hp) Hln)) as H.
  rewrite (ln_div _ _ Hp Hq).
  refine (Rle_rewrite_r _ (Rle_rewrite_l _ H)); [cring_paths | cfield_lra].
Qed.
