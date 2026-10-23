(** Information measures of distributions on {0, ..., n}: the Shannon
    entropy [H_disc], the Kullback-Leibler divergence [KL_disc] and the
    cross-entropy [H_cross_disc] in nats; the divergence as
    cross-entropy minus entropy, the non-negativity of the entropy, and
    Gibbs' inequality from ln x <= x - 1.

    Source: StatProofBook, definitions shared by the entropy proofs in
    this directory (P57, P113, P117, P410, P411); no single page.
    Layer: StatsBook.
    Dependencies: Reals/Axioms, Derived, Ring, Order, Inequalities, Sum;
    Analysis/Ln.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Sum.
From Quince.Analysis Require Import Exp Ln.
Local Open Scope hierarchy_scope.

(** * 1. Entropy, divergence, cross-entropy *)

(** H(P) = - sum p(i) ln p(i). *)
Definition H_disc (f : nat -> R) (n : nat) : R := - sum_f_R0 (fun i => f i * ln (f i)) n.

(** KL(P || Q) = sum p(i) ln (p(i) / q(i)). *)
Definition KL_disc (p q : nat -> R) (n : nat) : R := sum_f_R0 (fun i => p i * ln (p i / q i)) n.

(** H(P, Q) = - sum p(i) ln q(i). *)
Definition H_cross_disc (p q : nat -> R) (n : nat) : R := - sum_f_R0 (fun i => p i * ln (q i)) n.

Example H_disc_O (f : nat -> R) : H_disc f O = - (0 + f O * ln (f O)) := idpath.
Example KL_disc_O (p q : nat -> R) : KL_disc p q O = 0 + p O * ln (p O / q O) := idpath.
Example H_cross_disc_O (p q : nat -> R) : H_cross_disc p q O = - (0 + p O * ln (q O)) := idpath.

(** * 2. Divergence as cross-entropy minus entropy *)

Lemma KL_eq_Hcross_minus_H (p q : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 < p i) -> (forall i, (i <= n)%nat -> 0 < q i)
    -> KL_disc p q n = H_cross_disc p q n - H_disc p n.
Proof.
  intros Hp Hq. unfold KL_disc, H_cross_disc, H_disc.
  rewrite (sum_eq _ (fun i => p i * ln (p i) - p i * ln (q i)) n).
  - rewrite minus_sum. ring_paths.
  - intros i Hi. rewrite (ln_div _ _ (Hp i Hi) (Hq i Hi)). ring_paths.
Qed.

(** * 3. Order *)

Lemma sum_f_R0_nonpos (f : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> f i ≤ 0) -> sum_f_R0 f n ≤ 0.
Proof.
  intro h. refine (Rle_rewrite_r _ (sum_Rle f (fun _ => 0) n h)).
  rewrite sum_cte. ring_paths.
Qed.

Lemma H_disc_nonneg (f : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 < f i) -> (forall i, (i <= n)%nat -> f i ≤ 1)
    -> 0 ≤ H_disc f n.
Proof.
  intros Hpos Hle1. unfold H_disc. apply Ropp_0_le, sum_f_R0_nonpos.
  intros i Hi.
  refine (Rle_rewrite_r _ (Rmult_le_compat_l (f i) (ln (f i)) 0
                             (Rlt_le_incl _ _ (Hpos i Hi)) (ln_le_0 _ (Hpos i Hi) (Hle1 i Hi)))).
  ring_paths.
Qed.

(** Each term of the divergence is at least p(i) - q(i). *)
Lemma KL_term_lower (p q : R) : 0 < p -> 0 < q -> p - q ≤ p * ln (p / q).
Proof.
  intros Hp Hq.
  pose proof (ln_le_sub1 (q / p) (Rdiv_pos _ _ Hq Hp)) as Hln.
  rewrite (ln_div _ _ Hq Hp) in Hln.
  pose proof (Ropp_le_contravar _ _ (Rmult_le_compat_l p _ _ (Rlt_le_incl _ _ Hp) Hln)) as H.
  rewrite (ln_div _ _ Hp Hq).
  refine (Rle_rewrite_r _ (Rle_rewrite_l _ H)); [ring_paths | field_lra].
Qed.

(** Gibbs' inequality. *)
Lemma KL_disc_nonneg (p q : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 < p i) -> (forall i, (i <= n)%nat -> 0 < q i)
    -> sum_f_R0 p n = 1 -> sum_f_R0 q n = 1 -> 0 ≤ KL_disc p q n.
Proof.
  intros Hp Hq Hsp Hsq. unfold KL_disc.
  refine (Rle_rewrite_l _ (sum_Rle (fun i => p i - q i) _ n
                             (fun i Hi => KL_term_lower _ _ (Hp i Hi) (Hq i Hi)))).
  rewrite minus_sum, Hsp, Hsq. ring_paths.
Qed.
