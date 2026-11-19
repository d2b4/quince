(** The Bernoulli distribution: the mass function p^x (1 - p)^(1 - x) on
    {0, 1} and its two values, the expectation, the second moment, the
    variance and the Shannon entropy, written as the two-term sums the
    pages expand.

    Source: StatProofBook, definitions shared by the Bernoulli proofs in
    this directory (P96, P22, P301); no single page.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order Pow.
From Quince.Analysis Require Import Exp Ln.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** E[X] = sum over x in {0, 1} of x P(X = x). *)
Definition E_bern (p : R) : R := 0 * (1 - p) + 1 * p.

(** E[X^2] = sum over x in {0, 1} of x^2 P(X = x). *)
Definition E_bern_sq (p : R) : R := 0 * 0 * (1 - p) + 1 * 1 * p.

(** Var(X) = E[X^2] - E[X]^2. *)
Definition Var_bern (p : R) : R := E_bern_sq p - E_bern p * E_bern p.

(** The mass function f(x | p) = p^x (1 - p)^(1 - x). *)
Definition bern_pmf (p : R) (x : nat) : R := pow p x * pow (1 - p) (1 - x)%nat.

(** The Shannon entropy in nats, H(X) = - sum f(x | p) ln f(x | p). *)
Definition H_bern (p : R) : R
  := - (bern_pmf p 0%nat * ln (bern_pmf p 0%nat) + bern_pmf p 1%nat * ln (bern_pmf p 1%nat)).

Example E_bern_unfold (p : R) : E_bern p = 0 * (1 - p) + 1 * p := idpath.
Example bern_pmf_1_unfold (p : R) : bern_pmf p 1%nat = pow p 1%nat * pow (1 - p) 0%nat := idpath.
Example H_bern_unfold (p : R)
  : H_bern p = - (bern_pmf p 0%nat * ln (bern_pmf p 0%nat) + bern_pmf p 1%nat * ln (bern_pmf p 1%nat))
  := idpath.

Lemma bern_pmf_0 (p : R) : bern_pmf p 0%nat = 1 - p.
Proof. unfold bern_pmf. rewrite pow_0, pow_1. cring_paths. Qed.

Lemma bern_pmf_1 (p : R) : bern_pmf p 1%nat = p.
Proof. unfold bern_pmf. rewrite pow_1, pow_0. cring_paths. Qed.

End Classical.
