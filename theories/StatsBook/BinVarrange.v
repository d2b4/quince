(** Range of the variance of the binomial distribution: for p in
    [0, 1], 0 <= Var(X) <= n / 4, from Var(X) = n p (1 - p) and the
    range of the Bernoulli variance.
    StatProofBook P304 (bin-varrange).

    Source: StatProofBook P304 (bin-varrange), "Range of the variance of the binomial distribution", Joram Soch, 2022-01-27,
    https://statproofbook.github.io/P/bin-varrange.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.StatsBook Require Import StatsLibPMF StatsLibBin StatsLibBern BernVar BernVarrange.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem bin_var_range (n : nat) (p : R)
  : (0 ≤ p) * (p ≤ 1)
    -> ((0 ≤ Var_disc (bin_pmf n p) n) * (Var_disc (bin_pmf n p) n ≤ (INR n * (1 / 4))%hierarchy))%type.
Proof.
  intro Hp. destruct (bern_var_range p Hp) as [Hlo Hhi].
  assert (H : Var_disc (bin_pmf n p) n = INR n * Var_bern p).
  { rewrite bin_var, (bern_var p). cring_paths. }
  rewrite H. split.
  - exact (Rmult_le_pos _ _ (INR_nonneg n) Hlo).
  - exact (Rmult_le_compat_l _ _ _ (INR_nonneg n) Hhi).
Qed.

End Classical.
