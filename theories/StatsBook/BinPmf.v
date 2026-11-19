(** Probability mass function of the binomial distribution:
    f(k | n, p) = C(n, k) p^k (1 - p)^(n - k) on {0, ..., n}, which is
    non-negative for p in [0, 1] and sums to one by the binomial
    theorem.
    StatProofBook P97 (bin-pmf), whose theorem is that a variable
    X ~ Bin(n, p), the count of successes in n independent trials, has
    this mass function. This file models no variable: the formula is the
    definition [bin_pmf], and what is proved, which P97 does not state,
    is that it is a probability mass function.

    Source: StatProofBook P97 (bin-pmf), "Probability mass function of the binomial distribution", Joram Soch, 2020-05-11,
    https://statproofbook.github.io/P/bin-pmf.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a fact about the stated theorem's formula); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Order Sum.
From Quince.StatsBook Require Import StatsLibBin.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem bin_pmf_valid (n : nat) (p : R)
  : 0 ≤ p -> 0 ≤ 1 - p
    -> ((forall k, (k <= n)%nat -> 0 ≤ bin_pmf n p k) * (sum_f_R0 (bin_pmf n p) n = 1))%type.
Proof. intros Hp Hq. exact (fun k _ => bin_pmf_nonneg n p k Hp Hq, bin_pmf_sum_1 n p). Qed.

End Classical.
