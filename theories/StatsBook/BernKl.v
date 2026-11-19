(** Kullback-Leibler divergence for the Bernoulli distribution:
    KL[Bern(p) || Bern(q)] = (1 - p) ln ((1 - p) / (1 - q)) + p ln (p / q).
    StatProofBook P419 (bern-kl): the first line of its (bern-KL-s2),
    with KL the two-term sum over the mass functions. The page's theorem
    is the form ln ((1 - p) / (1 - q)) + p ln (p (1 - q) / (q (1 - p))),
    which is not proved here.

    Source: StatProofBook P419 (bern-kl), "Kullback-Leibler divergence for the Bernoulli distribution", Joram Soch, 2023-10-13,
    https://statproofbook.github.io/P/bern-kl.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a step of the stated theorem's proof); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms.
From Quince.Analysis Require Import Exp Ln.
From Quince.StatsBook Require Import StatsLibBern.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** The divergence of Bern(q) from Bern(p), summed over the mass function. *)
Definition KL_bern (p q : R) : R
  := bern_pmf p 0%nat * ln (bern_pmf p 0%nat / bern_pmf q 0%nat)
     + bern_pmf p 1%nat * ln (bern_pmf p 1%nat / bern_pmf q 1%nat).

Example KL_bern_unfold (p q : R)
  : KL_bern p q = bern_pmf p 0%nat * ln (bern_pmf p 0%nat / bern_pmf q 0%nat)
                  + bern_pmf p 1%nat * ln (bern_pmf p 1%nat / bern_pmf q 1%nat)
  := idpath.

Theorem bern_kl (p q : R) : KL_bern p q = (1 - p) * ln ((1 - p) / (1 - q)) + p * ln (p / q).
Proof. unfold KL_bern. rewrite !bern_pmf_0, !bern_pmf_1. reflexivity. Qed.

End Classical.
