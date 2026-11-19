(** Entropy of the Bernoulli distribution:
    H(X) = - (p ln p + (1 - p) ln (1 - p)), in nats, with H(X) the
    two-term sum over the mass function of Bern(p) ([StatsLibBern]'s
    [H_bern]), not the entropy of a random variable.
    StatProofBook P334 (bern-ent), which states it in bits, with log_2.

    Source: StatProofBook P334 (bern-ent), "Entropy of the Bernoulli distribution", Joram Soch, 2022-09-02,
    https://statproofbook.github.io/P/bern-ent.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Analysis Require Import Exp Ln.
From Quince.StatsBook Require Import StatsLibBern.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem bern_ent (p : R) : H_bern p = - (p * ln p + (1 - p) * ln (1 - p)).
Proof. unfold H_bern. rewrite bern_pmf_0, bern_pmf_1. cring_paths. Qed.

End Classical.
