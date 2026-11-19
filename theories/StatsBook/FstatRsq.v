(** Relationship between F-statistic and R².
    F = (R²/(p-1)) / ((1-R²)/(n-p)).
    StatProofBook P442 (fstat-rsq), whose theorem is this relation and
    its converse R² = 1 - 1 / (F (p-1)/(n-p) + 1) for a linear
    regression model compared with the constant-only model. This file
    models no regression: TSS, RSS, n and p are real numbers, F is
    written as ((TSS - RSS)/(p-1)) / (RSS/(n-p)), the form P442's proof
    reaches with RSS₀ = TSS, and only the first relation is proved;
    the converse is StatsBook/FstatRsqInv.

    Source: StatProofBook P442 (fstat-rsq), "Relationship between
    F-statistic and R²", Joram Soch, 2024-03-15,
    https://statproofbook.github.io/P/fstat-rsq.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the first part of the stated theorem, in terms of sums of squares);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibRatios.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Definition fstat (TSS RSS n p : R) : R :=
  ((TSS - RSS) / (p - 1)) / (RSS / (n - p)).

Definition fstat_from_rsq (R2 n p : R) : R :=
  (R2 / (p - 1)) / ((1 - R2) / (n - p)).

Lemma sub_sub : forall a b : R, a - (a - b) = b.
Proof. intros. cring_paths. Qed.

Theorem fstat_rsq : forall TSS RSS n p : R,
  0 < TSS -> 0 < RSS -> 0 < n - p -> 0 < p - 1 ->
  fstat TSS RSS n p = fstat_from_rsq (rsq TSS RSS) n p.
Proof.
  intros TSS RSS n p HT HR Hnp Hp.
  unfold fstat, fstat_from_rsq, rsq.
  rewrite (sub_sub 1 (RSS / TSS)).
  cfield_lra.
Qed.

End Classical.
