(** Relationship between F-statistic and R².
    StatProofBook P442 (fstat-rsq).
    F = (R²/(p-1)) / ((1-R²)/(n-p)).

    Source: StatProofBook P442 (fstat-rsq), "Relationship between
    F-statistic and R²", Joram Soch, 2024-03-15,
    https://statproofbook.github.io/P/fstat-rsq.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring,
        Order; StatsBook StatsLibRatios; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibRatios.
Local Open Scope hierarchy_scope.

Definition fstat (TSS RSS n p : R) : R :=
  ((TSS - RSS) / (p - 1)) / (RSS / (n - p)).

Definition fstat_from_rsq (R2 n p : R) : R :=
  (R2 / (p - 1)) / ((1 - R2) / (n - p)).

Lemma sub_sub : forall a b : R, a - (a - b) = b.
Proof. intros. ring_paths. Qed.

Theorem fstat_rsq : forall TSS RSS n p : R,
  0 < TSS -> 0 < RSS -> 0 < n - p -> 0 < p - 1 ->
  fstat TSS RSS n p = fstat_from_rsq (rsq TSS RSS) n p.
Proof.
  intros TSS RSS n p HT HR Hnp Hp.
  unfold fstat, fstat_from_rsq, rsq.
  field_paths.
  repeat split.
  - apply Rlt_Req_neq'; exact Hnp.
  - apply Rlt_Req_neq'; exact HT.
  - apply Rlt_Req_neq'.
    exact (transport (fun w => 0 < w) (sub_sub TSS RSS)^ HR).
  - apply Rlt_Req_neq'; exact Hp.
Qed.
