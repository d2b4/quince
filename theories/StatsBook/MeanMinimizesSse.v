(** The sample mean minimises the sum of squared errors: for a non-empty
    list of reals, the constant with the least sum of squared residuals
    is the sample mean.

    Source: Original. The least-squares fact behind StatProofBook P369
    (anova1-ols) and P469 (mean-mse), which has no StatProofBook page
    of its own; reached through the ledger's StatProofBook route (a
    Rocq Stdlib proof kept outside the repository, then the HoTT port).
    Layer: StatsBook.
    Dependencies: StatsBook/StatsLibList; Reals/Axioms, Derived, Ring, Order,
    Inequalities.
    License: CC BY-SA 4.0, the license of this directory; see the
    LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.StatsBook Require Import StatsLibList.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Theorem mean_minimizes_sse (l : list R) (c : R)
  : (0 < length l)%nat -> sse (mean l) l ≤ sse c l.
Proof.
  intro H. refine (Rle_rewrite_r (sse_decomp_mean l c H)^ _).
  refine (Rle_rewrite_l _ (Rplus_le_compat_l (sse (mean l) l) 0 _
            (Rle_rewrite_r _ (Rmult_le_pos _ _ (INR_nonneg (length l))
                                (Rle_0_sqr (c - mean l)))))); ring_paths.
Qed.
