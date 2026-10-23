(** The expected value minimises the mean squared error.
    E[(X - c)^2] = E[X^2] - 2 c E[X] + c^2 = Var(X) + (c - mu)^2, so the
    mean squared error is at least Var(X), with equality at c = mu.
    StatProofBook P469 (mean-mse).

    Source: StatProofBook P469 (mean-mse), "The expected value minimizes the mean squared error", Joram Soch, 2024-09-13,
    https://statproofbook.github.io/P/mean-mse.
    Layer: StatsBook.
    Dependencies: Reals/Axioms, Derived,
    Ring, Order, Inequalities; StatsBook/StatsLibCov.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

(** The mean squared error of the constant c: E[(X - c)^2] expanded. *)
Definition mse_at (E_X2 E_X c : R) : R := E_X2 - 2 * c * E_X + c * c.

Example mse_at_unfold (a b c : R) : mse_at a b c = a - 2 * c * b + c * c := idpath.

Theorem mean_mse_decomp : forall E_X2 E_X c : R,
  mse_at E_X2 E_X c = variance E_X2 E_X + (c - E_X) * (c - E_X).
Proof.
  intros. unfold mse_at, variance. ring_paths.
Qed.

Theorem mean_mse_minimizer : forall E_X2 E_X c : R,
  mse_at E_X2 E_X E_X ≤ mse_at E_X2 E_X c.
Proof.
  intros E_X2 E_X c.
  refine (Rle_rewrite_l (mean_mse_decomp E_X2 E_X E_X)^
            (Rle_rewrite_r (mean_mse_decomp E_X2 E_X c)^ _)).
  refine (Rle_rewrite_l _
            (Rplus_le_compat_l (variance E_X2 E_X) 0 _ (Rle_0_sqr (c - E_X)))).
  ring_paths.
Qed.
