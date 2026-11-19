(** The expected value minimises the mean squared error.
    E[(X - c)^2] = E[X^2] - 2 c E[X] + c^2 = Var(X) + (c - mu)^2, so the
    mean squared error is at least Var(X), with equality at c = mu.
    StatProofBook P469 (mean-mse), whose theorem is that the common mean
    of variables X_i is the argmin over a of E[(X_i - a)^2]. This file
    models no variable: the moments are real numbers, the expansion that
    opens P469's proof is the definition [mse_at], and the mean is shown
    a minimiser, not the unique one.

    Source: StatProofBook P469 (mean-mse), "The expected value minimizes the mean squared error", Salvador Balkus, 2024-09-13,
    https://statproofbook.github.io/P/mean-mse.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem in terms of moments); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** The mean squared error of the constant c: E[(X - c)^2] expanded. *)
Definition mse_at (E_X2 E_X c : R) : R := E_X2 - 2 * c * E_X + c * c.

Example mse_at_unfold (a b c : R) : mse_at a b c = a - 2 * c * b + c * c := idpath.

Theorem mean_mse_decomp : forall E_X2 E_X c : R,
  mse_at E_X2 E_X c = variance E_X2 E_X + (c - E_X) * (c - E_X).
Proof.
  intros. unfold mse_at, variance. cring_paths.
Qed.

Theorem mean_mse_minimizer : forall E_X2 E_X c : R,
  mse_at E_X2 E_X E_X ≤ mse_at E_X2 E_X c.
Proof.
  intros E_X2 E_X c.
  refine (Rle_rewrite_l (mean_mse_decomp E_X2 E_X E_X)^
            (Rle_rewrite_r (mean_mse_decomp E_X2 E_X c)^ _)).
  refine (Rle_rewrite_l _
            (Rplus_le_compat_l (variance E_X2 E_X) 0 _ (Rle_0_sqr (c - E_X)))).
  cring_paths.
Qed.

End Classical.
