(** Method of moments for Wald-distributed data.
    With E[X] = alpha / gamma and Var(X) = alpha / gamma^3 the
    estimators are gamma = sqrt(m / v) and alpha = sqrt(m^3 / v); the
    squared forms gamma^2 = m / v and alpha^2 = m^3 / v are proved;
    StatsBook/WaldMomeEst has the square roots over a sample.
    StatProofBook P423 (wald-mome).

    Source: StatProofBook P423 (wald-mome), "Method of moments for Wald-distributed data",
    Thomas J. Faulkenberry, 2023-10-30,
    https://statproofbook.github.io/P/wald-mome.
    Layer: StatsBook.
    Provenance: StatProofBook; module P423 (wald-mome); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 26 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
Local Open Scope hierarchy_scope.

Definition wald_mean `{lem : ExcludedMiddle} `{ua : Univalence}
    (gamma alpha : R) : R := alpha / gamma.

Definition wald_var `{lem : ExcludedMiddle} `{ua : Univalence}
    (gamma alpha : R) : R := alpha / (gamma * gamma * gamma).

Example wald_mean_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
    (g a : R) : wald_mean g a = a / g := idpath.
Example wald_var_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
    (g a : R) : wald_var g a = a / (g * g * g) := idpath.

Section Wald.
  Context (gamma alpha : R) (Hg : 0 < gamma) (Ha : 0 < alpha).

  Let Hg3 `{ua : Univalence} : 0 < gamma * gamma * gamma
    := Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ Hg Hg) Hg.
  Let Hv `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < wald_var gamma alpha := Rdiv_pos _ _ Ha Hg3.

  Theorem wald_mome_gamma_sq `{lem : ExcludedMiddle} `{ua : Univalence}
    : wald_mean gamma alpha / wald_var gamma alpha = gamma * gamma.
  Proof.
    unfold wald_mean, wald_var in *. cfield_lra.
  Qed.

  Theorem wald_mome_alpha_sq `{lem : ExcludedMiddle} `{ua : Univalence}
    : wald_mean gamma alpha * wald_mean gamma alpha * wald_mean gamma alpha /
      wald_var gamma alpha = alpha * alpha.
  Proof.
    unfold wald_mean, wald_var in *. cfield_lra.
  Qed.
End Wald.
