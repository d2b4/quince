(** Method of moments for Beta-distributed data.
    Inverting the mean alpha / (alpha + beta) and the variance
    alpha beta / ((alpha + beta)^2 (alpha + beta + 1)) of
    Beta(alpha, beta) recovers alpha and beta.
    StatProofBook P28 (beta-mome).

    Source: StatProofBook P28 (beta-mome), "Method of moments for beta-distributed data", Joram Soch, 2020-01-22,
    https://statproofbook.github.io/P/beta-mome.
    Layer: StatsBook.
    Provenance: StatProofBook; module P28 (beta-mome); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 59 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
Local Open Scope hierarchy_scope.

(** The population moments of Beta(alpha, beta). *)
Definition beta_mean `{lem : ExcludedMiddle} `{ua : Univalence}
    (alpha beta : R) : R := alpha / (alpha + beta).

Definition beta_var `{lem : ExcludedMiddle} `{ua : Univalence} (alpha beta : R) : R :=
  (alpha * beta) / ((alpha + beta) * (alpha + beta) * (alpha + beta + 1)).

(** The method-of-moments estimators from the sample mean and variance. *)
Definition alpha_mom `{lem : ExcludedMiddle} `{ua : Univalence} (y_bar v_bar : R) : R :=
  y_bar * ((y_bar * (1 - y_bar)) / v_bar - 1).

Definition beta_mom `{lem : ExcludedMiddle} `{ua : Univalence} (y_bar v_bar : R) : R :=
  (1 - y_bar) * ((y_bar * (1 - y_bar)) / v_bar - 1).

Example beta_mean_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : R) : beta_mean a b = a / (a + b) := idpath.
Example alpha_mom_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (y v : R)
  : alpha_mom y v = y * ((y * (1 - y)) / v - 1) := idpath.

Section Beta.
  Context (alpha beta : R) (Ha : 0 < alpha) (Hb : 0 < beta).

  Let Hs `{ua : Univalence} : 0 < alpha + beta := Rplus_lt_0_compat _ _ Ha Hb.
  Let Hs1 `{ua : Univalence} : 0 < alpha + beta + 1 := Rplus_lt_0_compat _ _ Hs Rlt_0_1.
  Let Hab `{ua : Univalence} : 0 < alpha * beta := Rmult_lt_0_compat _ _ Ha Hb.
  Let Hden `{ua : Univalence} : 0 < (alpha + beta) * (alpha + beta) * (alpha + beta + 1)
    := Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ Hs Hs) Hs1.
  Let Hv `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < beta_var alpha beta := Rdiv_pos _ _ Hab Hden.

  (** The estimators recover the parameters when the sample moments
      equal the population moments. *)
  Theorem beta_mome_alpha `{lem : ExcludedMiddle} `{ua : Univalence}
      : alpha_mom (beta_mean alpha beta) (beta_var alpha beta) = alpha.
  Proof.
    pose proof Hs. pose proof Hs1.
    unfold alpha_mom, beta_mean, beta_var in *. cfield_lra.
  Qed.

  Theorem beta_mome_beta `{lem : ExcludedMiddle} `{ua : Univalence}
      : beta_mom (beta_mean alpha beta) (beta_var alpha beta) = beta.
  Proof.
    pose proof Hs. pose proof Hs1.
    unfold beta_mom, beta_mean, beta_var in *. cfield_lra.
  Qed.
End Beta.
