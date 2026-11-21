(** The probability of a positive observation in logistic regression.
    A logistic regression model with [n] observations, [k] predictors
    and base [b] ([b > 0], [b ≠ 1]) assumes that the log-odds in base
    [b] that [y_i = 1] are the linear predictor plus noise,
    [l_i = x_i β + ε_i], where [x_i β] is the [i]-th row of the design
    matrix [X] times the weights [β] ([lin_pred]), and
    [l_i = log_b (Pr(y_i = 1) / Pr(y_i = 0))] ([log_odds_base]), with
    [Pr(y_i = 0) = 1 - Pr(y_i = 1)]. Then
    [Pr(y_i = 1) = 1 / (1 + b^(-(x_i β + ε_i)))] for each [i < n]
    ([logreg_prob]). The model is unbundled: [p i] stands for
    [Pr(y_i = 1)], taken strictly between [0] and [1] so that its
    log-odds are defined, and [b^s] is Analysis/Rpower's [Rpower b s].

    Source: StatProofBook P72 (logreg-lonp), "Log-odds and probability
    in logistic regression", Joram Soch, 2020-03-03,
    https://statproofbook.github.io/P/logreg-lonp, the theorem and its
    proof, with the model of D/logreg, "Logistic regression", read at
    commit c93146bf. The proof divides by [ln b] where the page takes
    [b] to the power of both sides; StatsBook/LogregLonp proves the
    proof's step [p = b^l / (1 + b^l)] at base [e] for one number.

    Contents:
    1. Log-odds in base [b] and the linear predictor
    2. The theorem

    Layer: StatsBook.

    Provenance: StatProofBook; module P72 (logreg-lonp), the theorem; commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 25 upstream lines; reproved.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations RangeSum CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Exp Ln Rpower.
Local Open Scope hierarchy_scope.

(** * 1. Log-odds in base [b] and the linear predictor *)

(** The log-odds of a probability [p] in base [b]: [log_b (p / (1 - p))]. *)
Definition log_odds_base `{lem : ExcludedMiddle} `{ua : Univalence}
  (b p : R) : R := ln (p / (1 - p)) / ln b.

Example log_odds_base_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (b p : R)
  : log_odds_base b p = ln (p / (1 - p)) / ln b := idpath.

(** The [i]-th row of the design matrix [X], with [k] columns, times
    the weights [β]. *)
Definition lin_pred (X : nat -> nat -> R) (beta : nat -> R) (k i : nat) : R
  := sum_range (fun j => X i j * beta j) k.

Example lin_pred_zero (X : nat -> nat -> R) (beta : nat -> R) (i : nat)
  : lin_pred X beta 0 i = 0 := idpath.

(** * 2. The theorem *)

(** The logarithm of a positive base other than [1] is not [0]. *)
Lemma ln_base_neq `{lem : ExcludedMiddle} `{ua : Univalence}
  (b : R) (hb : 0 < b) (hb1 : b <> 1) : ln b <> 0.
Proof.
  intro h. apply hb1. rewrite <- (exp_ln b hb), h. exact exp_0.
Qed.

(** StatProofBook P72: in a logistic regression model, the probability
    that [y_i = 1] is [1 / (1 + b^(-(x_i β + ε_i)))]. *)
Theorem logreg_prob `{lem : ExcludedMiddle} `{ua : Univalence} (b : R) (hb : 0 < b) (hb1 : b <> 1)
  (X : nat -> nat -> R) (beta eps p : nat -> R) (n k : nat)
  (hp : forall i, (i < n)%nat -> (0 < p i) * (p i < 1))
  (model : forall i, (i < n)%nat -> log_odds_base b (p i) = lin_pred X beta k i + eps i)
  (i : nat) (hi : (i < n)%nat)
  : p i = 1 / (1 + Rpower b (- (lin_pred X beta k i + eps i))).
Proof.
  destruct (hp i hi) as [h0 h1].
  rewrite <- (model i hi). clear model hp.
  set (q := p i / (1 - p i)).
  assert (h1p : 0 < 1 - p i) by exact (Rlt_minus_pos _ _ h1).
  assert (hq : 0 < q) by exact (Rdiv_pos _ _ h0 h1p).
  pose proof (ln_base_neq b hb hb1) as hl.
  (* [b] to the log-odds in base [b] is the odds. *)
  assert (e : Rpower b (log_odds_base b (p i)) = q).
  { rewrite Rpower_unfold. unfold log_odds_base. fold q.
    assert (e2 : ln q / ln b * ln b = ln q) by (cfield_paths; exact hl).
    rewrite e2. exact (exp_ln q hq). }
  rewrite Rpower_neg, e. unfold q.
  assert (e3 : 1 + / (p i / (1 - p i)) = 1 / p i) by cfield_lra.
  rewrite e3. cfield_lra.
Qed.
