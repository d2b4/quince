(** Hints for [positivity] (Reals/Positivity) above the Reals layer: the
    signs of [exp], [sqrt], [Rpower], [sum_fin], [fsum] and [sum_range], and
    [linarith] as the last resort for a part the shape of the term
    does not decide, as [0 < 1 - g] from [g < 1]. Import this file,
    not Reals/Positivity, wherever [linarith] can be imported.

    [linarith] runs last on a part, once, after the context and the
    other hints have failed there (Reals/Positivity, Cost).

    Contents:
    1. The hints
    2. Examples

    Original; the tactic's credit to Mathlib is in Reals/Positivity.

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations RangeSum.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Reals Require Export Positivity.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Sqrt Rpower.
Local Open Scope hierarchy_scope.

(** * 1. The hints *)

(** As [Hint Extern], not [Hint Resolve]: on the cuts of Reals/Dedekind
    the lemmas take excluded middle and univalence, which their
    conclusions do not determine. *)
#[export] Hint Extern 1 (lt zero (exp _)) => simple apply exp_pos : positivity.
#[export] Hint Extern 1 (le zero (sqrt _)) => simple apply sqrt_pos : positivity.
#[export] Hint Extern 1 (lt zero (Rpower _ _)) => simple apply Rpower_pos : positivity.

(** [apply], not [simple apply]: the sum of a goal may reach its
    monoid by another chain of instances than the lemma's, and only
    [apply] unifies the two. *)
#[export] Hint Extern 1 (le zero (sum_fin _ _)) =>
  apply sum_fin_nonneg; intro; cbn beta; positivity : positivity.
#[export] Hint Extern 1 (le zero (fsum _)) =>
  apply fsum_nonneg; intro; cbn beta; positivity : positivity.
(** [sum_range] lives in Hierarchy, below Reals/Positivity, so its hint
    is registered here. *)
#[export] Hint Extern 1 (le zero (sum_range _ _)) =>
  apply sum_range_nonneg; intros; cbn beta; positivity : positivity.

(** The last resort. [linarith] reads the definition of every local
    variable and can run out of memory on one, so the definitions are
    cleared first; [positivity] has unfolded the variable it was asked
    about by then. *)
Ltac positivity_linarith :=
  repeat match goal with v := _ |- _ => clearbody v end; linarith.

#[export] Hint Extern 1 (lt _ _) => positivity_linarith : positivity_last.
#[export] Hint Extern 1 (le _ _) => positivity_linarith : positivity_last.

(** * 2. Examples *)

Section Examples.

  Example positivity_discount `{lem : ExcludedMiddle} `{ua : Univalence}
      (x g : R) (hx : 0 < x) (hg : g < 1) : 0 < x / (1 - g).
  Proof. positivity. Qed.

  Example positivity_exp `{lem : ExcludedMiddle} `{ua : Univalence}
      (x g : R) : 0 < exp (- x) * sqrt x + Rpower x g.
  Proof. positivity. Qed.

  Example positivity_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (f : Fin n -> R) : 0 ≤ sum_fin n (fun i => f i * f i + exp (f i)).
  Proof. positivity. Qed.

  Example positivity_sum_range `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (u : nat -> R) :
    0 ≤ sum_range (fun i => u i * u i) k.
  Proof. positivity. Qed.

  Example positivity_nonzero_discount `{lem : ExcludedMiddle} `{ua : Univalence}
      (x g : R) (hx : 0 < x) (hg : g < 1) : 1 - g <> 0.
  Proof. positivity. Qed.

  Example positivity_negative_nonzero `{lem : ExcludedMiddle} `{ua : Univalence}
      (x g : R) (hx : 0 < x) (hg : g < 1) : g - 1 <> 0.
  Proof. positivity. Qed.

  Example positivity_mixed `{lem : ExcludedMiddle} `{ua : Univalence}
      (x g : R) (hx : 0 < x) (hg : g < 1) (y : R) (hy : 0 ≤ y) : 0 < x * y + (1 - g).
  Proof. positivity. Qed.

End Examples.
