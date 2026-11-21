(** The value of a series. A series has at most one sum, so "the series converges" is a
    proposition, and excluded middle decides it: [series_value f] is the sum of [f] when
    it converges and [0] otherwise. A function defined by a series, such as the solution
    of the heat equation, is then total in its parameters, and its lemmas state where the
    series converges; no lemma should rest on the value [0] at a divergent series. A
    series dominated by a convergent one sums to its value, by the comparison test.

    Original.

    Contents:
    1. The value of a series

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Abs.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import AbsoluteSeries.
Local Open Scope hierarchy_scope.

(** * 1. The value of a series *)

Lemma ishprop_series_limit `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R)
  : IsHProp {l : R & infinite_sum f l}.
Proof.
  apply hprop_allpath. intros [l1 h1] [l2 h2].
  apply path_sigma_hprop. exact (infinite_sum_unique f l1 l2 h1 h2).
Qed.

(** The sum of [f] if it converges, [0] otherwise. *)
Definition series_value `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) : R
  := match LEM {l : R & infinite_sum f l} (ishprop_series_limit f) with
     | inl h => h.1
     | inr _ => 0
     end.

Lemma series_value_sum `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R)
    (h : {l : R & infinite_sum f l}) : infinite_sum f (series_value f).
Proof.
  unfold series_value. destruct (LEM _ _) as [h' | n]; [exact h'.2 | destruct (n h)].
Qed.

Lemma series_value_eq `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) (l : R)
    (h : infinite_sum f l) : series_value f = l.
Proof. exact (infinite_sum_unique f _ _ (series_value_sum f (l; h)) h). Qed.

Lemma series_value_diverge `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R)
    (h : ~ {l : R & infinite_sum f l}) : series_value f = 0.
Proof. unfold series_value. destruct (LEM _ _) as [h' | n]; [destruct (h h') | reflexivity]. Qed.

(** A series dominated termwise by a convergent one sums to its value. *)
Lemma series_value_dominated `{lem : ExcludedMiddle} `{ua : Univalence} (f M : nat -> R) (l : R)
    (hM : infinite_sum M l) (hb : forall n, Rabs (f n) ≤ M n)
  : infinite_sum f (series_value f).
Proof. exact (series_value_sum f (sum_cv_compare f M hb l hM)). Qed.

Lemma series_value_pointwise_zero `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R)
    (h : forall n, f n = 0) : series_value f = 0.
Proof. exact (series_value_eq f 0 (infinite_sum_ext _ f 0 (fun n => (h n)^) infinite_sum_zero)). Qed.

Example series_value_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  : series_value (fun _ => 0) = 0 := series_value_eq _ 0 infinite_sum_zero.
