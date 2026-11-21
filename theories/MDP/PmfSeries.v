(** Expectation under a finitely supported mass function commutes with
    finite sums, with pointwise limits and with series. A finite sum of
    functions, indexed by a range or a list, has as expectation the sum
    of their expectations. If [g n a] tends to [L a] for every outcome
    [a], the expectations of [g n] tend to the expectation of [L], since
    only finitely many outcomes carry weight; so a pointwise convergent
    series of functions has as sum of expectations the expectation of
    its sum. If the expectations of [|f n|] are summable, so are the
    expectations of [f n].

    Re-proved from FormalML CertRL/pmf_monad ([expt_value_sum_f_R0],
    [expt_value_sum_comm], [expt_val_bdd_aux], [expt_value_Series],
    [expt_value_ex_series]; the module names no author; IBM's FormalML
    project).
    Changes: limits as section 5's [Un_cv] and sums as [infinite_sum]
    with the value named, rather than Coquelicot's [is_lim_seq] and
    [Series]; the limit for any pointwise limit, not only zero, by
    induction on the outcome list.

    Contents:
    1. Finite sums
    2. Limits and series

    Layer: MDP.

    Provenance: FormalML-MDP; module CertRL/pmf_monad (`expt_value_sum_f_R0`,
    `expt_value_sum_comm`, `expt_val_bdd_aux`, `expt_value_Series`,
    `expt_value_ex_series`, lines 528-670 and 795-814 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 909 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations RangeSum.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Abs Sum.
From Quince.Analysis Require Import Sequences LimitAlgebra Series AbsoluteSeries.
From Quince.MDP Require Import Pmf PmfExpectation.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Finite sums *)

Section Sums.

  Context {A : Type} (p : Pmf A).

  Lemma pmf_expect_sum_range `{ua : Univalence} (f : nat -> A -> R) (k : nat)
    : pmf_expect p (fun a => sum_range (fun n => f n a) k)
      = sum_range (fun n => pmf_expect p (f n)) k.
  Proof.
    induction k as [| k IH]; [exact (pmf_expect_zero p) |].
    exact (pmf_expect_plus p _ _ @ ap (fun t => t + _) IH).
  Qed.

  Theorem pmf_expect_sum `{ua : Univalence} (f : nat -> A -> R) (N : nat)
    : pmf_expect p (fun a => sum_f_R0 (fun n => f n a) N)
      = sum_f_R0 (fun n => pmf_expect p (f n)) N.
  Proof. exact (pmf_expect_sum_range f (S N)). Qed.

  Theorem pmf_expect_list_sum `{ua : Univalence} {B : Type} (f : B -> A -> R) (l : list B)
    : pmf_expect p (fun a => list_sum (list_map (fun b => f b a) l))
      = list_sum (list_map (fun b => pmf_expect p (f b)) l).
  Proof.
    induction l as [| b l IH]; [exact (pmf_expect_zero p) |].
    exact (pmf_expect_plus p _ _ @ ap (fun t => _ + t) IH).
  Qed.

End Sums.

(** * 2. Limits and series *)

Lemma outcome_expect_limit `{lem : ExcludedMiddle} `{ua : Univalence}
    {A : Type} (g : nat -> A -> R) (L : A -> R)
  (h : forall a, Un_cv (fun n => g n a) (L a)) (l : list (R * A))
  : Un_cv (fun n => outcome_expect l (g n)) (outcome_expect l L).
Proof.
  induction l as [| y l IH]; [exact (Un_cv_const _) |].
  exact (CV_plus _ _ _ _ (CV_mult _ _ _ _ (h (snd y)) (Un_cv_const _)) IH).
Qed.

Section Limits.

  Context {A : Type} (p : Pmf A).

  Theorem pmf_expect_limit `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : nat -> A -> R) (L : A -> R)
    (h : forall a, Un_cv (fun n => g n a) (L a))
    : Un_cv (fun n => pmf_expect p (g n)) (pmf_expect p L).
  Proof. exact (outcome_expect_limit g L h _). Qed.

  Theorem pmf_expect_series `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : nat -> A -> R) (L : A -> R)
    (h : forall a, infinite_sum (fun n => f n a) (L a))
    : infinite_sum (fun n => pmf_expect p (f n)) (pmf_expect p L).
  Proof.
    refine (Un_cv_ext _ _ _ (pmf_expect_sum p f) _).
    exact (pmf_expect_limit (fun N a => sum_f_R0 (fun n => f n a) N) L h).
  Qed.

  Theorem pmf_expect_series_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : nat -> A -> R) (l : R)
    (h : infinite_sum (fun n => pmf_expect p (fun a => Rabs (f n a))) l)
    : {s : R & infinite_sum (fun n => pmf_expect p (f n)) s}.
  Proof. exact (sum_cv_compare _ _ (fun n => pmf_expect_abs p (f n)) l h). Qed.

End Limits.
