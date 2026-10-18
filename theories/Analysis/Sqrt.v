(** The square root, defined by cases on the trichotomy of the order:
    exp (ln x / 2) on the positive reals and 0 elsewhere. It is
    non-negative, squares to its argument on the non-negative reals,
    and fixes 0 and 1; on the positive reals it halves the logarithm
    and is multiplicative.

    Original. The lemma names follow Rocq Stdlib's R_sqrt.v; the
    definition does not: Stdlib builds sqrt from a completeness
    argument, Quince from the exponential stubs.

    Layer: Analysis.
    Dependencies: Exp, Ln, Reals Axioms, Ring, Order, Inequalities,
    Hierarchy Operations and Notations, HoTT Basics, Types.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Analysis Require Import Exp Ln.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

Definition sqrt (x : R) : R :=
  match Rlt_trichotomy 0 x with
  | inl (inl _) => exp (ln x / 2)
  | _ => 0
  end.

Lemma sqrt_pos (x : R) : 0 ≤ sqrt x.
Proof.
  unfold sqrt. destruct (Rlt_trichotomy 0 x) as [[H | H] | H].
  - left. exact (exp_pos _).
  - right. reflexivity.
  - right. reflexivity.
Defined.

Lemma sqrt_lt_pos (x : R) : 0 < x -> 0 < sqrt x.
Proof.
  intro Hx. unfold sqrt. destruct (Rlt_trichotomy 0 x) as [[H | H] | H].
  - exact (exp_pos _).
  - destruct H. exact (Empty_rec (Rlt_irrefl _ Hx)).
  - exact (Empty_rec (Rlt_asym _ _ Hx H)).
Defined.

Lemma sqrt_sqrt (x : R) : 0 ≤ x -> sqrt x * sqrt x = x.
Proof.
  intro Hx. unfold sqrt. destruct (Rlt_trichotomy 0 x) as [[H | H] | H].
  - refine ((exp_plus _ _)^ @ ap exp _ @ exp_ln x H).
    pose proof Rlt_0_2. field_lra.
  - destruct H. ring_paths.
  - exact (Empty_rec (Rlt_not_le x 0 H Hx)).
Defined.

Lemma sqrt_0 : sqrt 0 = 0.
Proof.
  unfold sqrt. destruct (Rlt_trichotomy 0 0) as [[H | H] | H].
  - exact (Empty_rec (Rlt_irrefl _ H)).
  - reflexivity.
  - reflexivity.
Defined.

Lemma sqrt_1 : sqrt 1 = 1.
Proof.
  unfold sqrt. destruct (Rlt_trichotomy 0 1) as [[H | H] | H].
  - refine (ap exp _ @ exp_0). rewrite ln_1. ring_paths.
  - exact (Empty_rec (R1_neq_R0 H^)).
  - exact (Empty_rec (Rlt_asym _ _ H Rlt_0_1)).
Defined.

Lemma sqrt_exp_ln (x : R) : 0 < x -> sqrt x = exp (ln x / 2).
Proof.
  intro Hx. unfold sqrt. destruct (Rlt_trichotomy 0 x) as [[H | H] | H].
  - reflexivity.
  - destruct H. exact (Empty_rec (Rlt_irrefl _ Hx)).
  - exact (Empty_rec (Rlt_asym _ _ Hx H)).
Qed.

Lemma ln_sqrt (x : R) : 0 < x -> ln (sqrt x) = ln x / 2.
Proof. intro Hx. rewrite (sqrt_exp_ln x Hx). exact (ln_exp _). Qed.

Lemma sqrt_mult (x y : R) : 0 < x -> 0 < y -> sqrt (x * y) = sqrt x * sqrt y.
Proof.
  intros Hx Hy. rewrite (sqrt_exp_ln _ (Rmult_lt_0_compat _ _ Hx Hy)), (sqrt_exp_ln x Hx),
    (sqrt_exp_ln y Hy), <- exp_plus, (ln_mult x y Hx Hy).
  apply ap. pose proof Rlt_0_2. field_lra.
Qed.

Example sqrt_one : sqrt 1 = 1 := sqrt_1.
