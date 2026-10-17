(** The natural logarithm as an axiomatic stub: a function R -> R that
    inverts the exponential on the positive reals. That it is a left
    inverse everywhere, ln 1 = 0, the product, quotient and reciprocal
    laws, monotonicity, injectivity, ln x ≤ x - 1 and ln of a power are
    derived.

    Original. The lemma names follow Rocq Stdlib's Rpower.v where one
    exists; nothing is copied, and [ln] on the non-positive reals is
    left unspecified. Nothing computes: [ln] is an axiom, so the
    examples are instances of the laws.

    Layer: Analysis.
    Dependencies: Exp, Reals Axioms, Ring, Order, Inequalities, Pow,
    Hierarchy Operations and Notations, HoTT Basics, Types.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities Pow.
From Quince.Analysis Require Import Exp.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * The stub: two axioms *)

Axiom ln : R -> R.
Axiom exp_ln : forall x : R, 0 < x -> exp (ln x) = x.

Example exp_ln_1 : exp (ln 1) = 1 := exp_ln 1 Rlt_0_1.

(** * Inversion *)

Lemma ln_exp (x : R) : ln (exp x) = x.
Proof.
  exact (exp_inv _ _ (exp_ln (exp x) (exp_pos x))).
Defined.

Lemma ln_1 : ln 1 = 0.
Proof.
  exact (ap ln exp_0^ @ ln_exp 0).
Defined.

(** * Products, quotients, reciprocals *)

Lemma ln_mult (x y : R) : 0 < x -> 0 < y -> ln (x * y) = ln x + ln y.
Proof.
  intros Hx Hy. apply exp_inv.
  exact (exp_ln _ (Rmult_lt_0_compat x y Hx Hy)
         @ (ap011 mult (exp_ln x Hx) (exp_ln y Hy))^
         @ (exp_plus _ _)^).
Defined.

Lemma ln_Rinv (x : R) : 0 < x -> ln (/ x) = - ln x.
Proof.
  intro Hx. apply exp_inv.
  exact (exp_ln _ (Rinv_pos x Hx)
         @ ap inv (exp_ln x Hx)^
         @ (exp_Ropp (ln x))^).
Defined.

Lemma ln_div (x y : R) : 0 < x -> 0 < y -> ln (x / y) = ln x - ln y.
Proof.
  intros Hx Hy.
  exact (ln_mult x (/ y) Hx (Rinv_pos y Hy)
         @ ap (plus (ln x)) (ln_Rinv y Hy)).
Defined.

Lemma ln_pow (x : R) (n : nat) : 0 < x -> ln (pow x n) = INR n * ln x.
Proof.
  intro Hx. induction n as [| n IH].
  - refine (ln_1 @ _). cbn. ring_paths.
  - refine (ln_mult x _ Hx (pow_lt x n Hx) @ ap (plus (ln x)) IH @ _).
    cbn. ring_paths.
Defined.

(** * Monotonicity and injectivity *)

Lemma ln_increasing (x y : R) : 0 < x -> x < y -> ln x < ln y.
Proof.
  intros Hx H. apply exp_lt_inv.
  exact (Rlt_rewrite_l (exp_ln x Hx)^
           (Rlt_rewrite_r (exp_ln y (Rlt_trans 0 x y Hx H))^ H)).
Defined.

Lemma ln_le (x y : R) : 0 < x -> x ≤ y -> ln x ≤ ln y.
Proof.
  intros Hx [H | H].
  - left. exact (ln_increasing x y Hx H).
  - right. exact (ap ln H).
Defined.

Lemma ln_lt_inv (x y : R) : 0 < x -> 0 < y -> ln x < ln y -> x < y.
Proof.
  intros Hx Hy H.
  exact (Rlt_rewrite_l (exp_ln x Hx)
           (Rlt_rewrite_r (exp_ln y Hy) (exp_increasing _ _ H))).
Defined.

Lemma ln_inv (x y : R) : 0 < x -> 0 < y -> ln x = ln y -> x = y.
Proof.
  intros Hx Hy H.
  exact ((exp_ln x Hx)^ @ ap exp H @ exp_ln y Hy).
Defined.

(** * Bounds *)

Lemma ln_le_sub1 (x : R) : 0 < x -> ln x ≤ x - 1.
Proof.
  intro Hx. apply exp_le_inv.
  pose proof (exp_ineq1_le (x - 1)) as H.
  assert (p : 1 + (x - 1) = exp (ln x)).
  { refine (_ @ (exp_ln x Hx)^). ring_paths. }
  exact (transport (fun w => w ≤ exp (x - 1)) p H).
Defined.

Lemma ln_le_0 (x : R) : 0 < x -> x ≤ 1 -> ln x ≤ 0.
Proof.
  intros Hx H.
  exact (transport (fun w => ln x ≤ w) ln_1 (ln_le x 1 Hx H)).
Defined.
