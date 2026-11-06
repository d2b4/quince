(** The second-order remainder of a power: [C_pow_rem w h n] is
    [(w + h)ⁿ⁺¹ - wⁿ⁺¹ - (n + 1) h wⁿ]. It vanishes at [n = 0], satisfies a
    one-step recursion in [n], and is at most [(n + 1)² |h|² ρⁿ] at index
    [n + 1] when [w] and [w + h] lie within [ρ]. CPowerDerivative sums this
    bound against a power series.

    Original, as the bound on the difference quotient of a power in the
    proof that a power series is differentiable termwise: M. Beck,
    G. Marchesi, D. Pixton and L. Sabalka, A First Course in Complex
    Analysis, edition 1.6 (August 2025), Theorem 8.1.2 (p. 121), states the
    theorem, read in the authors' PDF. The recursion and its bound are this
    file's own.

    Contents:
    1. The remainder
    2. The recursion
    3. The bound

    Layer: Complex.
    Dependencies: Complex CDerivative, CDerivativeRational; Analysis Complex,
    ComplexModulus, ComplexSeries; Reals Axioms, Ring, Order, Inequalities, Abs, Pow; Numbers
    Linarith; Algebra CRingTactic; Hierarchy Operations, Notations, Monoid,
    Ring, Power; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import CRingTactic.
From Quince.Analysis Require Import Complex ComplexModulus ComplexSeries.
From Quince.Complex Require Import CDerivative CDerivativeRational.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. The remainder *)

Definition C_pow_rem (w h : C) (n : nat) : C
  := npow (w + h) (S n) - npow w (S n) - C_of_R (INR (S n)) * h * npow w n.

Lemma C_of_R_INR_1 : C_of_R (INR 1) = 1.
Proof. apply path_C; cbn; ring_paths. Qed.

Example C_pow_rem_0 (w h : C) : C_pow_rem w h 0 = 0.
Proof. unfold C_pow_rem. rewrite C_of_R_INR_1. cbn [npow]. cring_paths. Qed.

(** * 2. The recursion *)

Lemma C_pow_rem_S (w h : C) (n : nat)
  : C_pow_rem w h (S n)
    = (w + h) * C_pow_rem w h n + C_of_R (INR (S n)) * (h * h) * npow w n.
Proof.
  unfold C_pow_rem. rewrite (C_of_R_INR_S (S n)).
  change (npow (w + h) (S (S n))) with ((w + h) * npow (w + h) (S n)).
  change (npow w (S (S n))) with (w * npow w (S n)).
  change (npow w (S n)) with (w * npow w n).
  cring_paths.
Qed.

(** * 3. The bound *)

Theorem C_pow_rem_bound (w h : C) (rho : R) (hw : Cmod w ≤ rho) (hwh : Cmod (w + h) ≤ rho)
  (n : nat)
  : Cmod (C_pow_rem w h (S n))
    ≤ INR (S n) * INR (S n) * (Cmod h * Cmod h) * pow rho n.
Proof.
  pose proof (Rle_trans _ _ _ (Cmod_nonneg w) hw) as rho0.
  assert (hh : 0 ≤ Cmod h * Cmod h) by exact (Rmult_le_pos _ _ (Cmod_nonneg h) (Cmod_nonneg h)).
  assert (pw : forall k, Cmod (npow w k) ≤ pow rho k).
  { intro k. rewrite Cmod_npow. exact (pow_incr _ _ k (Cmod_nonneg w) hw). }
  induction n as [| n IH].
  - assert (e : C_pow_rem w h 1 = h * h).
    { rewrite C_pow_rem_S, C_pow_rem_0, C_of_R_INR_1. cbn [npow]. cring_paths. }
    rewrite e, Cmod_mult. right. cbn [pow npow INR]. ring_paths.
  - rewrite (C_pow_rem_S w h (S n)).
    pose proof (Rlt_le_incl _ _ (INR_S_pos n)) as m0.
    pose proof (pow_le rho n rho0) as P0.
    assert (A : Cmod ((w + h) * C_pow_rem w h (S n))
                ≤ rho * (INR (S n) * INR (S n) * (Cmod h * Cmod h) * pow rho n)).
    { rewrite Cmod_mult.
      exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Cmod_nonneg _) hwh)
               (Rmult_le_compat_l _ _ _ rho0 IH)). }
    assert (m1 : 0 ≤ 1 + INR (S n)) by (pose proof Rlt_0_1; linarith).
    assert (B : Cmod (C_of_R (1 + INR (S n)) * (h * h) * npow w (S n))
                ≤ (1 + INR (S n)) * (Cmod h * Cmod h) * (rho * pow rho n)).
    { rewrite Cmod_mult, Cmod_mult, Cmod_mult, Cmod_C_of_R, (Rabs_pos_eq _ m1).
      exact (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ m1 hh) (pw (S n))). }
    assert (X0 : 0 ≤ INR (S n) * ((Cmod h * Cmod h) * (rho * pow rho n)))
      by exact (Rmult_le_pos _ _ m0 (Rmult_le_pos _ _ hh (Rmult_le_pos _ _ rho0 P0))).
    change (INR (S (S n))) with (1 + INR (S n)).
    refine (Rle_trans _ _ _ (Cmod_triangle _ _) _).
    assert (e : (1 + INR (S n)) * (1 + INR (S n)) * (Cmod h * Cmod h) * pow rho (S n)
                = rho * (INR (S n) * INR (S n) * (Cmod h * Cmod h) * pow rho n)
                  + (1 + INR (S n)) * (Cmod h * Cmod h) * (rho * pow rho n)
                  + INR (S n) * ((Cmod h * Cmod h) * (rho * pow rho n))).
    { rewrite pow_S. ring_paths. }
    rewrite e. linarith.
Qed.
