(** The coefficient integrals of a function on a circle: the integral of
    [f z / (z - c)ᵏ⁺¹] around the circle exists when [f] is continuous on it
    ([Ccircle_coef]), and Cauchy's estimate bounds the coefficient:
    [|a| ≤ M / rᵏ] when [|f| ≤ M] on the circle ([cauchy_estimate]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Corollary 8.1.13 (p. 124), read
    in the authors' PDF on the rendered page, states it for the derivatives, as
    [|f⁽ᵏ⁾(w)| ≤ k! M / Rᵏ], with [|f| ≤ M] on the open disc. T. Tao, Math 246A,
    Notes 3 (2016-10-02), Corollary 29, read in the page's text, asks the bound
    only on the circle, as here. The statement here is for the coefficient, the
    integral divided by [2πi], so no derivative of higher order enters.

    Contents:
    1. The integral exists
    2. Cauchy's estimate

    Layer: Complex/ (above Analysis/).
    Dependencies: Complex/CCircle, CWinding, CDerivativeRational.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Field Power.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import CRingTactic.
From Quince.Analysis Require Import Sequences Pi Complex ComplexModulus ComplexSeries.
From Quince.Complex Require Import CLimit CLimitAlgebra CDerivative CDerivativeRational CIntegral
  CPath CPathIntegral CCircle CWinding.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The integral exists *)

Lemma Cinv_npow_sub_continuous (c z0 : C) (k : nat) (n : z0 - c <> 0)
  : C_continuous_at (fun z => / npow (z - c) (S k)) z0.
Proof.
  pose proof (C_derivable_pt_lim_minus _ _ _ _ _ (C_derivable_pt_lim_id z0)
                (C_derivable_pt_lim_const c z0)) as D.
  pose proof (C_derivable_continuous _ _ _
                (C_derivable_pt_lim_comp _ _ _ _ _ D (C_derivable_pt_lim_npow k (z0 - c)))) as K.
  exact (C_limit_inv _ _ _ (Cnpow_neq_0 _ n (S k)) K).
Qed.

Section Coefficient.
  Context `{ExcludedMiddle}.

  Lemma two_pi_i_neq_0 : C_of_R (2 * pi) * Ci <> 0.
  Proof.
    intro e. pose proof (ap Im e) as K. cbn in K.
    pose proof pi_pos as Pp. pose proof Rlt_0_2 as P2.
    pose proof (Rmult_lt_0_compat _ _ P2 Pp) as Q.
    assert (k : (2 * pi : R) = 0) by (refine (_ @ K); ring_paths).
    rewrite k in Q. exact (Rlt_irrefl _ Q).
  Qed.

  Lemma Ccircle_sub_center_neq (c : C) (r t : R) (hr : 0 < r) : Ccircle c r t - c <> 0.
  Proof.
    refine (Ccircle_sub_neq c c r t _). rewrite Cmod_sub_self. exact hr.
  Qed.

  Theorem Ccircle_coef (f : C -> C) (c : C) (r : R) (hr : 0 < r)
    (hf : forall t, 0 ≤ t -> t ≤ 2 * pi -> C_continuous_at f (Ccircle c r t)) (k : nat)
    : {a : C & has_path_integral (fun z => f z / npow (z - c) (S k)) (Ccircle c r) (Ccircle' r)
                 0 (2 * pi) (C_of_R (2 * pi) * Ci * a)}.
  Proof.
    pose proof (path_integrable (fun z => f z / npow (z - c) (S k)) (Ccircle c r) (Ccircle' r)
                  nil 0 (2 * pi) (Ccircle_piecewise c r)
                  (fun t t1 t2 => C_limit_mult _ _ _ _ _ (hf t t1 t2)
                     (Cinv_npow_sub_continuous c _ k (Ccircle_sub_center_neq c r t hr)))) as pr.
    exists (C_RiemannInt _ 0 (2 * pi) pr / (C_of_R (2 * pi) * Ci)).
    exists pr.
    pose proof (Cdiv_mult_cancel (C_RiemannInt _ 0 (2 * pi) pr) _ two_pi_i_neq_0) as e.
    refine (e^ @ _). cring_paths.
  Qed.

  (** * 2. Cauchy's estimate *)

  Theorem cauchy_estimate (f : C -> C) (c : C) (r M : R) (hr : 0 < r) (k : nat) (a : C)
    (ha : has_path_integral (fun z => f z / npow (z - c) (S k)) (Ccircle c r) (Ccircle' r)
            0 (2 * pi) (C_of_R (2 * pi) * Ci * a))
    (hM : forall t, 0 ≤ t -> t ≤ 2 * pi -> Cmod (f (Ccircle c r t)) ≤ M)
    : Cmod a ≤ M / pow r k.
  Proof.
    pose proof (Rlt_le_incl _ _ hr) as hr0.
    pose proof (pow_lt _ k hr) as Pk.
    assert (PS : 0 < pow r (S k)) by exact (pow_lt _ (S k) hr).
    assert (B : forall t, 0 ≤ t -> t ≤ 2 * pi
      -> Cmod (f (Ccircle c r t) / npow (Ccircle c r t - c) (S k)) ≤ M * / pow r (S k)).
    { intros t t1 t2.
      rewrite Cmod_mult, (Cmod_inv _ (Cnpow_neq_0 _ (Ccircle_sub_center_neq c r t hr) (S k))),
        Cmod_npow, (Ccircle_dist c r t hr0).
      exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ PS)) (hM t t1 t2)). }
    pose proof (Ccircle_integral_bound _ c r _ hr0 _ ha B) as K.
    pose proof pi_pos as Pp. pose proof Rlt_0_2 as P2.
    pose proof (Rmult_lt_0_compat _ _ P2 Pp) as Q.
    rewrite !Cmod_mult, Cmod_C_of_R, (Rabs_right _ (Rlt_le_incl _ _ Q)), Cmod_Ci in K.
    refine (Rmult_le_reg_l _ _ _ Q _).
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ K)).
    - ring_paths.
    - change (pow r (S k)) with (r * pow r k). field_lra.
  Qed.
End Coefficient.

Example cauchy_estimate_zero `{ExcludedMiddle} (c : C) (r : R) (hr : 0 < r) (k : nat)
  (ha : has_path_integral (fun z => (fun _ => 0) z / npow (z - c) (S k)) (Ccircle c r) (Ccircle' r)
          0 (2 * pi) (C_of_R (2 * pi) * Ci * 0))
  : Cmod (0 : C) ≤ 0 / pow r k.
Proof.
  refine (cauchy_estimate (fun _ => 0) c r 0 hr k 0 ha (fun _ _ _ => _)).
  rewrite Cmod_0. exact (Rle_refl 0).
Qed.
