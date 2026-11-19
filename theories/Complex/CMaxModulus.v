(** The mean value over a circle ([mean_value_circle]) and the maximum modulus
    principle on a disc: if [|f|] on a disc is largest at the centre, [f] is constant
    there ([max_modulus_disc]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Corollary 4.4.2 (pp. 71-72) and
    Theorem 8.2.4 (p. 127), read in the authors' PDF on the rendered pages.
    [mean_value_circle] is the first of Corollary 4.4.2's three equations, for
    [f]; the two for its real and imaginary parts are not stated. Beck's 8.2.4 is
    on a region and at any weak relative maximum; here the region is a disc and
    the maximum is at its centre, the case Beck's proof reduces to. Beck
    treats [f a = 0] apart, then divides by [f a], takes a logarithm and cites Exercise
    8.4.35. Here, with [a = f c], the continuous function [|a|² - Re (conj a · f)] is
    nonnegative on each circle and has integral zero by the mean value, so it
    vanishes, which forces [f = a] on the circle; the case [a = 0] needs no separate
    argument. No polar form is needed: points of one radius are enough for
    [identity_disc], which gives every point of the disc.

    Contents:
    1. Algebra of the modulus
    2. The mean value
    3. Constant on a circle
    4. The maximum modulus principle

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Field CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Pi Complex ComplexModulus ComplexCauchy IntegralPositive.
From Quince.Complex Require Import CLimit CLimitAlgebra CDerivative CIntegral CPath CPathIntegral
  CCircle CWinding CCoefficient CIntegralFormula CPsIdentity CIdentityDisc.
Local Open Scope hierarchy_scope.

(** * 1. Algebra of the modulus *)

Lemma max_mod_identity `{ua : Univalence} (a w : C)
  : Re (a * Cconj a + - Cconj a * w) + Re (a * Cconj a + - Cconj a * w)
    = C_norm_sq (w - a) + (C_norm_sq a - C_norm_sq w).
Proof. unfold C_norm_sq. cbn. cring_paths. Qed.

Lemma max_mod_sq `{lem : ExcludedMiddle} `{ua : Univalence}
  (a w : C) (h : Cmod w ≤ Cmod a) : C_norm_sq w ≤ C_norm_sq a.
Proof.
  rewrite <- !Cmod_sq.
  exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Cmod_nonneg w) h)
           (Rmult_le_compat_r _ _ _ (Cmod_nonneg a) h)).
Qed.

Lemma max_mod_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (a w : C) (h : Cmod w ≤ Cmod a)
  : 0 ≤ Re (a * Cconj a + - Cconj a * w).
Proof.
  pose proof (max_mod_identity a w) as E.
  pose proof (max_mod_sq a w h) as S.
  pose proof (Rmult_le_pos _ _ (Cmod_nonneg (w - a)) (Cmod_nonneg (w - a))) as N.
  rewrite Cmod_sq in N.
  linarith.
Qed.

Lemma max_mod_eq `{lem : ExcludedMiddle} `{ua : Univalence}
  (a w : C) (h : Cmod w ≤ Cmod a) (hz : Re (a * Cconj a + - Cconj a * w) = 0)
  : w = a.
Proof.
  pose proof (max_mod_identity a w) as E.
  pose proof (max_mod_sq a w h) as S.
  rewrite hz in E. rewrite <- (Cmod_sq (w - a)) in E.
  assert (Z : w - a = 0).
  { apply Cmod_zero_eq.
    destruct (Rle_lt_dec (Cmod (w - a)) 0) as [l | p].
    - exact (Rle_antisym _ _ l (Cmod_nonneg _)).
    - pose proof (Rmult_lt_0_compat _ _ p p) as Q. linarith. }
  transitivity (w - a + a); [cring_paths |]. rewrite Z. cring_paths.
Qed.

(** * 2. The mean value *)

Lemma Ccircle'_eq `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (r t : R) : Ccircle' r t = Ci * (Ccircle c r t - c).
Proof. unfold Ccircle, Ccircle'. apply path_C; cbn; cring_paths. Qed.

Section MaxModulus.

  (** Beck, Corollary 4.4.2's equation for [f], with the factor [2π] on the right;
      those for [Re f] and [Im f] are not stated. *)
  Theorem mean_value_circle `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
    (hf : holomorphic_on (Cdisc c R0) f f')
    : C_has_integral (fun t => f (Ccircle c r t)) 0 (2 * pi) (C_of_R (2 * pi) * f c).
  Proof.
    pose proof (cauchy_integral_formula_center f f' c R0 r hr hrR hf) as K.
    unfold has_path_integral in K.
    pose proof (C_has_integral_scal (- Ci) _ _ _ _ K) as S.
    assert (e : - Ci * (C_of_R (2 * pi) * Ci * f c) = C_of_R (2 * pi) * f c)
      by (apply path_C; cbn; cring_paths).
    rewrite e in S.
    refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) S).
    rewrite (Ccircle'_eq c r t).
    pose proof (C_sub_neq _ _ (Ccircle_center_neq c r t hr)) as n.
    pose proof (Cdiv_mult_cancel (f (Ccircle c r t)) _ n) as D.
    transitivity (- Ci * Ci * (f (Ccircle c r t) / (Ccircle c r t - c) * (Ccircle c r t - c)));
      [cring_paths |].
    rewrite D. apply path_C; cbn; cring_paths.
  Qed.

  (** * 3. Constant on a circle *)

  Lemma max_mod_circle `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
    (hf : holomorphic_on (Cdisc c R0) f f')
    (hmax : forall z, Cdisc c R0 z -> Cmod (f z) ≤ Cmod (f c))
    (t : R) (t1 : 0 ≤ t) (t2 : t ≤ 2 * pi)
    : f (Ccircle c r t) = f c.
  Proof.
    pose proof (Rlt_le_incl _ _ hr) as hr0.
    assert (din : forall t, Cdisc c R0 (Ccircle c r t)).
    { intro s. unfold Cdisc. rewrite (Ccircle_dist c r s hr0). exact hrR. }
    pose proof (Rmult_lt_0_compat _ _ Rlt_0_2 pi_pos) as Q.
    pose proof (C_has_integral_linear (fun _ => f c * Cconj (f c)) _ (- Cconj (f c)) 0 (2 * pi) _ _
                  (C_has_integral_const (f c * Cconj (f c)) 0 (2 * pi) (Rlt_le_incl _ _ Q))
                  (mean_value_circle f f' c R0 r hr hrR hf)) as I.
    assert (e : (f c * Cconj (f c)) * C_of_R (2 * pi - 0)
                + - Cconj (f c) * (C_of_R (2 * pi) * f c) = 0).
    { assert (e0 : (2 * pi - 0 : R) = 2 * pi) by cring_paths. rewrite e0. cring_paths. }
    rewrite e in I.
    destruct I as [pr hI].
    assert (Hc : forall s, 0 ≤ s -> s ≤ 2 * pi
                 -> C_continuous_at (fun z => f c * Cconj (f c) + - Cconj (f c) * f z)
                      (Ccircle c r s)).
    { intros s _ _.
      exact (C_limit_plus _ _ _ _ _ (C_limit_const _ _)
               (C_limit_mult _ _ _ _ _ (C_limit_const _ _)
                  (C_derivable_continuous _ _ _ (hf _ (din s))))). }
    pose proof (fst (path_comp_continuous _ _ _ 0 (2 * pi) (Ccircle_C1 c r) Hc)) as Cn.
    pose proof (RiemannInt_nonneg_zero _ 0 (2 * pi) Q Cn
                  (fun s _ _ => max_mod_nonneg _ _ (hmax _ (din s))) (fst pr)
                  (ap Re hI) t t1 t2) as Z.
    exact (max_mod_eq _ _ (hmax _ (din t)) Z).
  Qed.

  (** * 4. The maximum modulus principle *)

  (** Beck, Theorem 8.2.4, on a disc about the maximum. *)
  Theorem max_modulus_disc `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (c : C) (R0 : R) (hf : holomorphic_on (Cdisc c R0) f f')
    (hmax : forall z, Cdisc c R0 z -> Cmod (f z) ≤ Cmod (f c))
    (z : C) (hz : Cdisc c R0 z)
    : f z = f c.
  Proof.
    assert (R00 : 0 < R0).
    { pose proof (Cmod_nonneg (z - c)) as N. unfold Cdisc in hz. linarith. }
    assert (hc : Cdisc c R0 c).
    { unfold Cdisc. rewrite Cmod_sub_self. exact R00. }
    destruct (C_radial_seq c R0 R00) as [s [s0 [s1 hs]]].
    assert (hg : holomorphic_on (Cdisc c R0) (fun w => f w - f c) (fun w => f' w - 0)).
    { intros w hw.
      exact (C_derivable_pt_lim_minus _ _ _ _ _ (hf w hw) (C_derivable_pt_lim_const (f c) w)). }
    assert (hu : forall n, (fun w => f w - f c) (c + C_of_R (s n)) = 0).
    { intro n. cbn beta.
      assert (e : f (c + C_of_R (s n)) = f c).
      { rewrite <- (Ccircle_at_0 c (s n)).
        exact (max_mod_circle f f' c R0 (s n) (s0 n) (s1 n) hf hmax 0 (Rle_refl 0)
                 two_pi_nonneg). }
      rewrite e. cring_paths. }
    pose proof (identity_disc _ _ c R0 hg c hc _ hs (fun n => C_radial_neq c _ (s0 n)) hu z hz) as Z.
    cbn beta in Z. transitivity (f z - f c + f c); [cring_paths |]. rewrite Z. cring_paths.
  Qed.
End MaxModulus.

Example max_modulus_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (a c z : C) (R0 : R) (hz : Cdisc c R0 z)
  : (fun _ : C => a) z = (fun _ : C => a) c.
Proof.
  exact (max_modulus_disc _ (fun _ => 0) c R0 (fun w _ => C_derivable_pt_lim_const a w)
           (fun _ _ => Rle_refl _) z hz).
Qed.
