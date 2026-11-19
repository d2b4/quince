(** The argument principle on a circle, for a function given as a product of
    linear factors and a holomorphic function with no zero
    ([argument_principle_circle]); the number of factors is therefore determined by
    the function ([argument_count_unique]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Theorem 9.3.2 (p. 148), read in
    the authors' PDF on the rendered page. Beck takes a meromorphic function and a
    path homotopic to [0], and writes [f'/f] as a sum over its zeros and poles and
    [g'/g]. Here the path is a circle and there are no poles, the zeros are listed
    with repetition, and the factorization is a hypothesis.

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Field DecField CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Pi Complex ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CDerivativeRational CIntegral CPathIntegral
  CCircle CWinding CCoefficient CAnalyticDeriv CPrincipalPart CResidue.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** The monic polynomial with the listed zeros, and its derivative. *)
Definition zero_poly_fun (zs : list C) (z : C) : C := fold_right (fun a s => (z - a) * s) 1 zs.

Fixpoint zero_poly_deriv (zs : list C) (z : C) : C
  := match zs with
     | nil => 0
     | a :: l => zero_poly_fun l z + (z - a) * zero_poly_deriv l z
     end.

Example zero_poly_fun_nil (z : C) : zero_poly_fun nil z = 1 := idpath.

Example zero_poly_fun_one (a z : C) : zero_poly_fun (a :: nil) z = (z - a) * 1 := idpath.

Example zero_poly_deriv_one (a z : C) : zero_poly_deriv (a :: nil) z = 1 + (z - a) * 0
  := idpath.

Lemma zero_poly_derivable `{lem : ExcludedMiddle} `{ua : Univalence} (zs : list C) (z : C)
  : C_derivable_pt_lim (zero_poly_fun zs) z (zero_poly_deriv zs z).
Proof.
  induction zs as [|a l IH].
  - exact (C_derivable_pt_lim_const 1 z).
  - refine (C_limit_value _ _ _ _ _
              (C_derivable_pt_lim_mult (fun w => w - a) (zero_poly_fun l) z _ _
                 (C_derivable_pt_lim_minus _ _ z _ _ (C_derivable_pt_lim_id z)
                    (C_derivable_pt_lim_const a z)) IH)).
    cbn. cring_paths.
Qed.

Lemma zero_poly_neq `{lem : ExcludedMiddle} `{ua : Univalence}
  (zs : list C) (z : C) (hz : forall a, InList a zs -> z <> a)
  : zero_poly_fun zs z <> 0.
Proof.
  induction zs as [|a l IH].
  - exact (fun e => R1_neq_R0 (ap Re e)).
  - exact (decfield_mult_nonzero _ _ (C_sub_neq _ _ (hz a (inl idpath)))
             (IH (fun b hb => hz b (inr hb)))).
Qed.

(** The logarithmic derivative of a product. *)
Lemma log_deriv_mult `{lem : ExcludedMiddle} `{ua : Univalence}
  (u v du dv : C) (nu : u <> 0) (nv : v <> 0)
  : (du * v + u * dv) / (u * v) = du / u + dv / v.
Proof.
  rewrite (decfield_inv_mult u v nu nv).
  transitivity (du * / u * (v * / v) + dv * / v * (u * / u)); [cring_paths |].
  rewrite (decfield_mult_inv v nv), (decfield_mult_inv u nu). cring_paths.
Qed.

(** [2πi n] determines the natural number [n]. *)
Lemma winding_count_inj `{lem : ExcludedMiddle} `{ua : Univalence} (n m : nat)
  (e : C_of_R (2 * pi) * Ci * C_of_R (INR n) = C_of_R (2 * pi) * Ci * C_of_R (INR m))
  : n = m.
Proof.
  apply INR_inj.
  pose proof two_pi_i_neq_0 as n2pi.
  assert (e1 : C_of_R (INR n) = C_of_R (INR m)).
  { transitivity (/ (C_of_R (2 * pi) * Ci) * (C_of_R (2 * pi) * Ci) * C_of_R (INR n)).
    - rewrite (decfield_inv_l _ n2pi). cring_paths.
    - transitivity (/ (C_of_R (2 * pi) * Ci) * (C_of_R (2 * pi) * Ci) * C_of_R (INR m)).
      + refine (_ @ ap (fun x => / (C_of_R (2 * pi) * Ci) * x) e @ _); cring_paths.
      + rewrite (decfield_inv_l _ n2pi). cring_paths. }
  exact (ap Re e1).
Qed.

Section Argument.

  (** Two maps equal on the circle have the same integral around it. *)
  Lemma Ccircle_integral_ext `{lem : ExcludedMiddle} `{ua : Univalence}
    (f k : C -> C) (c : C) (r : R) (I : C)
    (e : forall t, k (Ccircle c r t) = f (Ccircle c r t))
    (hk : has_path_integral k (Ccircle c r) (Ccircle' r) 0 (2 * pi) I)
    : has_path_integral f (Ccircle c r) (Ccircle' r) 0 (2 * pi) I.
  Proof.
    refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) hk).
    rewrite (e t). reflexivity.
  Qed.

  (** Each linear factor winds once. *)
  Lemma zero_poly_log `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : C) (r : R) (hr : 0 < r) (zs : list C)
    (hzs : forall a, InList a zs -> Cmod (a - c) < r)
    : has_path_integral (fun z => zero_poly_deriv zs z / zero_poly_fun zs z)
        (Ccircle c r) (Ccircle' r) 0 (2 * pi)
        (C_of_R (2 * pi) * Ci * C_of_R (INR (length zs))).
  Proof.
    induction zs as [|a l IH].
    - pose proof (Ccircle_integral_zero c r) as K.
      assert (e : C_of_R (2 * pi) * Ci * C_of_R (INR (length (@nil C))) = (0 : C)).
      { change (C_of_R (INR (length (@nil C)))) with (0 : C). cring_paths. }
      rewrite e.
      refine (Ccircle_integral_ext _ _ c r 0 (fun t => _) K).
      cbn. cring_paths.
    - pose proof (fun b hb => hzs b (inr hb)) as hl.
      pose proof (path_integral_linear _ _ 1 _ _ _ _ _ _
                    (winding_circle c a r (hzs a (inl idpath))) (IH hl)) as L.
      assert (e : C_of_R (2 * pi) * Ci * C_of_R (INR (length (a :: l)))
                  = C_of_R (2 * pi) * Ci + 1 * (C_of_R (2 * pi) * Ci * C_of_R (INR (length l)))).
      { change (length (a :: l)) with (S (length l)).
        rewrite C_of_R_INR_S. cring_paths. }
      rewrite e.
      refine (Ccircle_integral_ext _ _ c r _ (fun t => _) L).
      pose proof (Rlt_le_incl _ _ hr) as hr0.
      set (z := Ccircle c r t).
      assert (nz : forall b, InList b (a :: l) -> z <> b).
      { intros b hb. refine (Ccircle_misses c b r t hr0 _).
        intro q. pose proof (hzs b hb) as p. rewrite q in p. exact (Rlt_irrefl _ p). }
      pose proof (C_sub_neq _ _ (nz a (inl idpath))) as na.
      pose proof (zero_poly_neq l z (fun b hb => nz b (inr hb))) as nl.
      change (zero_poly_deriv (a :: l) z) with (zero_poly_fun l z + (z - a) * zero_poly_deriv l z).
      change (zero_poly_fun (a :: l) z) with ((z - a) * zero_poly_fun l z).
      pose proof (log_deriv_mult (z - a) (zero_poly_fun l z) 1 (zero_poly_deriv l z) na nl) as Lg.
      assert (e1 : zero_poly_fun l z + (z - a) * zero_poly_deriv l z
                   = 1 * zero_poly_fun l z + (z - a) * zero_poly_deriv l z) by cring_paths.
      rewrite e1, Lg. cring_paths.
  Qed.

  (** Beck, Theorem 9.3.2, on a circle, for a function with no poles. *)
  Theorem argument_principle_circle `{lem : ExcludedMiddle} `{ua : Univalence}
    (g g' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
    (hg : holomorphic_on (Cdisc c R0) g g') (hg0 : forall z, Cdisc c R0 z -> g z <> 0)
    (zs : list C) (hzs : forall a, InList a zs -> Cmod (a - c) < r) (f f' : C -> C)
    (hf : forall z, Cdisc c R0 z -> f z = zero_poly_fun zs z * g z)
    (hf' : holomorphic_on (Cdisc c R0) f f')
    : has_path_integral (fun z => f' z / f z) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
        (C_of_R (2 * pi) * Ci * C_of_R (INR (length zs))).
  Proof.
    pose proof (Rlt_le_incl _ _ hr) as hr0.
    pose proof (zero_poly_log c r hr zs hzs) as H1.
    assert (dg : forall z, Cdisc c R0 z -> {l : C & C_derivable_pt_lim (fun w => g' w / g w) z l}).
    { intros z dz. destruct (holomorphic_deriv_at g g' c R0 hg z dz) as [l hl].
      exact (_; C_derivable_pt_lim_div g' g z l (g' z) (hg0 z dz) hl (hg z dz)). }
    pose proof (Ccircle_integral_disc _ c R0 r hr0 hrR dg) as H2.
    pose proof (path_integral_linear _ _ 1 _ _ _ _ _ _ H1 H2) as L.
    assert (e : C_of_R (2 * pi) * Ci * C_of_R (INR (length zs))
                = C_of_R (2 * pi) * Ci * C_of_R (INR (length zs)) + 1 * 0) by cring_paths.
    rewrite e.
    refine (Ccircle_integral_ext _ _ c r _ (fun t => _) L).
    pose proof (Cdisc_circle c R0 r t hr0 hrR) as dz.
    set (z := Ccircle c r t) in *.
    assert (nz : forall b, InList b zs -> z <> b).
    { intros b hb. refine (Ccircle_misses c b r t hr0 _).
      intro q. pose proof (hzs b hb) as p. rewrite q in p. exact (Rlt_irrefl _ p). }
    pose proof (zero_poly_neq zs z nz) as nP.
    pose proof (hg0 z dz) as ng.
    assert (pd : 0 < R0 - Cmod (z - c)) by (unfold Cdisc in dz; linarith).
    assert (hu : forall u, Cmod (u - z) < R0 - Cmod (z - c) -> zero_poly_fun zs u * g u = f u).
    { intros u hu. refine (hf u _)^. unfold Cdisc.
      assert (eu : u - c = (u - z) + (z - c)) by cring_paths.
      rewrite eu. pose proof (Cmod_triangle (u - z) (z - c)) as T. linarith. }
    pose proof (C_derivable_pt_lim_ball _ f z _ _ pd hu
                  (C_derivable_pt_lim_mult _ _ z _ _ (zero_poly_derivable zs z) (hg z dz))) as D.
    rewrite (C_derivable_pt_lim_unique _ _ _ _ (hf' z dz) D), (hf z dz),
      (log_deriv_mult _ _ _ _ nP ng).
    cring_paths.
  Qed.

  (** The number of factors does not depend on the factorization. *)
  Theorem argument_count_unique `{lem : ExcludedMiddle} `{ua : Univalence}
    (g1 g1' g2 g2' : C -> C) (c : C) (R0 r : R) (hr : 0 < r)
    (hrR : r < R0)
    (hg1 : holomorphic_on (Cdisc c R0) g1 g1') (hg10 : forall z, Cdisc c R0 z -> g1 z <> 0)
    (hg2 : holomorphic_on (Cdisc c R0) g2 g2') (hg20 : forall z, Cdisc c R0 z -> g2 z <> 0)
    (zs1 zs2 : list C) (hzs1 : forall a, InList a zs1 -> Cmod (a - c) < r)
    (hzs2 : forall a, InList a zs2 -> Cmod (a - c) < r) (f f' : C -> C)
    (hf1 : forall z, Cdisc c R0 z -> f z = zero_poly_fun zs1 z * g1 z)
    (hf2 : forall z, Cdisc c R0 z -> f z = zero_poly_fun zs2 z * g2 z)
    (hf' : holomorphic_on (Cdisc c R0) f f')
    : length zs1 = length zs2.
  Proof.
    exact (winding_count_inj _ _
             (C_has_integral_unique _ _ _ _ _
                (argument_principle_circle g1 g1' c R0 r hr hrR hg1 hg10 zs1 hzs1 f f' hf1 hf')
                (argument_principle_circle g2 g2' c R0 r hr hrR hg2 hg20 zs2 hzs2 f f' hf2 hf'))).
  Qed.

End Argument.

(** A simple zero at the centre of the unit circle, with [g] constant. *)
Example argument_principle_id `{lem : ExcludedMiddle} `{ua : Univalence} (c : C)
  : has_path_integral (fun z => 1 / (z - c)) (Ccircle c 1) (Ccircle' 1) 0 (2 * pi)
      (C_of_R (2 * pi) * Ci * C_of_R (INR (length (c :: nil)))).
Proof.
  assert (lt : (1 : R) < 1 + 1) by (pose proof Rlt_0_1; linarith).
  refine (argument_principle_circle (fun _ => 1) (fun _ => 0) c (1 + 1) 1 Rlt_0_1 lt _ _
            (c :: nil) _ (fun z => z - c) (fun _ => 1) _ _).
  - exact (fun z _ => C_derivable_pt_lim_const 1 z).
  - intros z _ e. exact (R1_neq_R0 (ap Re e)).
  - intros a [e | []]. destruct e. rewrite Cmod_sub_self. exact Rlt_0_1.
  - intros z _. cbn. cring_paths.
  - intros z _. refine (C_limit_value _ _ _ _ _ (C_derivable_pt_lim_minus _ _ z _ _
                          (C_derivable_pt_lim_id z) (C_derivable_pt_lim_const c z))).
    cring_paths.
Qed.
