(** Rouché's theorem on a circle: [|g| < |f|] on the circle makes the integrals of
    [f'/f] and [(f + g)'/(f + g)] equal ([rouche_integral]), so that factorizations
    of [f] and of [f + g] have as many factors ([rouche_count]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Theorem 9.3.3 (p. 149), read in
    the authors' PDF on the rendered page. Beck writes [f + g] as [f (1 + g/f)] and
    integrates the derivative of [Log (1 + g/f)]. Here a primitive of [1 / w] on the
    disc of radius [1] about [1] stands for [Log], so no argument function is needed,
    and the path is a circle.

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Field DecField CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Pi Complex ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CDerivativeRational CIntegral CPathIntegral
  CPathPrimitive CCircle CDiscPrimitive CAnalyticDeriv CResidue CArgument.
Local Open Scope hierarchy_scope.

(** The derivative of [Log (1 + v / u)], with [i = / u] and [j = / (u + v)]. *)
Lemma rouche_algebra_inv `{lem : ExcludedMiddle} `{ua : Univalence}
  (u v du dv i j : C) (hi : u * i = 1) (hj : (u + v) * j = 1)
  : (dv * u - v * du) * (i * i) = (1 + v * i) * ((du + dv) * j - du * i).
Proof.
  transitivity (dv * (u * i) * i - v * du * (i * i)); [cring_paths |].
  transitivity ((u * i + v * i) * ((du + dv) * j - du * i)); [| rewrite hi; reflexivity].
  transitivity (i * (du + dv) * ((u + v) * j) - (u * i) * i * du - v * du * (i * i));
    [| cring_paths].
  rewrite hi, hj. cring_paths.
Qed.

Lemma rouche_algebra `{lem : ExcludedMiddle} `{ua : Univalence}
  (u v du dv : C) (nu : u <> 0) (nuv : u + v <> 0)
  : / (1 + v / u) * ((dv * u - v * du) / (u * u)) = (du + dv) / (u + v) - du / u.
Proof.
  pose proof (rouche_algebra_inv u v du dv (/ u) (/ (u + v)) (decfield_mult_inv u nu)
                (decfield_mult_inv (u + v) nuv)) as A.
  assert (nW : 1 + v / u <> 0).
  { intro e. apply nuv.
    transitivity ((1 + v / u) * u).
    - transitivity (u * 1 + v * (u * / u)); [| cring_paths].
      rewrite (decfield_mult_inv u nu). cring_paths.
    - rewrite e. cring_paths. }
  rewrite (decfield_inv_mult u u nu nu).
  rewrite A.
  transitivity (/ (1 + v / u) * (1 + v / u) * ((du + dv) / (u + v) - du / u)); [cring_paths |].
  rewrite (decfield_inv_l _ nW). cring_paths.
Qed.

Section Rouche.

  Lemma Cdisc_one_neq `{lem : ExcludedMiddle} `{ua : Univalence}
    (w : C) (hw : Cdisc 1 1 w) : w <> 0.
  Proof.
    intro e. rewrite e in hw. unfold Cdisc in hw.
    assert (e1 : (0 : C) - 1 = - 1) by cring_paths.
    rewrite e1, Cmod_neg, Cmod_1 in hw. exact (Rlt_irrefl _ hw).
  Qed.

  (** A primitive of [1 / w] on the disc about [1]; it stands for [Log]. *)
  Lemma log_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
    : {L : C -> C & forall w, Cdisc 1 1 w -> C_derivable_pt_lim L w (/ w)}.
  Proof.
    assert (n1 : (1 : C) <> 0) by exact (fun e => R1_neq_R0 (ap Re e)).
    exact (disc_primitive (fun w => / w) (fun w => - (/ w * / w)) 1 1 1
             (fun z dz _ => C_derivable_pt_lim_inv_id z (Cdisc_one_neq z dz))
             (C_derivable_continuous _ _ _ (C_derivable_pt_lim_inv_id 1 n1))).
  Qed.

  Lemma rouche_ratio `{lem : ExcludedMiddle} `{ua : Univalence}
    (u v : C) (hlt : Cmod v < Cmod u) (nu : u <> 0)
    : Cdisc 1 1 (1 + v / u).
  Proof.
    unfold Cdisc.
    assert (e : 1 + v / u - 1 = v * / u) by cring_paths.
    rewrite e, Cmod_mult, (Cmod_inv u nu).
    pose proof (Cmod_pos u nu) as pu.
    pose proof (Rmult_lt_compat_r _ _ _ (Rinv_pos _ pu) hlt) as Q.
    refine (Rlt_rewrite_r _ Q). cfield_lra.
  Qed.

  Lemma rouche_nonzero `{lem : ExcludedMiddle} `{ua : Univalence}
    (u v : C) (hlt : Cmod v < Cmod u) : (u <> 0) * (u + v <> 0).
  Proof.
    split.
    - intro e. pose proof (Cmod_nonneg v) as N.
      rewrite e, Cmod_0 in hlt. exact (Rlt_not_le _ _ hlt N).
    - intro e. pose proof (Cmod_triangle (u + v) (- v)) as T.
      assert (e1 : u + v + - v = u) by cring_paths.
      rewrite e1, e, Cmod_neg, Cmod_0 in T.
      assert (Q : Cmod u <= Cmod v) by linarith. exact (Rlt_not_le _ _ hlt Q).
  Qed.

  (** At a point where [|g| < |f|], the composite has the derivative wanted. *)
  Lemma rouche_point `{lem : ExcludedMiddle} `{ua : Univalence}
    (L f g : C -> C) (hL : forall w, Cdisc 1 1 w -> C_derivable_pt_lim L w (/ w))
    (z a b : C) (hf : C_derivable_pt_lim f z a) (hg : C_derivable_pt_lim g z b)
    (hlt : Cmod (g z) < Cmod (f z))
    : C_derivable_pt_lim (fun w => L (1 + g w / f w)) z ((a + b) / (f z + g z) - a / f z).
  Proof.
    destruct (rouche_nonzero _ _ hlt) as [nf nfg].
    refine (C_limit_value _ _ _ _ _
              (C_derivable_pt_lim_comp (fun w => 1 + g w / f w) L z _ _
                 (C_derivable_pt_lim_plus (fun _ => 1) (fun w => g w / f w) z _ _
                    (C_derivable_pt_lim_const 1 z) (C_derivable_pt_lim_div g f z _ _ nf hg hf))
                 (hL _ (rouche_ratio _ _ hlt nf)))).
    refine (_ @ rouche_algebra (f z) (g z) a b nf nfg). cring_paths.
  Qed.

  (** Beck, Theorem 9.3.3, as an equality of integrals. *)
  Theorem rouche_integral `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' g g' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
    (hf : holomorphic_on (Cdisc c R0) f f') (hg : holomorphic_on (Cdisc c R0) g g')
    (hlt : forall t, Cmod (g (Ccircle c r t)) < Cmod (f (Ccircle c r t))) (I : C)
    (hI : has_path_integral (fun z => f' z / f z) (Ccircle c r) (Ccircle' r) 0 (2 * pi) I)
    : has_path_integral (fun z => (f' z + g' z) / (f z + g z))
        (Ccircle c r) (Ccircle' r) 0 (2 * pi) I.
  Proof.
    pose proof (Rlt_le_incl _ _ hr) as hr0.
    destruct log_primitive as [L hL].
    set (phi := fun z => (f' z + g' z) / (f z + g z) - f' z / f z).
    assert (hF : forall t, C_derivable_pt_lim (fun w => L (1 + g w / f w)) (Ccircle c r t)
                             (phi (Ccircle c r t))).
    { intro t. pose proof (Cdisc_circle c R0 r t hr0 hrR) as D.
      exact (rouche_point L f g hL _ _ _ (hf _ D) (hg _ D) (hlt t)). }
    assert (hphi : forall t, C_continuous_at phi (Ccircle c r t)).
    { intro t. pose proof (Cdisc_circle c R0 r t hr0 hrR) as D.
      destruct (rouche_nonzero _ _ (hlt t)) as [nf nfg].
      destruct (holomorphic_deriv_at f f' c R0 hf _ D) as [a ha].
      destruct (holomorphic_deriv_at g g' c R0 hg _ D) as [b hb].
      exact (C_derivable_continuous _ _ _
               (C_derivable_pt_lim_minus _ _ _ _ _
                  (C_derivable_pt_lim_div (fun w => f' w + g' w) (fun w => f w + g w) _ _ _ nfg
                     (C_derivable_pt_lim_plus _ _ _ _ _ ha hb)
                     (C_derivable_pt_lim_plus _ _ _ _ _ (hf _ D) (hg _ D)))
                  (C_derivable_pt_lim_div f' f _ _ _ nf ha (hf _ D)))). }
    pose proof (path_integral_primitive_closed _ phi _ _ 0 (2 * pi) nil (Ccircle_piecewise c r)
                  (Ccircle_closed c r) (fun t _ _ => hF t) (fun t _ _ => hphi t)) as H0.
    pose proof (path_integral_linear _ _ 1 _ _ _ _ _ _ H0 hI) as S.
    assert (e : (0 : C) + 1 * I = I) by cring_paths.
    rewrite e in S.
    refine (Ccircle_integral_ext _ _ c r _ (fun t => _) S).
    unfold phi. cring_paths.
  Qed.

  (** Beck, Theorem 9.3.3, as an equality of counts, for given factorizations. *)
  Theorem rouche_count `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' g g' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
    (hf : holomorphic_on (Cdisc c R0) f f') (hg : holomorphic_on (Cdisc c R0) g g')
    (hlt : forall t, Cmod (g (Ccircle c r t)) < Cmod (f (Ccircle c r t)))
    (zf zh : list C) (gf gf' gh gh' : C -> C)
    (hzf : forall a, InList a zf -> Cmod (a - c) < r)
    (hzh : forall a, InList a zh -> Cmod (a - c) < r)
    (hgf : holomorphic_on (Cdisc c R0) gf gf') (hgf0 : forall z, Cdisc c R0 z -> gf z <> 0)
    (hgh : holomorphic_on (Cdisc c R0) gh gh') (hgh0 : forall z, Cdisc c R0 z -> gh z <> 0)
    (ef : forall z, Cdisc c R0 z -> f z = zero_poly_fun zf z * gf z)
    (eh : forall z, Cdisc c R0 z -> f z + g z = zero_poly_fun zh z * gh z)
    : length zh = length zf.
  Proof.
    exact (winding_count_inj _ _
             (C_has_integral_unique _ _ _ _ _
                (argument_principle_circle gh gh' c R0 r hr hrR hgh hgh0 zh hzh
                   (fun z => f z + g z) (fun z => f' z + g' z) eh
                   (fun z dz => C_derivable_pt_lim_plus _ _ _ _ _ (hf z dz) (hg z dz)))
                (rouche_integral f f' g g' c R0 r hr hrR hf hg hlt _
                   (argument_principle_circle gf gf' c R0 r hr hrR hgf hgf0 zf hzf f f' ef hf)))).
  Qed.

End Rouche.
