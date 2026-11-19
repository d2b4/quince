(** The functional equation of the complex Gamma function: under
    [ExcludedMiddle], [Γ (s + 1) = s Γ s] for [Re s > 0]
    ([gamma_C_succ]). For [s = a + i b] and [t > 0], the parts of
    [tˢ e⁻ᵗ], [U t = tᵃ cos (b ln t) e⁻ᵗ] and [V t = tᵃ sin (b ln t) e⁻ᵗ],
    are those of the integrand of [Γ (s + 1)], and their derivatives
    are [U' = a u - b v - U] and [V' = a v + b u - V], where [u] and [v]
    are the parts of the integrand of [Γ s] ([euler_re_succ_deriv],
    [euler_im_succ_deriv]): the derivative of [tˢ e⁻ᵗ] is
    [s tˢ⁻¹ e⁻ᵗ - tˢ e⁻ᵗ]. [U] and [V] are at most [tᵃ e⁻ᵗ] in modulus,
    which vanishes at [0] and at infinity, so ImproperPower's
    [improper_left_primitive] and ImproperPiecewise's
    [improper_from_primitive] give the improper integrals of [U'] and
    [V'] over [(0, 1]] and [[1, ∞)], and the halves of [Γ (s + 1)]
    follow by linearity.

    Original; the statement is Flajolet and Sedgewick, Analytic
    Combinatorics (Cambridge, 2009; the book site's PDF dated
    2008/10/3), appendix B.3, p. 744, equation (11), proved there
    "through integration by parts", read on the rendered page. Here the
    integration by parts is the fundamental theorem applied to
    [(tˢ e⁻ᵗ)' = s tˢ⁻¹ e⁻ᵗ - tˢ e⁻ᵗ], part by part; GammaRecurrence
    proves the case of real [s > 0].

    Contents:
    1. The derivatives of the parts
    2. The parts vanish at both ends
    3. The halves of [Γ (s + 1)]
    4. The functional equation

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist MinMax Pow.
From Quince.Analysis Require Import Exp Ln LnDerivative Rpower Derivatives ChainRule
  TrigSeries TrigDerivative Integral IntegralLinear Improper ImproperLeft ImproperShift
  ImproperExp ImproperPower ImproperPiecewise ExpPolyDecay GammaReal GammaComplex Complex.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

Section Recurrence.

  (** * 1. The derivatives of the parts *)

  Lemma Rpower_pred_mult `{lem : ExcludedMiddle} `{ua : Univalence}
    (x a : R) (hx : 0 < x) : Rpower x a = Rpower x (a - 1) * x.
  Proof.
    refine (concat _ (ap (fun y => Rpower x (a - 1) * y) (Rpower_1 x hx))).
    refine (concat _ (Rpower_plus _ _ x)). apply (ap (Rpower x)). cring_paths.
  Qed.

  Lemma euler_re_succ_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (x : R) (hx : 0 < x)
    : derivable_pt_lim (euler_re (s + 1)) x
        (Re s * euler_re s x + -1 * Im s * euler_im s x + -1 * euler_re (s + 1) x).
  Proof.
    assert (e1 : Re (s + 1) - 1 = Re s) by (cbn; cring_paths).
    assert (e2 : Im (s + 1) = Im s) by (cbn; cring_paths).
    unfold euler_re, euler_im. rewrite e1, e2.
    pose proof (derivable_pt_lim_Rpower (Re s) x hx) as d1.
    pose proof (derivable_pt_lim_comp (fun t => Im s * ln t) cos x _ _
                  (derivable_pt_lim_scal (Im s) ln x _ (derivable_pt_lim_ln x hx))
                  (derivable_pt_lim_cos (Im s * ln x))) as d2.
    pose proof (derivable_pt_lim_mult _ _ x _ _ (derivable_pt_lim_mult _ _ x _ _ d1 d2)
                  (derivable_pt_lim_exp_decay 1 x)) as d.
    cbn beta in d. refine (transport (derivable_pt_lim _ x) _ d).
    rewrite (Rpower_pred_mult x (Re s) hx). cfield_paths. exact (Rlt_neq _ hx).
  Qed.

  Lemma euler_im_succ_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (x : R) (hx : 0 < x)
    : derivable_pt_lim (euler_im (s + 1)) x
        (Re s * euler_im s x + Im s * euler_re s x + -1 * euler_im (s + 1) x).
  Proof.
    assert (e1 : Re (s + 1) - 1 = Re s) by (cbn; cring_paths).
    assert (e2 : Im (s + 1) = Im s) by (cbn; cring_paths).
    unfold euler_re, euler_im. rewrite e1, e2.
    pose proof (derivable_pt_lim_Rpower (Re s) x hx) as d1.
    pose proof (derivable_pt_lim_comp (fun t => Im s * ln t) sin x _ _
                  (derivable_pt_lim_scal (Im s) ln x _ (derivable_pt_lim_ln x hx))
                  (derivable_pt_lim_sin (Im s * ln x))) as d2.
    pose proof (derivable_pt_lim_mult _ _ x _ _ (derivable_pt_lim_mult _ _ x _ _ d1 d2)
                  (derivable_pt_lim_exp_decay 1 x)) as d.
    cbn beta in d. refine (transport (derivable_pt_lim _ x) _ d).
    rewrite (Rpower_pred_mult x (Re s) hx). cfield_paths. exact (Rlt_neq _ hx).
  Qed.

  (** * 2. The parts vanish at both ends *)

  Lemma euler_re_succ_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) (t : R) : Rabs (euler_re (s + 1) t) ≤ Rpower t (Re s) * exp_decay 1 t.
  Proof.
    assert (e1 : Re (s + 1) - 1 = Re s) by (cbn; cring_paths).
    pose proof (euler_re_abs_le (s + 1) t) as h. unfold euler_integrand in h.
    rewrite e1 in h. exact h.
  Qed.

  Lemma euler_im_succ_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) (t : R) : Rabs (euler_im (s + 1) t) ≤ Rpower t (Re s) * exp_decay 1 t.
  Proof.
    assert (e1 : Re (s + 1) - 1 = Re s) by (cbn; cring_paths).
    pose proof (euler_im_abs_le (s + 1) t) as h. unfold euler_integrand in h.
    rewrite e1 in h. exact h.
  Qed.

  (** A function at most [tᵃ e⁻ᵗ] in modulus, [a > 0], vanishes at [0]. *)
  Lemma power_decay_vanishes_right `{lem : ExcludedMiddle} `{ua : Univalence}
    (F : R -> R) (a : R) (ha : 0 < a)
    (hF : forall t, Rabs (F t) ≤ Rpower t a * exp_decay 1 t) (eps : R) (he : 0 < eps)
    : merely {d : R & prod (0 < d) (forall c, 0 < c -> c < 0 + d -> Rdist (F c) 0 < eps)}.
  Proof.
    refine (Trunc_functor (-1) _ (Rpower_small a ha eps he)).
    intros [d [hd t2]]. refine (d; (hd, fun c h1 h2 => _)).
    assert (cd : c < d) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rpower_pos c a))
                  (exp_decay_le_1 c (Rlt_le_incl _ _ h1))).
    pose proof (t2 c h1 cd). pose proof (hF c). rewrite Rdist_0_r. rewrite Rmult_1_r in *.
    linarith.
  Qed.

  (** And at infinity. *)
  Lemma power_decay_vanishes_infinity `{lem : ExcludedMiddle} `{ua : Univalence}
    (F : R -> R) (a : R)
    (hF : forall t, Rabs (F t) ≤ Rpower t a * exp_decay 1 t) (eps : R) (he : 0 < eps)
    : merely {B : R & forall b, B ≤ b -> Rdist (F b) 0 < eps}.
  Proof.
    refine (Trunc_functor (-1) _ (archimedes a)). intros [n hn].
    destruct (poly_exp_decay 1 Rlt_0_1 n eps he) as [B [_ t2]].
    refine (Rmax 1 B; fun b hb => _).
    pose proof (Rle_trans _ _ _ (Rmax_l 1 B) hb) as b1.
    assert (g1 : Rpower b a * exp_decay 1 b ≤ pow b n * exp_decay 1 b).
    { rewrite <- (Rpower_pow n b ltac:(linarith)).
      exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (exp_pos _))
               (Rpower_le_exponent b _ _ b1 (Rlt_le_incl _ _ hn))). }
    pose proof (t2 b (Rle_trans _ _ _ (Rmax_r 1 B) hb)) as g2.
    change (pow b n * exp_decay 1 b < eps) in g2.
    pose proof (hF b). rewrite Rdist_0_r. linarith.
  Qed.

  (** * 3. The halves of [Γ (s + 1)] *)

  (** When [F' = p f + q g - F] on [t > 0] and [|F t| ≤ tᵃ e⁻ᵗ], the
      improper integrals of [F] over [(0, 1]] and [[1, ∞)] are [p] and
      [q] times those of [f] and [g], less [F 1] and plus [F 1]. *)
  Lemma primitive_head `{lem : ExcludedMiddle} `{ua : Univalence}
    (F f g : R -> R) (p q a lf lg : R) (ha : 0 < a)
    (pF : forall c b, 0 < c -> c ≤ b -> Riemann_integrable F c b)
    (hd : forall x, 0 < x -> derivable_pt_lim F x (p * f x + q * g x + -1 * F x))
    (hb : forall t, Rabs (F t) ≤ Rpower t a * exp_decay 1 t)
    (hf : is_improper_left f 0 1 lf) (hg : is_improper_left g 0 1 lg)
    : is_improper_left F 0 1 (p * lf + (q * lg + -1 * (F 1 - 0))).
  Proof.
    pose proof (improper_left_primitive (fun x => p * f x + q * g x + -1 * F x) F 0 1 0
                  (fun c h1 h2 => Riemann_integrable_plus _ _ c 1
                                    (Riemann_integrable_plus _ _ c 1
                                       (Riemann_integrable_scal p f c 1 (fst hf c h1 h2))
                                       (Riemann_integrable_scal q g c 1 (fst hg c h1 h2)))
                                    (Riemann_integrable_scal (-1) F c 1 (pF c 1 h1 h2)))
                  (fun x h _ => hd x h) (power_decay_vanishes_right F a ha hb)) as hw.
    refine (improper_left_ext_on _ F 0 1 _ (fun c h1 h2 => pF c 1 h1 h2) (fun y _ _ => _)
              (improper_left_plus _ _ 0 1 _ _ (improper_left_scal p f 0 1 _ hf)
                 (improper_left_plus _ _ 0 1 _ _ (improper_left_scal q g 0 1 _ hg)
                    (improper_left_scal (-1) _ 0 1 _ hw)))).
    cbn beta. cring_paths.
  Qed.

  Lemma primitive_tail `{lem : ExcludedMiddle} `{ua : Univalence} (F f g : R -> R) (p q a mf mg : R)
    (pF : forall c b, 0 < c -> c ≤ b -> Riemann_integrable F c b)
    (hd : forall x, 0 < x -> derivable_pt_lim F x (p * f x + q * g x + -1 * F x))
    (hb : forall t, Rabs (F t) ≤ Rpower t a * exp_decay 1 t)
    (hf : is_improper_from f 1 mf) (hg : is_improper_from g 1 mg)
    : is_improper_from F 1 (p * mf + (q * mg + -1 * (0 - F 1))).
  Proof.
    pose proof (improper_from_primitive (fun x => p * f x + q * g x + -1 * F x) F 1 0
                  (fun b h => Riemann_integrable_plus _ _ 1 b
                                (Riemann_integrable_plus _ _ 1 b
                                   (Riemann_integrable_scal p f 1 b (fst hf b h))
                                   (Riemann_integrable_scal q g 1 b (fst hg b h)))
                                (Riemann_integrable_scal (-1) F 1 b (pF 1 b Rlt_0_1 h)))
                  (fun x h => hd x (Rlt_le_trans _ _ _ Rlt_0_1 h))
                  (power_decay_vanishes_infinity F a hb)) as hw.
    refine (improper_from_ext_on _ F 1 _ (fun b h => pF 1 b Rlt_0_1 h) (fun y _ => _)
              (improper_from_plus _ _ 1 _ _ (improper_from_scal p f 1 _ hf)
                 (improper_from_plus _ _ 1 _ _ (improper_from_scal q g 1 _ hg)
                    (improper_from_scal (-1) _ 1 _ hw)))).
    cbn beta. cring_paths.
  Qed.

  (** * 4. The functional equation *)

  (** [Γ (s + 1) = s Γ s] for [Re s > 0]. *)
  Theorem gamma_C_succ `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) (hs : 0 < Re s) (hs1 : 0 < Re (s + 1))
    : gamma_C (s + 1) hs1 = s * gamma_C s hs.
  Proof.
    pose proof (euler_re_head s hs).2 as hr. pose proof (euler_im_head s hs).2 as hi.
    pose proof (euler_re_tail s).2 as tr. pose proof (euler_im_tail s).2 as ti.
    rewrite (gamma_C_eq (s + 1) hs1 _ _ _ _
               (primitive_head _ _ _ _ _ _ _ _ hs (euler_re_integrable (s + 1))
                  (euler_re_succ_deriv s) (euler_re_succ_le s) hr hi)
               (primitive_tail _ _ _ _ _ _ _ _ (euler_re_integrable (s + 1))
                  (euler_re_succ_deriv s) (euler_re_succ_le s) tr ti)
               (primitive_head _ _ _ _ _ _ _ _ hs (euler_im_integrable (s + 1))
                  (euler_im_succ_deriv s) (euler_im_succ_le s) hi hr)
               (primitive_tail _ _ _ _ _ _ _ _ (euler_im_integrable (s + 1))
                  (euler_im_succ_deriv s) (euler_im_succ_le s) ti tr)).
    apply path_C; cbn [Re Im gamma_C mult C_mult]; cring_paths.
  Qed.

End Recurrence.
