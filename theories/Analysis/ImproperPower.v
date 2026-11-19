(** The improper integral of [tˢ⁻¹] over [(0, 1]] is [1 / s] for
    [s > 0] ([improper_left_Rpower]), the first integral of
    ImproperLeft, unbounded near [0] when [s < 1]. For [t > 0] the
    power [Rpower t s = exp (s ln t)] has derivative [s tˢ⁻¹]
    ([derivable_pt_lim_Rpower]), so under [ExcludedMiddle] the integral
    over [[c, b]] is [(bˢ - cˢ) / s] by the fundamental theorem, and
    [cˢ] tends to [0] with [c] by RealPower's continuity at [0].
    A primitive [F] of [f] on [(a, b]] whose values tend to [L] at [a]
    gives [f] the improper integral [F b - L]
    ([improper_left_primitive]), and so [tˢ⁻¹] the integral [bˢ / s]
    over any [(0, b]] ([improper_left_Rpower_to]).

    Original; nothing is copied.

    Contents:
    1. The derivative of the power
    2. The integral over [[c, b]]
    3. The improper integral over [(0, 1]]
    4. Primitives at the left end

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist.
From Quince.Analysis Require Import Exp ExpDerivative Ln LnDerivative Rpower RealPower
  PowerContinuity Continuity Derivatives Integral IntegralContinuous ExtremeValue FTC
  ImproperLeft.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The derivative of the power *)

Lemma derivable_pt_lim_Rpower `{lem : ExcludedMiddle} `{ua : Univalence} (s x : R) (hx : 0 < x)
  : derivable_pt_lim (fun t => Rpower t s) x (s * Rpower x (s - 1)).
Proof.
  refine (transport (derivable_pt_lim _ x) _
            (derivable_pt_lim_exp_comp _ x _
               (derivable_pt_lim_scal s _ x _ (derivable_pt_lim_ln x hx)))).
  change (Rpower x s * (s * / x) = s * Rpower x (s - 1)).
  rewrite (Rpower_pred x s hx). cfield_paths. exact (Rlt_neq _ hx).
Qed.

Lemma continuity_Rpower `{lem : ExcludedMiddle} `{ua : Univalence}
  (s x : R) (hx : 0 < x) : continuity_pt (fun t => Rpower t s) x.
Proof. exact (derivable_continuous_pt _ x _ (derivable_pt_lim_Rpower s x hx)). Qed.

(** [cˢ] is below any [eps > 0] for [c > 0] near [0]. *)
Lemma Rpower_small `{lem : ExcludedMiddle} `{ua : Univalence}
  (s : R) (hs : 0 < s) (eps : R) (he : 0 < eps)
  : merely {d : R & prod (0 < d) (forall c, 0 < c -> c < d -> Rpower c s < eps)}.
Proof.
  refine (Trunc_functor (-1) _ (continuity_pt_full _ 0 (continuity_power s hs 0) eps he)).
  intros [d [hd h]]. refine (d; (hd, fun c hc cd => _)).
  pose proof (h c (Rlt_rewrite_l (Rdist_0_r c @ Rabs_pos_eq c (Rlt_le_incl _ _ hc))^ cd)) as h'.
  rewrite (power_nonpos_base 0 s (Rle_refl 0)), Rdist_0_r, (power_pos_base c s hc) in h'.
  exact (Rle_lt_trans _ _ _ (Rle_abs _) h').
Qed.

Section Integral.

  (** * 2. The integral over [[c, b]] *)

  Lemma Rpower_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
    (s c b : R) (hc : 0 < c) (cb : c ≤ b)
    : Riemann_integrable (fun t => Rpower t (s - 1)) c b.
  Proof.
    refine (continuity_implies_RiemannInt _ c b cb (fun x xc _ => continuity_Rpower _ x _)).
    exact (Rlt_le_trans _ _ _ hc xc).
  Qed.

  Lemma RiemannInt_Rpower `{lem : ExcludedMiddle} `{ua : Univalence}
    (s c b : R) (hs : 0 < s) (hc : 0 < c)
    (pr : Riemann_integrable (fun t => Rpower t (s - 1)) c b)
    : RiemannInt _ c b pr = (Rpower b s - Rpower c s) / s.
  Proof.
    assert (hF : forall x, c ≤ x -> x ≤ b
                 -> derivable_pt_lim (fun t => / s * Rpower t s) x (Rpower x (s - 1))).
    { intros x xc _.
      refine (transport (derivable_pt_lim _ x) _
                (derivable_pt_lim_scal (/ s) _ x _
                   (derivable_pt_lim_Rpower s x (Rlt_le_trans _ _ _ hc xc)))).
      cfield_paths. exact (Rlt_neq _ hs). }
    rewrite (FTC_Riemann _ _ c b pr hF). cfield_paths. exact (Rlt_neq _ hs).
  Qed.

  (** * 3. The improper integral over [(0, 1]] *)

  Theorem improper_left_Rpower `{lem : ExcludedMiddle} `{ua : Univalence} (s : R) (hs : 0 < s)
    : is_improper_left (fun t => Rpower t (s - 1)) 0 1 (/ s).
  Proof.
    refine (fun c hc c1 => Rpower_integrable s c 1 hc c1, fun eps he => _).
    refine (Trunc_functor (-1) _ (Rpower_small s hs (eps * s) (Rmult_lt_0_compat _ _ he hs))).
    intros [d [hd h]]. refine (d; (hd, fun c pr hc cd => _)).
    rewrite (RiemannInt_Rpower s c 1 hs hc pr).
    pose proof (h c hc ltac:(linarith)) as hc'. pose proof (Rpower_pos c s) as hp.
    assert (e : (Rpower 1 s - Rpower c s) / s - / s = - (Rpower c s / s)).
    { rewrite Rpower_base_1. cfield_paths. exact (Rlt_neq _ hs). }
    unfold Rdist. rewrite e, Rabs_Ropp, (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rdiv_pos _ _ hp hs))).
    refine (Rlt_rewrite_r (_ : eps * s / s = eps)
              (Rmult_lt_compat_r _ _ _ (Rinv_pos _ hs) hc')).
    cfield_paths. exact (Rlt_neq _ hs).
  Qed.

  (** * 4. Primitives at the left end *)

  Lemma improper_left_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
    (f F : R -> R) (a b L : R)
    (pf : forall c, a < c -> c ≤ b -> Riemann_integrable f c b)
    (hF : forall x, a < x -> x ≤ b -> derivable_pt_lim F x (f x))
    (lim : forall eps, 0 < eps
       -> merely {d : R & prod (0 < d) (forall c, a < c -> c < a + d -> Rdist (F c) L < eps)})
    : is_improper_left f a b (F b - L).
  Proof.
    refine (pf, fun eps he => Trunc_functor (-1) _ (lim eps he)). intros [d [hd h]].
    refine (d; (hd, fun c pr hc cd => _)).
    rewrite (FTC_Riemann F f c b pr (fun x h1 h2 => hF x (Rlt_le_trans _ _ _ hc h1) h2)).
    assert (e : F b - F c - (F b - L) = - (F c - L)) by cring_paths.
    unfold Rdist. rewrite e, Rabs_Ropp. exact (h c hc cd).
  Qed.

  (** A primitive on all of [[a, b]] is continuous at [a]. *)
  Corollary improper_left_primitive_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (f F : R -> R) (a b : R) (ab : a ≤ b)
    (pf : forall c, a < c -> c ≤ b -> Riemann_integrable f c b)
    (hF : forall x, a ≤ x -> x ≤ b -> derivable_pt_lim F x (f x))
    : is_improper_left f a b (F b - F a).
  Proof.
    refine (improper_left_primitive f F a b (F a) pf (fun x h1 h2 => hF x (Rlt_le_incl _ _ h1) h2)
              (fun eps he => _)).
    refine (Trunc_functor (-1) _ (continuity_pt_full F a
              (derivable_continuous_pt _ a _ (hF a (Rle_refl a) ab)) eps he)).
    intros [d [hd h]]. refine (d; (hd, fun c hc cd => h c _)).
    unfold Rdist. rewrite (Rabs_pos_eq (c - a) ltac:(linarith)). linarith.
  Qed.

  Theorem improper_left_Rpower_to `{lem : ExcludedMiddle} `{ua : Univalence} (s b : R) (hs : 0 < s)
    : is_improper_left (fun t => Rpower t (s - 1)) 0 b (Rpower b s / s).
  Proof.
    refine (transport (is_improper_left _ 0 b) (_ : / s * Rpower b s - 0 = Rpower b s / s)
              (improper_left_primitive _ (fun t => / s * Rpower t s) 0 b 0
                 (fun c hc cb => Rpower_integrable s c b hc cb) (fun x hx _ => _) (fun eps he => _))).
    - cring_paths.
    - refine (transport (derivable_pt_lim _ x) _
                (derivable_pt_lim_scal (/ s) _ x _ (derivable_pt_lim_Rpower s x hx))).
      cfield_paths. exact (Rlt_neq _ hs).
    - refine (Trunc_functor (-1) _ (Rpower_small s hs (eps * s) (Rmult_lt_0_compat _ _ he hs))).
      intros [d [hd h]]. refine (d; (hd, fun c hc cd => _)).
      pose proof (h c hc ltac:(linarith)) as hc'. pose proof (Rpower_pos c s) as hp.
      rewrite Rdist_0_r, (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (Rinv_pos _ hs) hp))).
      refine (Rlt_rewrite_r (_ : / s * (eps * s) = eps) (Rmult_lt_compat_l _ _ _ (Rinv_pos _ hs) hc')).
      cfield_paths. exact (Rlt_neq _ hs).
  Qed.

End Integral.
