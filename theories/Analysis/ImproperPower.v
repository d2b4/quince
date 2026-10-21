(** The improper integral of [tˢ⁻¹] over [(0, 1]] is [1 / s] for
    [s > 0] ([improper_left_Rpower]), the first integral of
    ImproperLeft, unbounded near [0] when [s < 1]. For [t > 0] the
    power [Rpower t s = exp (s ln t)] has derivative [s tˢ⁻¹]
    ([derivable_pt_lim_Rpower]), so under [ExcludedMiddle] the integral
    over [[c, b]] is [(bˢ - cˢ) / s] by the fundamental theorem, and
    [cˢ] tends to [0] with [c] by RealPower's continuity at [0].

    Original; nothing is copied.

    Contents:
    1. The derivative of the power
    2. The integral over [[c, b]]
    3. The improper integral over [(0, 1]]

    Layer: Analysis.
    Dependencies: Exp, ExpDerivative, Ln, LnDerivative, Rpower,
    RealPower, PowerContinuity, Continuity, Derivatives, Integral,
    IntegralContinuous, ExtremeValue, FTC, ImproperLeft; Numbers
    Linarith; Reals Axioms, Ring, Order, Inequalities, Abs, Dist;
    Hierarchy Operations, Notations, Orders, Monoid, Ring, Field,
    OrderedRing, OrderedField; HoTT Basics, Types, Truncations,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist.
From Quince.Analysis Require Import Exp ExpDerivative Ln LnDerivative Rpower RealPower
  PowerContinuity Continuity Derivatives Integral IntegralContinuous ExtremeValue FTC
  ImproperLeft.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The derivative of the power *)

Lemma Rpower_pred (x s : R) (hx : 0 < x) : Rpower x s = Rpower x (s - 1) * x.
Proof.
  assert (e : Rpower x (s - 1) * x = Rpower x (s - 1) * Rpower x 1)
    by (rewrite (Rpower_1 x hx); reflexivity).
  rewrite e, <- Rpower_plus. apply (ap (Rpower x)). ring_paths.
Qed.

Lemma Rpower_base_1 (s : R) : Rpower 1 s = 1.
Proof. unfold Rpower. rewrite ln_1. refine (ap exp _ @ exp_0). ring_paths. Qed.

Lemma derivable_pt_lim_Rpower (s x : R) (hx : 0 < x)
  : derivable_pt_lim (fun t => Rpower t s) x (s * Rpower x (s - 1)).
Proof.
  refine (transport (derivable_pt_lim _ x) _
            (derivable_pt_lim_exp_comp _ x _
               (derivable_pt_lim_scal s _ x _ (derivable_pt_lim_ln x hx)))).
  change (Rpower x s * (s * / x) = s * Rpower x (s - 1)).
  rewrite (Rpower_pred x s hx). field_paths. exact (Rlt_Req_neq' _ hx).
Qed.

Lemma continuity_Rpower (s x : R) (hx : 0 < x) : continuity_pt (fun t => Rpower t s) x.
Proof. exact (derivable_continuous_pt _ x _ (derivable_pt_lim_Rpower s x hx)). Qed.

(** [cˢ] is below any [eps > 0] for [c > 0] near [0]. *)
Lemma Rpower_small (s : R) (hs : 0 < s) (eps : R) (he : 0 < eps)
  : merely {d : R & prod (0 < d) (forall c, 0 < c -> c < d -> Rpower c s < eps)}.
Proof.
  refine (Trunc_functor (-1) _ (continuity_pt_full _ 0 (continuity_power s hs 0) eps he)).
  intros [d [hd h]]. refine (d; (hd, fun c hc cd => _)).
  pose proof (h c (Rlt_rewrite_l (Rdist_0_r c @ Rabs_pos_eq c (Rlt_le_incl _ _ hc))^ cd)) as h'.
  rewrite (power_nonpos_base 0 s (Rle_refl 0)), Rdist_0_r, (power_pos_base c s hc) in h'.
  exact (Rle_lt_trans _ _ _ (Rle_abs _) h').
Qed.

Section Integral.

  Context `{ExcludedMiddle}.

  (** * 2. The integral over [[c, b]] *)

  Lemma Rpower_integrable (s c b : R) (hc : 0 < c) (cb : c ≤ b)
    : Riemann_integrable (fun t => Rpower t (s - 1)) c b.
  Proof.
    refine (continuity_implies_RiemannInt _ c b cb (fun x xc _ => continuity_Rpower _ x _)).
    exact (Rlt_le_trans _ _ _ hc xc).
  Qed.

  Lemma RiemannInt_Rpower (s c b : R) (hs : 0 < s) (hc : 0 < c)
    (pr : Riemann_integrable (fun t => Rpower t (s - 1)) c b)
    : RiemannInt _ c b pr = (Rpower b s - Rpower c s) / s.
  Proof.
    assert (hF : forall x, c ≤ x -> x ≤ b
                 -> derivable_pt_lim (fun t => / s * Rpower t s) x (Rpower x (s - 1))).
    { intros x xc _.
      refine (transport (derivable_pt_lim _ x) _
                (derivable_pt_lim_scal (/ s) _ x _
                   (derivable_pt_lim_Rpower s x (Rlt_le_trans _ _ _ hc xc)))).
      field_paths. exact (Rlt_Req_neq' _ hs). }
    rewrite (FTC_Riemann _ _ c b pr hF). field_paths. exact (Rlt_Req_neq' _ hs).
  Qed.

  (** * 3. The improper integral over [(0, 1]] *)

  Theorem improper_left_Rpower (s : R) (hs : 0 < s)
    : is_improper_left (fun t => Rpower t (s - 1)) 0 1 (/ s).
  Proof.
    refine (fun c hc c1 => Rpower_integrable s c 1 hc c1, fun eps he => _).
    refine (Trunc_functor (-1) _ (Rpower_small s hs (eps * s) (Rmult_lt_0_compat _ _ he hs))).
    intros [d [hd h]]. refine (d; (hd, fun c pr hc cd => _)).
    rewrite (RiemannInt_Rpower s c 1 hs hc pr).
    pose proof (h c hc ltac:(linarith)) as hc'. pose proof (Rpower_pos c s) as hp.
    assert (e : (Rpower 1 s - Rpower c s) / s - / s = - (Rpower c s / s)).
    { rewrite Rpower_base_1. field_paths. exact (Rlt_Req_neq' _ hs). }
    unfold Rdist. rewrite e, Rabs_Ropp, (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rdiv_pos _ _ hp hs))).
    refine (Rlt_rewrite_r (_ : eps * s / s = eps)
              (Rmult_lt_compat_r _ _ _ (Rinv_pos _ hs) hc')).
    field_paths. exact (Rlt_Req_neq' _ hs).
  Qed.

End Integral.
