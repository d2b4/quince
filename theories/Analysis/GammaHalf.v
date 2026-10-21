(** The Gamma function at one half: under [ExcludedMiddle],
    [Γ (1 / 2) = √π] ([gamma_half]). Substituting [t = x²], through
    [phi t = t^(1/2)] with derivative [t^(-1/2) / 2], turns
    [∫_c^b t^(-1/2) e⁻ᵗ dt] into [2 ∫ e^(-x²) dx] between [√c] and [√b]
    ([RiemannInt_euler_half]), that is [2 (G √b - G √c)] for the
    Gaussian primitive [G x = ∫₀ˣ e^(-x²)] of GaussianDerivative. As
    [c → 0⁺], [√c → 0] (ImproperPower) and [G] is continuous with
    [G 0 = 0], so the half over [(0, 1]] is [2 G 1]; as [b → ∞],
    [√b → ∞] and [G] tends to [√π / 2] (Gaussian), so the half over
    [[1, ∞)] is [2 (√π / 2 - G 1)]. Their sum is [√π].

    Original; the statement is Flajolet and Sedgewick, Analytic
    Combinatorics (Cambridge, 2009; the book site's PDF dated
    2008/10/3), appendix B.3, p. 744, equation (12),
    [Γ (1/2) = ∫₀^∞ e⁻ᵗ dt / √t = 2 ∫₀^∞ e^(-x²) dx = √π].

    Contents:
    1. The square root as a power
    2. The substitution
    3. The two halves and [Γ (1 / 2)]

    Layer: Analysis.
    Dependencies: Exp, Ln, Rpower, Sqrt, Continuity, Derivatives, Integral,
    IntegralLinear, IntegralContinuous, Primitive, IntegrationRules,
    Improper, ImproperLeft, ImproperExp, ImproperPower, ImproperShift,
    Pi, GaussianDerivative,
    Gaussian, GammaReal; Numbers Linarith; Reals Axioms, Ring, Order,
    Inequalities, Dist, MinMax; Hierarchy Operations, Notations, Orders,
    OrderedRing, Field; HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing Field.
From Quince.Reals Require Import Axioms Ring Order Inequalities Dist MinMax.
From Quince.Analysis Require Import Exp Ln Rpower Sqrt Continuity Derivatives Integral
  IntegralLinear IntegralContinuous Primitive IntegrationRules Improper ImproperLeft ImproperExp
  ImproperPower ImproperShift Pi GaussianDerivative Gaussian GammaReal.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The square root as a power *)

Lemma Rinv_2_pos : 0 < / (2 : R).
Proof. pose proof Rlt_0_2. linarith. Qed.

Lemma Rpower_half_sq (t : R) (ht : 0 < t) : Rpower t (/ 2) * Rpower t (/ 2) = t.
Proof.
  rewrite <- Rpower_plus.
  assert (e : / 2 + / 2 = (1 : R)) by (pose proof Rlt_0_2; field_paths; apply Rlt_Req_neq'; assumption).
  rewrite e. exact (Rpower_1 t ht).
Qed.

Lemma Rpower_half_le (x y : R) (hx : 0 < x) (xy : x ≤ y) : Rpower x (/ 2) ≤ Rpower y (/ 2).
Proof.
  exact (exp_le _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ Rinv_2_pos) (ln_le x y hx xy))).
Qed.

Lemma Rpower_half_of_sq (M : R) (hM : 0 < M) : Rpower (M * M) (/ 2) = M.
Proof.
  unfold Rpower. rewrite (ln_mult M M hM hM).
  assert (e : / 2 * (ln M + ln M) = ln M)
    by (pose proof Rlt_0_2; field_paths; apply Rlt_Req_neq'; assumption).
  rewrite e. exact (exp_ln M hM).
Qed.

(** * 2. The substitution *)

Lemma euler_half_subst (t : R) (ht : 0 < t)
  : gauss (Rpower t (/ 2)) * (/ 2 * Rpower t (/ 2 - 1)) = / 2 * euler_integrand (/ 2) t.
Proof.
  unfold gauss, euler_integrand, exp_decay. rewrite (Rpower_half_sq t ht).
  assert (e : - (1 * t) = - t) by ring_paths.
  rewrite e. ring_paths.
Qed.

Section GammaHalf.

  Context `{ExcludedMiddle}.

  Lemma continuity_euler_half_subst (t : R) (ht : 0 < t)
    : continuity_pt (fun t => gauss (Rpower t (/ 2)) * (/ 2 * Rpower t (/ 2 - 1))) t.
  Proof.
    refine (continuity_pt_mult _ _ t _ _).
    - exact (continuity_pt_comp _ gauss t (continuity_Rpower _ t ht) (continuity_gauss _)).
    - exact (continuity_pt_mult _ _ t (continuity_pt_const _ t) (continuity_Rpower _ t ht)).
  Qed.

  (** [∫_c^b t^(-1/2) e⁻ᵗ = 2 (G √b - G √c)]. *)
  Theorem RiemannInt_euler_half (c b : R) (hc : 0 < c) (cb : c ≤ b)
    (pr : Riemann_integrable (euler_integrand (/ 2)) c b)
    : RiemannInt (euler_integrand (/ 2)) c b pr
      = 2 * (gauss_G (Rpower b (/ 2)) - gauss_G (Rpower c (/ 2))).
  Proof.
    pose proof (Rpower_half_le c b hc cb) as le.
    pose (q := continuity_implies_RiemannInt _ c b cb
                 (fun t h _ => continuity_euler_half_subst t (Rlt_le_trans _ _ _ hc h))).
    pose proof (RiemannInt_substitution_le gauss continuity_gauss (fun t => Rpower t (/ 2))
                  (fun t => / 2 * Rpower t (/ 2 - 1)) c b
                  (fun t h _ => derivable_pt_lim_Rpower _ t (Rlt_le_trans _ _ _ hc h)) q le
                  (gauss_integrable _ _ le)) as e1.
    pose (p2 := Riemann_integrable_scal (/ 2) _ c b pr).
    rewrite (RiemannInt_ext_on _ _ c b q p2
               (fun t h _ => euler_half_subst t (Rlt_le_trans _ _ _ hc h))) in e1.
    rewrite (RiemannInt_scal _ _ c b pr p2) in e1.
    rewrite <- (primitive_increment gauss continuity_gauss 0 _ _ le) in e1.
    unfold gauss_G. rewrite <- e1. pose proof Rlt_0_2. field_paths. apply Rlt_Req_neq'. assumption.
  Qed.

  (** * 3. The two halves and [Γ (1 / 2)] *)

  Lemma continuity_gauss_G_0 : continuity_pt gauss_G 0.
  Proof.
    exact (derivable_continuous_pt _ 0 _ (derivable_pt_lim_primitive gauss continuity_gauss 0 0)).
  Qed.

  Theorem improper_left_euler_half
    : is_improper_left (euler_integrand (/ 2)) 0 1 (2 * gauss_G 1).
  Proof.
    refine (fun c h1 h2 => euler_integrable _ c 1 h1 h2, fun eps he => _).
    pose proof Rlt_0_2.
    pose proof (continuity_pt_full _ 0 continuity_gauss_G_0 (eps / 2) ltac:(linarith)) as w1.
    pose proof (Rpower_small (/ 2) Rinv_2_pos) as w2.
    strip_truncations. destruct w1 as [d1 [hd1 hG]].
    refine (Trunc_functor (-1) _ (w2 d1 hd1)). clear w2.
    intros [d [hd hp]]. refine (d; (hd, fun c pr hc cd => _)).
    pose proof (integrable_le _ _ _ pr) as c1.
    rewrite (RiemannInt_euler_half c 1 hc c1 pr), Rpower_base_1.
    pose proof (Rpower_pos c (/ 2)) as p0.
    pose proof (hp c hc ltac:(linarith)) as p1.
    assert (hd' : Rdist (Rpower c (/ 2)) 0 < d1) by (apply Rdist_lt_of_bounds; linarith).
    pose proof (Rdist_lt_bounds _ _ _ (hG _ hd')) as [b1 b2].
    rewrite gauss_G_0 in b1, b2.
    refine (Rdist_lt_of_bounds _ _ _ _ _); linarith.
  Qed.

  Theorem improper_from_euler_half
    : is_improper_from (euler_integrand (/ 2)) 1 (2 * (gauss_half - gauss_G 1)).
  Proof.
    refine (fun b h => euler_integrable _ 1 b Rlt_0_1 h, fun eps he => tr _).
    pose proof Rlt_0_2.
    destruct (gauss_G_limit (eps / 2) ltac:(linarith)) as [B hB].
    pose proof (Rlt_le_trans _ _ _ Rlt_0_1 (Rmax_l 1 B)) as M0.
    exists (Rmax 1 B * Rmax 1 B). intros b pr hb.
    pose proof (integrable_le _ _ _ pr) as b1.
    rewrite (RiemannInt_euler_half 1 b Rlt_0_1 b1 pr), Rpower_base_1.
    pose proof (Rpower_half_le _ b (Rmult_lt_0_compat _ _ M0 M0) hb) as hM.
    rewrite (Rpower_half_of_sq _ M0) in hM.
    pose proof (Rdist_lt_bounds _ _ _ (hB _ (Rle_trans _ _ _ (Rmax_r 1 B) hM))) as [c1 c2].
    refine (Rdist_lt_of_bounds _ _ _ _ _); linarith.
  Qed.

  (** [Γ (1 / 2) = √π]. *)
  Theorem gamma_half (hs : 0 < / 2) : gamma (/ 2) hs = sqrt pi.
  Proof.
    rewrite (gamma_eq _ hs _ _ improper_left_euler_half improper_from_euler_half).
    unfold gauss_half. pose proof Rlt_0_2. field_paths. apply Rlt_Req_neq'. assumption.
  Qed.

End GammaHalf.
