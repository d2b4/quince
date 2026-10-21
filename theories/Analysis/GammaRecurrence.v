(** The functional equation of the Gamma function: under
    [ExcludedMiddle], [Γ (s + 1) = s Γ s] for real [s > 0]
    ([gamma_succ]). Integrating by parts on [[c, b]] with [0 < c],
    [tˢ] differentiated and [- e⁻ᵗ] the primitive of [e⁻ᵗ],
    [∫_c^b tˢ e⁻ᵗ = cˢ e⁻ᶜ - bˢ e⁻ᵇ + s ∫_c^b tˢ⁻¹ e⁻ᵗ]
    ([RiemannInt_euler_succ]). On [(0, 1]] the boundary term [cˢ e⁻ᶜ]
    is at most [cˢ], which vanishes at [0] (ImproperPower); on
    [[1, ∞)] the term [bˢ e⁻ᵇ] is at most [bⁿ e⁻ᵇ] once [s ≤ n], which
    vanishes at infinity (ExpPolyDecay). The two halves of [Γ (s + 1)]
    are [s] times those of [Γ s], less and plus [e⁻¹].

    Original; the statement is Flajolet and Sedgewick, Analytic
    Combinatorics (Cambridge, 2009; the book site's PDF dated
    2008/10/3), appendix B.3, p. 744, equation (11), proved there
    "through integration by parts".

    Contents:
    1. One step by parts
    2. The two halves
    3. The functional equation

    Layer: Analysis.
    Dependencies: Exp, Rpower, Continuity, Derivatives, Sequences, Integral,
    IntegralLinear, IntegrationRules, Improper, ImproperLeft,
    ImproperExp, ImproperPower, ExpPolyDecay, GammaNat, GammaReal;
    Numbers Linarith; Reals Axioms, Ring, Order, Inequalities, Dist, MinMax,
    Pow; Hierarchy Operations, Notations, Orders, OrderedRing, Field;
    HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing Field.
From Quince.Reals Require Import Axioms Ring Order Inequalities Dist MinMax Pow.
From Quince.Analysis Require Import Exp Rpower Continuity Derivatives Sequences Integral
  IntegralLinear IntegrationRules Improper ImproperLeft ImproperExp ImproperPower ExpPolyDecay
  GammaNat GammaReal.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. One step by parts *)

Lemma euler_integrand_succ (s t : R) : euler_integrand (s + 1) t = Rpower t s * exp_decay 1 t.
Proof.
  unfold euler_integrand. assert (e : s + 1 - 1 = s) by ring_paths. rewrite e. reflexivity.
Qed.

(** [k + g + s I] is within [e] of [k + s l] when [|g| < e / 2] and
    [I] is within [e / (2 s)] of [l]. *)
Lemma Rdist_scaled_step (k g s I l e : R) (hs : 0 < s) (hg1 : - (e / 2) < g) (hg2 : g < e / 2)
  (hI : Rdist I l < e / 2 / s)
  : Rdist (k + g + s * I) (k + s * l) < e.
Proof.
  destruct (Rdist_lt_bounds _ _ _ hI) as [lo hi].
  pose proof (Rmult_lt_compat_l _ _ _ hs lo) as lo'.
  pose proof (Rmult_lt_compat_l _ _ _ hs hi) as hi'.
  assert (x1 : s * (l - e / 2 / s) = s * l - e / 2).
  { field_paths. split; [exact (Rlt_Req_neq' _ Rlt_0_2) | exact (Rlt_Req_neq' _ hs)]. }
  assert (x2 : s * (l + e / 2 / s) = s * l + e / 2).
  { field_paths. split; [exact (Rlt_Req_neq' _ Rlt_0_2) | exact (Rlt_Req_neq' _ hs)]. }
  rewrite x1 in lo'. rewrite x2 in hi'.
  apply Rdist_lt_of_bounds; clear -lo' hi' hg1 hg2; linarith.
Qed.

Section Recurrence.

  Context `{ExcludedMiddle}.

  Lemma RiemannInt_euler_succ (s c b : R) (hc : 0 < c) (cb : c ≤ b)
    (pr : Riemann_integrable (euler_integrand (s + 1)) c b)
    (pr' : Riemann_integrable (euler_integrand s) c b)
    : RiemannInt (euler_integrand (s + 1)) c b pr
      = Rpower c s * exp_decay 1 c - Rpower b s * exp_decay 1 b
        + s * RiemannInt (euler_integrand s) c b pr'.
  Proof.
    destruct (RiemannInt_by_parts_continuous (fun t => Rpower t s)
                (fun t => s * Rpower t (s - 1)) (fun t => - exp_decay 1 t) (exp_decay 1) c b cb
                (fun t h _ => derivable_pt_lim_Rpower s t (Rlt_le_trans _ _ _ hc h))
                (fun t _ _ => derivable_pt_lim_neg_exp_decay t)
                (fun t h _ => continuity_pt_mult _ _ t (continuity_pt_const _ t)
                                (continuity_Rpower (s - 1) t (Rlt_le_trans _ _ _ hc h)))
                (fun t _ _ => derivable_continuous_pt _ t _ (derivable_pt_lim_exp_decay 1 t)))
      as [p1 [p2 e]].
    pose proof (Riemann_integrable_scal (- s) _ c b pr') as q.
    assert (et : forall t, s * Rpower t (s - 1) * - exp_decay 1 t = - s * euler_integrand s t).
    { intro t. unfold euler_integrand. ring_paths. }
    refine (concat (RiemannInt_ext _ _ c b pr p1 (euler_integrand_succ s)) (concat e _)).
    rewrite (RiemannInt_ext _ _ c b p2 q et), (RiemannInt_scal _ _ c b pr' q). ring_paths.
  Qed.

  (** * 2. The two halves *)

  Lemma euler_head_succ (s : R) (hs : 0 < s) (l : R)
    (h : is_improper_left (euler_integrand s) 0 1 l)
    : is_improper_left (euler_integrand (s + 1)) 0 1 (- exp_decay 1 1 + s * l).
  Proof.
    refine (fun c h1 h2 => euler_integrable (s + 1) c 1 h1 h2, fun eps he => _).
    pose proof (Rhalf_pos _ he) as he2.
    pose proof (snd h _ (Rdiv_pos _ _ he2 hs)) as w1. pose proof (Rpower_small s hs _ he2) as w2.
    strip_truncations. destruct w1 as [d1 [hd1 t1]]. destruct w2 as [d2 [hd2 t2]].
    refine (tr (Rmin d1 d2; (Rmin_glb_lt _ _ _ hd1 hd2, fun c pr ac cd => _))).
    pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2).
    pose proof (integrable_le _ c 1 pr) as c1. pose proof (euler_integrable s c 1 ac c1) as pr'.
    rewrite (RiemannInt_euler_succ s c 1 ac c1 pr pr'), Rpower_base_1.
    assert (g0 : 0 < Rpower c s * exp_decay 1 c)
      by exact (Rmult_lt_0_compat _ _ (Rpower_pos c s) (exp_pos _)).
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rpower_pos c s))
                  (exp_decay_le_1 c (Rlt_le_incl _ _ ac))).
    assert (cd2 : c < d2) by linarith. pose proof (t2 c ac cd2).
    assert (cd1 : c < 0 + d1) by linarith.
    assert (eq : Rpower c s * exp_decay 1 c - 1 * exp_decay 1 1 + s * RiemannInt _ c 1 pr'
                 = - exp_decay 1 1 + Rpower c s * exp_decay 1 c + s * RiemannInt _ c 1 pr')
      by ring_paths.
    rewrite eq. apply Rdist_scaled_step; [exact hs | linarith | linarith | exact (t1 c pr' ac cd1)].
  Qed.

  Lemma euler_tail_succ (s : R) (hs : 0 < s) (m : R)
    (h : is_improper_from (euler_integrand s) 1 m)
    : is_improper_from (euler_integrand (s + 1)) 1 (exp_decay 1 1 + s * m).
  Proof.
    refine (fun b hb => euler_integrable (s + 1) 1 b Rlt_0_1 hb, fun eps he => _).
    pose proof (Rhalf_pos _ he) as he2.
    pose proof (snd h _ (Rdiv_pos _ _ he2 hs)) as w1. pose proof (archimedes s) as w2.
    strip_truncations. destruct w1 as [B1 t1]. destruct w2 as [n hn].
    destruct (poly_exp_decay 1 Rlt_0_1 n (eps / 2) he2) as [B2 [_ t2]].
    refine (tr (past 1 B1 B2; fun b pr hb => _)).
    pose proof (Rle_trans _ _ _ (past_a 1 B1 B2) hb) as b1.
    pose proof (euler_integrable s 1 b Rlt_0_1 b1) as pr'.
    rewrite (RiemannInt_euler_succ s 1 b Rlt_0_1 b1 pr pr'), Rpower_base_1.
    assert (g0 : 0 < Rpower b s * exp_decay 1 b)
      by exact (Rmult_lt_0_compat _ _ (Rpower_pos b s) (exp_pos _)).
    assert (g1 : Rpower b s * exp_decay 1 b ≤ pow b n * exp_decay 1 b).
    { rewrite <- (Rpower_pow n b ltac:(linarith)).
      exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (exp_pos _))
               (Rpower_le_exponent b _ _ b1 (Rlt_le_incl _ _ hn))). }
    pose proof (t2 b (Rle_trans _ _ _ (past_2 1 B1 B2) hb)) as g2.
    change (pow b n * exp_decay 1 b < eps / 2) in g2.
    assert (eq : 1 * exp_decay 1 1 - Rpower b s * exp_decay 1 b + s * RiemannInt _ 1 b pr'
                 = exp_decay 1 1 + - (Rpower b s * exp_decay 1 b) + s * RiemannInt _ 1 b pr')
      by ring_paths.
    rewrite eq. apply Rdist_scaled_step; [exact hs | linarith | linarith |].
    exact (t1 b pr' (Rle_trans _ _ _ (past_1 1 B1 B2) hb)).
  Qed.

  (** * 3. The functional equation *)

  (** [Γ (s + 1) = s Γ s]. *)
  Theorem gamma_succ (s : R) (hs : 0 < s) (hs1 : 0 < s + 1) : gamma (s + 1) hs1 = s * gamma s hs.
  Proof.
    rewrite (gamma_eq (s + 1) hs1 _ _ (euler_head_succ s hs _ (euler_head s hs).2)
               (euler_tail_succ s hs _ (euler_tail s).2)).
    unfold gamma. ring_paths.
  Qed.

End Recurrence.
