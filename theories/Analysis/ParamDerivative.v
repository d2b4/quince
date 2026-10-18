(** Differentiation under the integral sign (Leibniz's rule), under
    [ExcludedMiddle]. Let [f t x] have [t]-derivative [g t x] for [t]
    near [t0] and every [x] in [c, d], and let [g] be jointly
    continuous along the segment [{t0} x [c, d]]. On a radius around
    [t0], [g t x] is within [eps] of [g t0 x] for every [x], so by the
    increment bound of UniformDerivative the difference quotient of
    [f . x] at [t0] is within [eps] of [g t0 x]; integrating over
    [c, d], the difference quotient of the integral of [f t] is within
    [eps (d - c)] of the integral of [g t0]. No continuity of [f] in
    [x] beyond integrability is assumed.

    Original; Spivak, Calculus, the statements on integrals depending on
    a parameter, for the statement list.

    Contents:
    1. The difference quotient of one slice
    2. The difference quotient of the integral
    3. Leibniz's rule

    Layer: Analysis.
    Dependencies: ParamContinuity, UniformDerivative, Integral,
    IntegralLinear; Reals Axioms, Ring, Order, Inequalities, MinMax,
    Abs, Dist; Analysis Sequences, FunctionLimits, Derivatives, Rolle,
    IntermediateValue; Hierarchy Operations, Notations; HoTT Basics,
    Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities MinMax Abs Dist.
From Quince.Analysis Require Import Sequences FunctionLimits Derivatives Rolle IntermediateValue
  Integral IntegralLinear UniformDerivative ParamContinuity.
Local Open Scope hierarchy_scope.

Section Leibniz.

  Context `{ExcludedMiddle}.

  (** * 1. The difference quotient of one slice *)

  Lemma Rdist_le_of_bounds (y t0 e : R) : t0 - e ≤ y -> y ≤ t0 + e -> Rdist y t0 ≤ e.
  Proof.
    intros h1 h2. apply Rabs_le.
    - refine (Rle_rewrite_l (x := t0 - e - t0) _ (Rplus_le_compat_r _ _ (- t0) h1)). ring_paths.
    - refine (Rle_rewrite_r (y := t0 + e - t0) _ (Rplus_le_compat_r _ _ (- t0) h2)). ring_paths.
  Qed.

  Lemma Rh_neq (h : R) : h <> 0 -> Logic.not (Req h 0).
  Proof. intros hh q. exact (Empty_False (hh (Req_paths _ _ q))). Qed.

  (** If [p] has derivative [p' s] within [e] of [k] on [[t0 - e', t0 + e']],
      its difference quotient at [t0] is within [e] of [k]. *)
  Lemma slice_quotient (p p' : R -> R) (k t0 e e' h : R)
    (hd : forall s, t0 - e' ≤ s -> s ≤ t0 + e' -> derivable_pt_lim p s (p' s))
    (hb : forall s, t0 - e' ≤ s -> s ≤ t0 + e' -> Rabs (p' s - k) ≤ e)
    (pe' : 0 < e') (hh : h <> 0) (hdist : Rdist h 0 < e')
    : Rabs ((p (t0 + h) - p t0) / h - k) ≤ e.
  Proof.
    destruct (Rdist_lt_bounds (t0 + h) t0 e' (Rlt_rewrite_l (Rdist_shift t0 h)^ hdist)) as [l1 l2].
    pose proof (Rlt_le_incl _ _ (Rminus_lt_self t0 e' pe')) as l3.
    pose proof (Rlt_le_incl _ _ (Rlt_plus_pos t0 e' pe')) as l4.
    pose proof (increment_bound (fun s => p s - k * s) (fun s => p' s - k * 1) _ _ t0 (t0 + h) e
                  (fun s h1 h2 => derivable_pt_lim_minus _ _ s _ _ (hd s h1 h2)
                                    (derivable_pt_lim_scal k _ s _ (derivable_pt_lim_id s)))
                  (fun s h1 h2 => Rle_rewrite_l (ap (fun w => Rabs (p' s - w)) (Rmult_1_r k)^)
                                    (hb s h1 h2))
                  l3 l4 (Rlt_le_incl _ _ l1) (Rlt_le_incl _ _ l2)) as b.
    refine (Rle_rewrite_l (ap Rabs _) (quotient_dist_le p (fun s => k * s) t0 h e hh
              (Rle_rewrite_r (ap (fun w => e * Rabs w) _) (Rle_rewrite_l (ap Rabs _) b)))).
    - unfold quotient. field_paths. exact (Rh_neq h hh).
    - ring_paths.
    - ring_paths.
  Qed.

  (** * 2. The difference quotient of the integral *)

  Lemma integral_quotient (f : R -> R -> R) (g0 : R -> R) (c d t0 h : R)
    (pf : forall t, Riemann_integrable (f t) c d) (pg : Riemann_integrable g0 c d)
    : {pq : Riemann_integrable (fun y => / h * (f (t0 + h) y - f t0 y) - g0 y) c d
       & (RiemannInt (f (t0 + h)) c d (pf (t0 + h)) - RiemannInt (f t0) c d (pf t0)) / h
         - RiemannInt g0 c d pg = RiemannInt _ c d pq}.
  Proof.
    pose (pd := Riemann_integrable_minus _ _ c d (pf (t0 + h)) (pf t0)).
    pose (ps := Riemann_integrable_scal (/ h) _ c d pd).
    exists (Riemann_integrable_minus _ _ c d ps pg).
    rewrite (RiemannInt_minus _ g0 c d ps pg), (RiemannInt_scal (/ h) _ c d pd ps).
    rewrite (RiemannInt_minus (f (t0 + h)) (f t0) c d (pf (t0 + h)) (pf t0) pd). ring_paths.
  Qed.

  (** * 3. Leibniz's rule *)

  Theorem param_derivative (f g : R -> R -> R) (c d t0 r : R) (cd : c ≤ d) (hr : 0 < r)
    (hd : forall x t, c ≤ x -> x ≤ d -> Rdist t t0 < r
          -> derivable_pt_lim (fun s => f s x) t (g t x))
    (hg : forall x, c ≤ x -> x ≤ d -> cont2_at g t0 x)
    (pf : forall t, Riemann_integrable (f t) c d) (pg : Riemann_integrable (g t0) c d)
    : derivable_pt_lim (fun t => RiemannInt (f t) c d (pf t)) t0 (RiemannInt (g t0) c d pg).
  Proof.
    intros eps he.
    pose proof (Rdiv_pos _ _ he (Rlength_pos c d cd)) as pe.
    refine (Trunc_functor (-1) _ (slice_uniform g t0 c d cd hg _ pe)). intros [rho [prho hrho]].
    pose proof (Rmin_pos _ _ prho hr) as pm. pose proof (Rhalf_pos _ pm) as pm2.
    set (e' := Rmin rho r / 2) in *.
    assert (near : forall s, t0 - e' ≤ s -> s ≤ t0 + e' -> (Rdist s t0 < rho) * (Rdist s t0 < r)).
    { intros s h1 h2. pose proof (Rle_lt_trans _ _ _ (Rdist_le_of_bounds s t0 e' h1 h2)
                                    (Rhalf_lt_self _ pm)) as q.
      exact (Rlt_le_trans _ _ _ q (Rmin_l _ _), Rlt_le_trans _ _ _ q (Rmin_r _ _)). }
    exists e'. refine (pm2, fun h hh hdist => _).
    destruct (integral_quotient f (g t0) c d t0 h pf pg) as [pq e].
    change (Rabs ((RiemannInt (f (t0 + h)) c d (pf (t0 + h)) - RiemannInt (f t0) c d (pf t0)) / h
                  - RiemannInt (g t0) c d pg) < eps).
    rewrite e.
    refine (Rle_lt_trans _ _ _ (RiemannInt_abs_bound _ c d _ pq (fun x h1 h2 => _))
              (length_scaled_lt c d eps cd he)).
    refine (Rle_rewrite_l (ap Rabs _) (slice_quotient (fun s => f s x) (fun s => g s x) (g t0 x)
              t0 _ e' h (fun s k1 k2 => hd x s h1 h2 (snd (near s k1 k2)))
              (fun s k1 k2 => Rlt_le_incl _ _ (hrho x h1 h2 s x t0 x (fst (near s k1 k2))
                                 (Rlt_rewrite_l (Rdist_eq x)^ prho)
                                 (Rlt_rewrite_l (Rdist_eq t0)^ prho)
                                 (Rlt_rewrite_l (Rdist_eq x)^ prho)))
              pm2 hh hdist)).
    field_paths. exact (Rh_neq h hh).
  Qed.

End Leibniz.
