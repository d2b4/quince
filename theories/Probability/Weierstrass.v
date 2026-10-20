(** The Weierstrass approximation theorem: a function continuous on a
    closed interval is a uniform limit of polynomial functions there.
    On [[0, 1]], [f] is bounded, say by [M], and uniformly continuous,
    with a radius [d] for [eps / 2]; the Bernstein polynomial of degree
    [n] is within [eps / 2 + 2 M / (d² n)] of [f] ([Bernstein]), which is
    below [eps] once [n] is large. On [[a, b]], approximate
    [t ↦ f (a + (b - a) t)] on [[0, 1]] and compose with the inverse
    affine map, which keeps polynomial functions polynomial.

    Original, following Bernstein (1912) as in Feller, *An Introduction
    to Probability Theory and Its Applications*, vol. II, section VII.2,
    and Rudin, *Principles of Mathematical Analysis*, 7.26, for the
    statement.

    Contents:
    1. Bounded continuous functions
    2. The Weierstrass approximation theorem

    Layer: Probability.
    Dependencies: Bernstein; Analysis PolyFun, UniformContinuity,
    ExtremeValue, Continuity; Numbers Linarith; Reals Axioms, Ring,
    Order, Inequalities, Abs, Archimedean; Hierarchy Operations,
    Notations, OrderedRing; HoTT Basics, Types, Truncations,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity ExtremeValue UniformContinuity PolyFun.
From Quince.Probability Require Import Bernstein.

Local Open Scope hierarchy_scope.

Section Weierstrass.

  Context `{Funext} `{ExcludedMiddle}.

  (** * 1. Bounded continuous functions *)

  Lemma continuity_ab_abs_bound (f : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on f a b)
    : merely {M : R & forall y, a ≤ y -> y ≤ b -> Rabs (f y) ≤ M}.
  Proof.
    pose proof (continuity_ab_bound f a b hab hc) as h1.
    pose proof (continuity_ab_bound (fun y => - f y) a b hab
                  (fun y ya yb => continuity_pt_opp f y (hc y ya yb))) as h2.
    strip_truncations. destruct h1 as [B1 h1], h2 as [B2 h2]. apply tr.
    exists (Rabs B1 + Rabs B2). intros y ya yb.
    pose proof (h1 y ya yb). pose proof (h2 y ya yb). pose proof (Rle_abs B1).
    pose proof (Rle_abs B2). pose proof (Rabs_pos B1). pose proof (Rabs_pos B2).
    apply Rabs_le; linarith.
  Qed.

  (** * 2. The Weierstrass approximation theorem *)

  Theorem weierstrass_unit (f : R -> R) (hc : continuous_on f 0 1) (eps : R) (he : 0 < eps)
    : merely {g : R -> R & (IsPolyFun g * forall x, 0 ≤ x -> x ≤ 1 -> Rabs (g x - f x) < eps)%type}.
  Proof.
    assert (e2 : 0 < eps / 2) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ Rlt_0_2)).
    pose proof (continuity_ab_abs_bound f 0 1 (Rlt_le_incl _ _ Rlt_0_1) hc) as hM.
    pose proof (Heine_cor2 f 0 1 hc (eps / 2) e2) as hd.
    strip_truncations. destruct hM as [M hM], hd as [d [d0 hd]].
    pose proof (Rle_trans _ _ _ (Rabs_pos _) (hM 0 (Rle_refl 0) (Rlt_le_incl _ _ Rlt_0_1))) as M0.
    pose (K := 2 * M / (d * d)).
    assert (dd : 0 < d * d) by exact (Rmult_lt_0_compat _ _ d0 d0).
    assert (K0 : 0 ≤ K).
    { apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ dd))]. }
    assert (K1 : 0 < K + 1) by linarith.
    pose proof (archimedes_inv (eps / 2 / (K + 1)) (Rmult_lt_0_compat _ _ e2 (Rinv_pos _ K1)))
      as hN.
    strip_truncations. destruct hN as [m hm].
    apply tr. exists (bernstein f (S m)). refine (bernstein_polyfun f (S m), _).
    intros x x0 x1. pose proof (bernstein_error x x0 x1 f M hM (eps / 2) d d0 hd m) as q.
    assert (t : K / INR (S m) < eps / 2).
    { pose proof (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos m))) as n0.
      refine (Rle_lt_trans _ ((K + 1) * / INR (S m)) _ _ _).
      - refine (Rmult_le_compat_r _ _ _ n0 _). linarith.
      - pose proof (Rmult_lt_compat_l _ _ _ K1 hm) as u.
        assert (e : (K + 1) * (eps / 2 / (K + 1)) = eps / 2)
          by (field_paths; split; [exact (Rlt_Req_neq' _ Rlt_0_2) | exact (Rlt_Req_neq' _ K1)]).
        rewrite e in u. exact u. }
    assert (e : eps / 2 + eps / 2 = eps) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    exact (Rlt_rewrite_r e (Rle_lt_trans _ _ _ q (Rplus_lt_compat_l _ _ _ t))).
  Qed.

  Theorem weierstrass (a b : R) (hab : a < b) (f : R -> R) (hc : continuous_on f a b)
    (eps : R) (he : 0 < eps)
    : merely {g : R -> R & (IsPolyFun g * forall x, a ≤ x -> x ≤ b -> Rabs (g x - f x) < eps)%type}.
  Proof.
    assert (w : 0 < b - a) by linarith.
    pose proof (Rlt_Req_neq' _ w) as wz.
    assert (hc' : continuous_on (fun t => f (a + (b - a) * t)) 0 1).
    { intros t t0 t1. refine (continuity_pt_comp (fun t => a + (b - a) * t) f t
                                (polyfun_continuous _ (polyfun_affine a (b - a)) t) (hc _ _ _)).
      - pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ w) t0). linarith.
      - pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ w) t1) as u.
        assert (e : (b - a) * 1 = b - a) by ring_paths. rewrite e in u. linarith. }
    pose proof (weierstrass_unit _ hc' eps he) as h. strip_truncations. destruct h as [g0 [hg0 hg]].
    apply tr. exists (fun x => g0 (- a / (b - a) + / (b - a) * x)).
    refine (polyfun_comp _ _ (polyfun_affine _ _) hg0, _).
    intros x xa xb.
    pose proof (Rlt_le_incl _ _ (Rinv_pos _ w)) as iw.
    assert (e : - a / (b - a) + / (b - a) * x = (x - a) * / (b - a)) by ring_paths.
    assert (t0 : 0 ≤ - a / (b - a) + / (b - a) * x).
    { rewrite e. refine (Rmult_le_pos _ _ _ iw). linarith. }
    assert (t1 : - a / (b - a) + / (b - a) * x ≤ 1).
    { rewrite e. assert (e1 : 1 = (b - a) * / (b - a)) by (field_paths; exact wz).
      rewrite e1. refine (Rmult_le_compat_r _ _ _ iw _). linarith. }
    pose proof (hg _ t0 t1) as q.
    assert (e2 : a + (b - a) * (- a / (b - a) + / (b - a) * x) = x) by (field_paths; exact wz).
    rewrite e2 in q. exact q.
  Qed.

End Weierstrass.
