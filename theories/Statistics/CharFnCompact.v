(** Equal characteristic functions give equal expectations of every
    continuous [g] vanishing outside an interval
    ([char_fn_eq_compact]), the second step of Lévy's uniqueness
    theorem. Such a [g] is bounded, [|g| ≤ B]
    ([compact_support_bounded]). Given [ε], take [M] beyond which both
    laws put less than [ε] ([CharFnContinuity.tail_small]), and a
    polynomial [q] with [|q (u x) - g x| < ε] on [[-(M + 1), M + 1]]
    ([CharFnInterval.approx_poly_cos]). Every value of [u] is a value
    on the interval, so [|q ∘ u| ≤ B + ε] everywhere, and [E g] is
    within [ε + (2 B + ε) Q(|x| > M)] of [E (q ∘ u)]
    ([expectation_near_poly]); and [E₁ (q ∘ u) = E₂ (q ∘ u)] by
    [CharFnPolynomial.char_fn_eq_polyfun_cos]
    ([char_fn_compact_near]).

    Original, following Avigad, Hölzl and Serafin, "A formally verified
    proof of the central limit theorem", arXiv 1405.7012v3, section 4.3,
    pp. 29-30 ([Levy_uniqueness]), for the statement it leads to; their
    proof goes through the inversion theorem, and the route by
    Stone-Weierstrass is this library's.

    Contents:
    1. The tails
    2. Equal expectations

    Layer: Statistics.
    Dependencies: Statistics CharFnInterval, CharFnPolynomial,
    CharFnContinuity, CharacteristicFunction; Probability Slutsky,
    LebesgueExpectation, ProbabilityMeasure; Measure IndicatorReal,
    Integrable, MeasurableReal, Borel, MeasurableMap, SigmaAlgebra;
    Topology CompactInterval; Analysis PolyFun, Sequences, Continuity;
    Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, AbsTriangle; Hierarchy Operations, Notations;
    HoTT Basics, Types, Truncations.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity PolyFun.
From Quince.Topology Require Import CompactInterval.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Slutsky.
From Quince.Statistics Require Import CharacteristicFunction CharFnContinuity CharFnPolynomial
  CharFnInterval.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The tails *)

Section Tails.

  Context `{Univalence} `{ExcludedMiddle}.

  (** A continuous [g] vanishing outside [[-L, L]] is bounded. *)
  Lemma compact_support_bounded (g : R -> R) (cg : forall y, continuity_pt g y) (L : R)
    (gz : forall x, L < Rabs x -> g x = 0)
    : merely {B : R & ((0 ≤ B) * forall x, Rabs (g x) ≤ B)%type}.
  Proof.
    refine (Trunc_rec _ (continuous_bounded_interval g cg (- L) L)). intros [B hB].
    apply tr. exists (Rabs B). refine (Rabs_pos B, fun x => _).
    destruct (Rle_lt_dec (Rabs x) L) as [l | l].
    - destruct (Rabs_le_bounds _ _ l) as [lo hi].
      pose proof (hB x lo hi). pose proof (Rle_abs B). linarith.
    - rewrite (gz x l), Rabs_R0. exact (Rabs_pos B).
  Qed.

  (** Against a polynomial in [u] within [ε] of [g] on the interval,
      [E g] moves by at most [ε + (2 B + ε) Q(|x| > N)], for [N ≤ M]. *)
  Lemma expectation_near_poly (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q}
    (g : R -> R) (cg : forall y, continuity_pt g y) (B : R) (gB : forall x, Rabs (g x) ≤ B)
    (M N : R) (N0 : 0 ≤ N) (NM : N ≤ M) (eps : R) (he : 0 < eps) (q : R -> R) (pq : IsPolyFun q)
    (hq : forall x, cos_interval M x -> Rabs (q (ucos M x) - g x) < eps)
    : Rabs (expectation Q g - expectation Q (fun x => q (ucos M x)))
      ≤ eps + (2 * B + eps) * Q (level_gt (fun x => Rabs x) N).
  Proof.
    assert (M0 : 0 ≤ M) by linarith.
    assert (qB : forall t, Rabs (q (ucos M t)) ≤ B + eps).
    { intro t. destruct (ucos_value M M0 t) as [y [hy e]]. rewrite <- e.
      pose proof (hq y hy). pose proof (gB y).
      pose proof (Rabs_triang (q (ucos M y) - g y) (g y)) as k.
      assert (e2 : q (ucos M y) - g y + g y = q (ucos M y)) by ring_paths.
      rewrite e2 in k. linarith. }
    assert (cq : forall y, continuity_pt (fun x => q (ucos M x)) y)
      by (intro y; exact (continuity_pt_comp _ q y (ucos_continuity M y)
                            (polyfun_continuous q pq _))).
    set (A := level_gt (fun x : R => Rabs x) N).
    pose proof (measurable_abs_gt idmap _ N : is_measurable A) as mA.
    pose proof (integrable_prind Q A mA). pose proof (measurable_rind A mA).
    pose proof (integrable_bounded Q g
                  (IsMeasurableMap0 := borel_continuous_R _
                                         (IsContinuous0 := iscontinuous_of_pt _ cg))
                  B gB) as i1.
    pose proof (integrable_bounded Q (fun x => q (ucos M x))
                  (IsMeasurableMap0 := borel_continuous_R _
                                         (IsContinuous0 := iscontinuous_of_pt _ cq))
                  (B + eps) qB) as i2.
    assert (rb : forall x, Rabs (rind A x) ≤ 1).
    { intro x. pose proof Rlt_0_1. destruct (LEM (A x) _) as [a | n].
      - rewrite (rind_in A x a). apply Rabs_le; linarith.
      - rewrite (rind_out A x n). apply Rabs_le; linarith. }
    pose proof (integrable_scal_bounded Q (2 * B + eps) (rind A) rb) as i3.
    pose proof (integrable_plus (pmeasure Q) (fun _ : R => eps)
                  (fun x => (2 * B + eps) * rind A x)) as i4.
    refine (Rle_trans _ _ _ (expectation_dist_le Q _ _
                               (fun x => eps + (2 * B + eps) * rind A x) _) _).
    { intro x. destruct (LEM (A x) _) as [a | n].
      - rewrite (rind_in A x a).
        pose proof (Rabs_triang (g x) (- q (ucos M x))) as k. rewrite Rabs_Ropp in k.
        pose proof (gB x). pose proof (qB x). cbn in k |- *. linarith.
      - rewrite (rind_out A x n).
        assert (xN : Rabs x ≤ N).
        { destruct (Rle_lt_dec (Rabs x) N) as [l | l]; [exact l | destruct (n l)]. }
        destruct (Rabs_le_bounds _ _ xN) as [lo hi].
        pose proof Rlt_0_1. assert (hx : cos_interval M x) by (split; cbn; linarith).
        pose proof (hq x hx) as k.
        rewrite Rabs_minus_sym in k.
        assert (z : (2 * B + eps) * 0 = 0) by ring_paths. rewrite z. cbn. linarith. }
    rewrite (expectation_plus Q (fun _ => eps) (fun x => (2 * B + eps) * rind A x)),
      expectation_const, expectation_scal, (expectation_rind Q A mA).
    2-4: exact _.
    apply Rle_refl.
  Qed.

End Tails.

(** * 2. Equal expectations *)

Section Uniqueness.

  Context `{Univalence} `{ExcludedMiddle} (Q1 Q2 : (R -> HProp) -> R)
    `{!IsProbabilityMeasure Q1} `{!IsProbabilityMeasure Q2}
    (hphi : forall t, char_fn Q1 t = char_fn Q2 t).

  (** For every [ε > 0], [|E₁ g - E₂ g| ≤ 2 ε + 2 (2 B + ε) ε]. *)
  Lemma char_fn_compact_near (g : R -> R) (cg : forall y, continuity_pt g y) (L : R)
    (gz : forall x, L < Rabs x -> g x = 0) (B : R) (B0 : 0 ≤ B) (gB : forall x, Rabs (g x) ≤ B)
    (eps : R) (he : 0 < eps)
    : merely (Rabs (expectation Q1 g - expectation Q2 g)
              ≤ eps + eps + (2 * B + eps) * eps + (2 * B + eps) * eps).
  Proof.
    pose proof (tail_small Q1 eps he) as t1. pose proof (tail_small Q2 eps he) as t2.
    strip_truncations. destruct t1 as [M1 [M10 h1]], t2 as [M2 [M20 h2]].
    set (M := Rabs L + M1 + M2).
    assert (M0 : 0 ≤ M) by (pose proof (Rabs_pos L); unfold M; linarith).
    refine (Trunc_functor (-1) _ (approx_poly_cos M M0 g cg eps he)). intros [q [pq hq]].
    pose proof (Rabs_pos L).
    assert (n1 : M1 ≤ M) by (unfold M; linarith). assert (n2 : M2 ≤ M) by (unfold M; linarith).
    pose proof (expectation_near_poly Q1 g cg B gB M M1 M10 n1 eps he q pq hq) as k1.
    pose proof (expectation_near_poly Q2 g cg B gB M M2 M20 n2 eps he q pq hq) as k2.
    pose proof (char_fn_eq_polyfun_cos Q1 Q2 hphi q pq (ucos_scale M) (ucos_scale M * (M + 1)))
      as e.
    change (expectation Q1 (fun x => q (ucos M x)) = expectation Q2 (fun x => q (ucos M x))) in e.
    rewrite e in k1. rewrite Rabs_minus_sym in k2.
    pose proof (Rabs_triang (expectation Q1 g - expectation Q2 (fun x => q (ucos M x)))
                  (expectation Q2 (fun x => q (ucos M x)) - expectation Q2 g)) as k.
    assert (r : expectation Q1 g - expectation Q2 (fun x => q (ucos M x))
                + (expectation Q2 (fun x => q (ucos M x)) - expectation Q2 g)
                = expectation Q1 g - expectation Q2 g) by ring_paths.
    rewrite r in k.
    assert (c : 0 ≤ 2 * B + eps) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ c (Rlt_le_incl _ _ h1)).
    pose proof (Rmult_le_compat_l _ _ _ c (Rlt_le_incl _ _ h2)).
    linarith.
  Qed.

  (** Equal characteristic functions give equal expectations of every
      continuous [g] vanishing outside [[-L, L]]. *)
  Theorem char_fn_eq_compact (g : R -> R) (cg : forall y, continuity_pt g y) (L : R)
    (gz : forall x, L < Rabs x -> g x = 0)
    : expectation Q1 g = expectation Q2 g.
  Proof.
    refine (Trunc_rec _ (compact_support_bounded g cg L gz)). intros [B [B0 gB]].
    set (d := expectation Q1 g - expectation Q2 g).
    assert (small : forall delta, 0 < delta -> Rabs d < delta).
    { intros delta hd.
      set (C := 4 * B + 4).
      assert (C0 : 0 < C) by (pose proof Rlt_0_1; unfold C; linarith).
      set (eps := delta / (C + delta)).
      assert (hc : 0 < C + delta) by linarith.
      assert (he : 0 < eps) by exact (Rdiv_pos _ _ hd hc).
      assert (ee : eps * (C + delta) = delta)
        by (unfold eps; field_paths; exact (Rlt_Req_neq' _ hc)).
      assert (e1 : eps ≤ 1).
      { apply (Rmult_le_reg_l delta); [exact hd|].
        pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ he) (Rlt_le_incl _ _ C0)).
        assert (r : delta * 1 = delta) by ring_paths. rewrite r. linarith. }
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ he) e1) as e2.
      pose proof (Rmult_lt_0_compat _ _ hd he) as e3.
      refine (Trunc_rec _ (char_fn_compact_near g cg L gz B B0 gB eps he)). intro k.
      assert (r : eps * 1 = eps) by ring_paths. rewrite r in e2.
      unfold C in ee. unfold d. linarith. }
    pose proof (Rle_0_epsilon _ small) as k.
    pose proof (Rabs_eq_0 _ (Rle_antisym _ _ k (Rabs_pos _))) as z.
    unfold d in z. linarith.
  Qed.

End Uniqueness.
