(** The continuity of a radial integral in its point. For an open
    [U ⊆ R]ⁿ star-shaped about [x₀] and [c] continuous on [U], the
    radial integral [x ↦ ∫₀¹ tᵐ c (x₀ + t (x - x₀)) dt] of
    Analysis/RadialIntegral is continuous at each point of [U]
    ([radial_integral_continuous]). ParamContinuity's
    [param_continuity] has a real parameter; here the parameter is a
    point of [R]ⁿ.

    The proof: moving [x] by [k] and the time from [t₁] to [t] moves
    the point [x₀ + t₁ (x - x₀)] by [t k + (t - t₁) (x - x₀)], whose
    square norm is at most [2 |k|² + 2 |t - t₁| |x - x₀|²] for [t] and
    [t₁] in [[0, 1]] ([radial_shift_bound]). Continuity of [c] at each
    point of the segment and the tube lemma ParamCover's [tube_cover]
    give one radius for the whole segment ([radial_uniform]), and the
    integrand then moves by at most [ε].

    Original, as Michor, *Topics in Differential Geometry* (2008),
    author's PDF, 1.7, p. 6, uses it for the functions [hᵢ].

    Contents:
    1. The moved segment
    2. Closeness along the whole segment
    3. Continuity of the radial integral

    Layer: Analysis.
    Dependencies: RadialIntegral, ParamCover, ParamContinuity, Integral,
    IntegralLinear, IntegralRel, ContinuityVec, FrechetDerivative,
    VectorBounds, ProductDivergent, OpenVec, Sequences; LinearAlgebra
    DotProduct, EuclideanNorm; Algebra Module, FreeModule; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    AbsTriangle, Dist, MinMax, Pow; Hierarchy FinSets, Operations,
    Notations; HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist MinMax
  Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sequences Integral IntegralLinear IntegralRel ParamCover
  ParamContinuity FrechetDerivative ContinuityVec VectorBounds ProductDivergent OpenVec
  RadialIntegral.

Local Open Scope hierarchy_scope.

(** * 1. The moved segment *)

Section Shift.

  Context `{Funext} {n : nat}.

  Lemma radial_point_shift (x0 x k : fvec (R := R) n) (t t1 : R)
    : radial_point x0 (x + k) t
      = radial_point x0 x t1 + (scalar t k + scalar (t - t1) (x - x0)).
  Proof.
    apply path_forall; intro i.
    change (x0 i + t * ((x i + k i) - x0 i)
            = (x0 i + t1 * (x i - x0 i)) + (t * k i + (t - t1) * (x i - x0 i))).
    ring_paths.
  Qed.

  Example radial_point_shift_zero (x0 x : fvec (R := R) n) (t : R)
    : radial_point x0 (x + 0) t = radial_point x0 x t + (scalar t 0 + scalar (t - t) (x - x0))
    := radial_point_shift x0 x 0 t t.

  Lemma radial_shift_bound (x0 x k : fvec (R := R) n) (t t1 : R) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (k0 : 0 ≤ t1) (k1 : t1 ≤ 1)
    : dot (scalar t k + scalar (t - t1) (x - x0)) (scalar t k + scalar (t - t1) (x - x0))
      ≤ 2 * dot k k + 2 * (Rdist t t1 * dot (x - x0) (x - x0)).
  Proof.
    pose proof (dot_plus_le (scalar t k) (scalar (t - t1) (x - x0))) as e.
    rewrite !dot_scalar_l, !dot_scalar_r in e.
    pose proof (dot_self_nonneg k) as pk. pose proof (dot_self_nonneg (x - x0)) as pw.
    assert (tt : t * t ≤ 1).
    { pose proof (Rmult_le_compat_l t t 1 h0 h1). linarith. }
    assert (tk : t * (t * dot k k) ≤ dot k k).
    { pose proof (Rmult_le_compat_r (dot k k) (t * t) 1 pk tt) as a.
      refine (Rle_rewrite_l _ (Rle_rewrite_r _ a)); ring_paths. }
    assert (ds : Rdist t t1 ≤ 1) by (unfold Rdist; apply Rabs_le; linarith).
    assert (ss : (t - t1) * (t - t1) ≤ Rdist t t1).
    { pose proof (Rabs_pos (t - t1)) as a0.
      pose proof (Rmult_le_compat_l (Rdist t t1) _ 1 a0 ds) as a.
      unfold Rdist in a |- *. rewrite <- Rabs_mult in a.
      pose proof (Rle_abs ((t - t1) * (t - t1))) as b.
      refine (Rle_trans _ _ _ b (Rle_rewrite_r _ a)). ring_paths. }
    assert (sw : (t - t1) * ((t - t1) * dot (x - x0) (x - x0))
                 ≤ Rdist t t1 * dot (x - x0) (x - x0)).
    { pose proof (Rmult_le_compat_r _ _ _ pw ss) as a.
      refine (Rle_rewrite_l _ a); ring_paths. }
    linarith.
  Qed.

End Shift.

(** * 2. Closeness along the whole segment *)

Section Radial.

  Context `{ExcludedMiddle} `{Funext} {n : nat} (U : fvec (R := R) n -> HProp)
    (x0 : fvec (R := R) n) (sU : IsStarShaped U x0).

  (** Continuity at a point, as a bound on distances. *)
  Lemma continuous_at_vec_dist (c : fvec (R := R) n -> R) (q : fvec (R := R) n)
    (cq : continuous_at_vec (fun z (_ : Fin 1) => c z) q) (e : R) (he : 0 < e)
    : merely {d : R & prod (0 < d) (forall v, dot v v < d -> Rdist (c (q + v)) (c q) < e)}.
  Proof.
    refine (Trunc_functor (-1) _ (cq (e * e) (Rmult_lt_0_compat _ _ he he))).
    intros [d [pd hd]]. exists d. refine (pd, fun v hv => _).
    pose proof (hd v hv) as a.
    change (dot (fun _ : Fin 1 => c (q + v) - c q) (fun _ => c (q + v) - c q) < e * e) in a.
    rewrite dot_fin1 in a. exact (abs_lt_of_sqr_lt _ _ he a).
  Qed.

  (** For [c] continuous on [U], one radius serves the whole segment
      from [x₀] to [x]. *)
  Lemma radial_uniform (c : fvec (R := R) n -> R)
    (cc : forall y, U y -> continuous_at_vec (fun z (_ : Fin 1) => c z) y)
    (x : fvec (R := R) n) (ux : U x) (e : R) (he : 0 < e)
    : merely {d : R & prod (0 < d) (forall k t, dot k k < d -> 0 ≤ t -> t ≤ 1
        -> Rdist (c (radial_point x0 (x + k) t)) (c (radial_point x0 x t)) < e)}.
  Proof.
    set (W := dot (x - x0) (x - x0)).
    pose proof (dot_self_nonneg (x - x0)) as pW. change (0 ≤ W) in pW.
    set (G := fun t1 d => forall k t, dot k k < d -> 0 ≤ t -> t ≤ 1 -> Rdist t t1 < d
                -> Rdist (c (radial_point x0 (x + k) t)) (c (radial_point x0 x t)) < e).
    assert (Gmono : forall t1 d d', 0 < d' -> d' ≤ d -> G t1 d -> G t1 d').
    { intros t1 d d' _ le g k t hk h0 h1 ht.
      exact (g k t (Rlt_le_trans _ _ _ hk le) h0 h1 (Rlt_le_trans _ _ _ ht le)). }
    assert (h01 : (0 : R) ≤ 1) by linarith.
    refine (Trunc_functor (-1) _ (tube_cover G Gmono 0 1 h01 _)).
    - intros [d [pd hd]]. exists d. refine (pd, fun k t hk h0 h1 => hd t h0 h1 k t hk h0 h1 _).
      exact (Rlt_rewrite_l (Rdist_eq t)^ pd).
    - intros t1 h0 h1.
      set (q := radial_point x0 x t1).
      refine (Trunc_functor (-1) _ (continuous_at_vec_dist c q (cc q (snd sU x ux t1 h0 h1))
                                     (e / 2) (Rhalf_pos _ he))).
      intros [eta [peta heta]].
      (** [2 |k|² + 2 |t - t₁| W < η] when [|k|²] and [|t - t₁|] are below [d]. *)
      assert (pd2 : 0 < 2 * (1 + W)) by linarith.
      set (d := eta / (2 * (1 + W))).
      assert (pd : 0 < d) by exact (Rdiv_pos _ _ peta pd2).
      assert (ed : 2 * d + 2 * (d * W) = eta)
        by (unfold d; field_paths; split; apply Rlt_Req_neq';
            change (0 < 1 + W) || change (0 < 1 + 1); linarith).
      assert (near : forall k t, dot k k < d -> 0 ≤ t -> t ≤ 1 -> Rdist t t1 < d
                     -> Rdist (c (radial_point x0 (x + k) t)) (c q) < e / 2).
      { intros k t hk k0 k1 ht. rewrite (radial_point_shift x0 x k t t1).
        apply heta.
        pose proof (radial_shift_bound x0 x k t t1 k0 k1 h0 h1) as b.
        pose proof (Rmult_le_compat_r W _ _ pW (Rlt_le_incl _ _ ht)) as a.
        change (dot (x - x0) (x - x0)) with W in b. linarith. }
      assert (x00 : x + 0 = x)
        by (apply path_forall; intro i; change (x i + 0 = x i); ring_paths).
      assert (dk0 : dot (0 : fvec (R := R) n) 0 < d) by (rewrite dot_zero_l; exact pd).
      refine (d / 2; (Rhalf_pos _ pd, (d / 2; (Rhalf_pos _ pd, _)))).
      intros t1' ht1' k t hk k0 k1 ht.
      assert (htt : Rdist t t1 < d) by exact (Rdist_halves t t1' t1 d ht ht1').
      pose proof (near k t (Rlt_trans _ _ _ hk (Rhalf_lt_self _ pd)) k0 k1 htt) as a.
      pose proof (near 0 t dk0 k0 k1 htt) as b. rewrite x00 in b.
      exact (Rdist_halves _ (c q) _ e a (Rlt_rewrite_l (Rdist_sym _ _) b)).
  Qed.

  (** * 3. Continuity of the radial integral *)

  Theorem radial_integral_continuous (oU : IsOpenVec U) (c : fvec (R := R) n -> R)
    (cc : forall y, U y -> continuous_at_vec (fun z (_ : Fin 1) => c z) y) (m : nat)
    (Kc : fvec (R := R) n -> R)
    (hK : forall y, U y -> is_integral (fun t => pow t m * c (radial_point x0 y t)) 0 1 (Kc y))
    (x : fvec (R := R) n) (ux : U x)
    : continuous_at_vec (fun z (_ : Fin 1) => Kc z) x.
  Proof.
    intros eps peps.
    pose proof (Rmin_pos _ _ Rlt_0_1 peps) as pm.
    set (e := Rmin 1 eps / 2).
    assert (pe : 0 < e) by exact (Rhalf_pos _ pm).
    assert (ee : e * e < eps).
    { pose proof (Rmin_l 1 eps). pose proof (Rmin_r 1 eps). pose proof (Rhalf_lt_self _ pm).
      pose proof (Rmult_le_compat_l e e 1 (Rlt_le_incl _ _ pe) ltac:(unfold e; linarith)) as a.
      assert (e < eps) by (unfold e; linarith). linarith. }
    refine (Trunc_rec _ (oU x ux)). intros [r [pr hr]].
    refine (Trunc_functor (-1) _ (radial_uniform c cc x ux e pe)). intros [d [pd hd]].
    exists (Rmin r d). refine (Rmin_pos _ _ pr pd, fun k hk => _).
    assert (uk : U (x + k)) by exact (hr k (Rlt_le_trans _ _ _ hk (Rmin_l r d))).
    pose proof (radial_integrable U x0 sU c m cc _ uk) as p1.
    pose proof (radial_integrable U x0 sU c m cc _ ux) as p0.
    change (dot (fun _ : Fin 1 => Kc (x + k) - Kc x) (fun _ => Kc (x + k) - Kc x) < eps).
    rewrite dot_fin1.
    rewrite <- (RiemannInt_unique _ 0 1 _ p1 (hK _ uk)), <- (RiemannInt_unique _ 0 1 _ p0 (hK _ ux)).
    rewrite <- (RiemannInt_minus _ _ 0 1 p1 p0 (Riemann_integrable_minus _ _ 0 1 p1 p0)).
    set (D := RiemannInt _ 0 1 _).
    assert (bD : Rabs D ≤ e).
    { refine (Rle_rewrite_r _ (RiemannInt_abs_bound _ 0 1 e _ _)); [ring_paths |].
      intros t h0 h1.
      pose proof (hd k t (Rlt_le_trans _ _ _ hk (Rmin_r r d)) h0 h1) as a. unfold Rdist in a.
      set (a1 := c (radial_point x0 (x + k) t)) in *. set (a0 := c (radial_point x0 x t)) in *.
      assert (et : pow t m * a1 - pow t m * a0 = pow t m * (a1 - a0)) by ring_paths.
      cbn beta. rewrite et, Rabs_mult, (Rabs_pos_eq _ (pow_le t m h0)).
      pose proof (pow_le_one t m h0 h1) as p. pose proof (Rabs_pos (a1 - a0)) as q.
      pose proof (Rmult_le_compat_r _ _ _ q p) as b. linarith. }
    pose proof (Rabs_pos D) as pD.
    pose proof (Rle_abs (D * D)) as a. rewrite Rabs_mult in a.
    pose proof (Rmult_le_compat_l (Rabs D) _ _ pD bD) as b.
    pose proof (Rmult_le_compat_r e _ _ (Rlt_le_incl _ _ pe) bD) as c'.
    linarith.
  Qed.

End Radial.
