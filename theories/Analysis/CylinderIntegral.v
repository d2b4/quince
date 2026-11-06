(** Integrals over the unit segment of a cylinder. For an open [U ⊆ Rⁿ], the
    cylinder [U × R] is open in [Rⁿ⁺¹] ([cyl_over], [isopenvec_cyl_over]), and
    a continuous [c] on it has an integral [K x = ∫₀¹ c (x, t) dt] for each [x]
    in [U] ([cyl_integrable]), and [K] is continuous on [U]
    ([cylinder_integral_continuous]).

    Original, as Analysis/RadialIntegral and RadialContinuity, whose parameter
    enters along a ray; for Sjamaar's cylinder operator, *Manifolds and
    Differential Forms*, revised edition (2017), p. 128, which integrates a
    coefficient over the unit interval.

    Contents:
    1. The cylinder
    2. Continuity of the integral

    Layer: Analysis.
    Dependencies: RadialContinuity, Sequences, Continuity, Derivatives, ChainRule, Integral,
    IntegralLinear, IntegralRel, IntegralContinuous, ParamContinuity,
    ParamDerivative, ParamCover, JointContinuity, JointContinuityVec,
    FrechetDerivative, ContinuityVec, OpenVec, OpenSubsets, PartialIncrement; LinearAlgebra
    DotProduct, EuclideanNorm; Algebra Module, FreeModule; Numbers Linarith; Reals
    Axioms, Derived, Ring, Order, Inequalities, Abs, AbsTriangle, Dist, MinMax;
    Hierarchy FinSets, FinSnoc, Operations, Notations; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sequences Continuity Derivatives ChainRule Integral IntegralLinear
  IntegralRel IntegralContinuous ParamContinuity ParamDerivative ParamCover JointContinuity
  JointContinuityVec FrechetDerivative ContinuityVec OpenVec OpenSubsets PartialIncrement
  RadialContinuity.

Local Open Scope hierarchy_scope.

(** * 1. The cylinder *)

(** The point [(x, t)] of [Rⁿ⁺¹]. *)
Definition cyl_point {n : nat} (x : fvec (R := R) n) (t : R) : fvec (R := R) n.+1
  := fin_snoc x t.

Definition cyl_over {n : nat} (U : fvec (R := R) n -> HProp) : fvec (R := R) n.+1 -> HProp
  := fun z => U (fun q => z (inl q)).

Example cyl_point_last {n : nat} (x : fvec (R := R) n) (t : R) : cyl_point x t (inr tt) = t
  := idpath.

Example cyl_over_point {n : nat} (U : fvec (R := R) n -> HProp) (x : fvec (R := R) n) (t : R)
  : cyl_over U (cyl_point x t) = U x
  := idpath.

Section Basis.

  Context `{Funext} {n : nat}.

  Lemma fbasis_cyl_inl (j : Fin n) : fbasis n.+1 (inl j) = cyl_point (fbasis n j) 0.
  Proof.
    apply path_forall; intros [l | []].
    - exact (kronecker_inl_inl l j).
    - exact (kronecker_inr_inl j).
  Qed.

  Lemma fbasis_cyl_last : fbasis n.+1 (inr tt) = cyl_point 0 1.
  Proof.
    apply path_forall; intros [l | []].
    - exact (kronecker_inl_inr l).
    - exact (kronecker_refl n.+1 (inr tt)).
  Qed.

  Lemma isopenvec_cyl_over (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    : IsOpenVec (cyl_over U).
  Proof.
    intros z uz. refine (Trunc_functor (-1) _ (oU _ uz)). intros [r [pr hr]].
    refine (r; (pr, fun h hh => _)).
    refine (hr (fun q => h (inl q)) _).
    pose proof (Rle_0_sqr (h (inr tt))) as a.
    change (dot (fun q => h (inl q)) (fun q => h (inl q)) + h (inr tt) * h (inr tt) < r) in hh.
    linarith.
  Qed.

  Lemma cyl_point_plus (x k : fvec (R := R) n) (t s : R)
    : cyl_point (x + k) (t + s) = cyl_point x t + cyl_point k s.
  Proof. apply path_forall; intros [l | []]; reflexivity. Qed.

End Basis.

Section Cylinder.

  Context `{ExcludedMiddle} `{Funext} {n : nat} (U : fvec (R := R) n -> HProp).

  Lemma continuity_pt_cyl_point (x : fvec (R := R) n) (i : Fin n.+1) (t0 : R)
    : continuity_pt (fun t => cyl_point x t i) t0.
  Proof.
    destruct i as [l | []].
    - exact (continuity_pt_const _ t0).
    - exact (continuity_pt_id t0).
  Qed.

  Lemma cyl_integrable (c : fvec (R := R) n.+1 -> R)
    (cc : forall z, cyl_over U z -> continuous_at_vec (fun y (_ : Fin 1) => c y) z)
    (x : fvec (R := R) n) (ux : U x)
    : Riemann_integrable (fun t => c (cyl_point x t)) 0 1.
  Proof.
    refine (continuity_implies_RiemannInt _ 0 1 _ (fun t _ _ => _)); [linarith |].
    exact (continuity_pt_compose_vec c (cyl_point x) t
             (fun i => continuity_pt_cyl_point x i t) (cc _ ux)).
  Qed.

  (** * 2. Continuity of the integral *)

  (** For [c] continuous on the cylinder, one radius serves the whole segment
      over [x]. *)
  Lemma cyl_uniform (c : fvec (R := R) n.+1 -> R)
    (cc : forall z, cyl_over U z -> continuous_at_vec (fun y (_ : Fin 1) => c y) z)
    (x : fvec (R := R) n) (ux : U x) (e : R) (he : 0 < e)
    : merely {d : R & prod (0 < d) (forall k t, dot k k < d -> 0 ≤ t -> t ≤ 1
        -> Rdist (c (cyl_point (x + k) t)) (c (cyl_point x t)) < e)}.
  Proof.
    set (G := fun t1 d => forall k t, dot k k < d -> 0 ≤ t -> t ≤ 1 -> Rdist t t1 < d
                -> Rdist (c (cyl_point (x + k) t)) (c (cyl_point x t)) < e).
    assert (Gmono : forall t1 d d', 0 < d' -> d' ≤ d -> G t1 d -> G t1 d').
    { intros t1 d d' _ le g k t hk h0 h1 ht.
      exact (g k t (Rlt_le_trans _ _ _ hk le) h0 h1 (Rlt_le_trans _ _ _ ht le)). }
    assert (h01 : (0 : R) ≤ 1) by linarith.
    refine (Trunc_functor (-1) _ (tube_cover G Gmono 0 1 h01 _)).
    - intros [d [pd hd]]. exists d. refine (pd, fun k t hk h0 h1 => hd t h0 h1 k t hk h0 h1 _).
      exact (Rlt_rewrite_l (Rdist_eq t)^ pd).
    - intros t1 h0 h1.
      set (q := cyl_point x t1).
      refine (Trunc_functor (-1) _ (continuous_at_vec_dist c q (cc q ux) (e / 2) (Rhalf_pos _ he))).
      intros [eta [peta heta]].
      (** [|k|² + |t - t₁|² < η] when [|k|²] and [|t - t₁|] are below [d]. *)
      assert (pe2 : 0 < eta / 2) by exact (Rhalf_pos _ peta).
      set (d := Rmin 1 (eta / 2)).
      assert (pd : 0 < d) by exact (Rmin_pos _ _ Rlt_0_1 pe2).
      pose proof (Rmin_l 1 (eta / 2)) as d1. pose proof (Rmin_r 1 (eta / 2)) as d2.
      change (Rmin 1 (eta / 2)) with d in d1, d2.
      assert (near : forall k t, dot k k < d -> Rdist t t1 < d
                     -> Rdist (c (cyl_point (x + k) t)) (c q) < e / 2).
      { intros k t hk ht.
        assert (es : t = t1 + (t - t1)) by ring_paths.
        rewrite es, cyl_point_plus. apply heta.
        change (dot k k + (t - t1) * (t - t1) < eta).
        unfold Rdist in ht.
        pose proof (Rabs_pos (t - t1)) as a0.
        pose proof (Rle_abs ((t - t1) * (t - t1))) as a1. rewrite Rabs_mult in a1.
        assert (a2 : Rabs (t - t1) * Rabs (t - t1) ≤ 1 * Rabs (t - t1))
          by (apply Rmult_le_compat_r; [exact a0 | linarith]).
        assert (a3 : 1 * Rabs (t - t1) = Rabs (t - t1)) by ring_paths.
        pose proof (Rhalf_sum eta) as a4.
        linarith. }
      assert (x00 : x + 0 = x)
        by (apply path_forall; intro i; change (x i + 0 = x i); ring_paths).
      assert (dk0 : dot (0 : fvec (R := R) n) 0 < d) by (rewrite dot_zero_l; exact pd).
      refine (d / 2; (Rhalf_pos _ pd, (d / 2; (Rhalf_pos _ pd, _)))).
      intros t1' ht1' k t hk k0 k1 ht.
      assert (htt : Rdist t t1 < d) by exact (Rdist_halves t t1' t1 d ht ht1').
      pose proof (near k t (Rlt_trans _ _ _ hk (Rhalf_lt_self _ pd)) htt) as a.
      pose proof (near 0 t dk0 htt) as b. rewrite x00 in b.
      exact (Rdist_halves _ (c q) _ e a (Rlt_rewrite_l (Rdist_sym _ _) b)).
  Qed.

  Theorem cylinder_integral_continuous (oU : IsOpenVec U) (c : fvec (R := R) n.+1 -> R)
    (cc : forall z, cyl_over U z -> continuous_at_vec (fun y (_ : Fin 1) => c y) z)
    (Kc : fvec (R := R) n -> R)
    (hK : forall y, U y -> is_integral (fun t => c (cyl_point y t)) 0 1 (Kc y))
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
    refine (Trunc_functor (-1) _ (cyl_uniform c cc x ux e pe)). intros [d [pd hd]].
    exists (Rmin r d). refine (Rmin_pos _ _ pr pd, fun k hk => _).
    assert (uk : U (x + k)) by exact (hr k (Rlt_le_trans _ _ _ hk (Rmin_l r d))).
    pose proof (cyl_integrable c cc _ uk) as p1.
    pose proof (cyl_integrable c cc _ ux) as p0.
    change (dot (fun _ : Fin 1 => Kc (x + k) - Kc x) (fun _ => Kc (x + k) - Kc x) < eps).
    rewrite dot_fin1.
    rewrite <- (RiemannInt_unique _ 0 1 _ p1 (hK _ uk)), <- (RiemannInt_unique _ 0 1 _ p0 (hK _ ux)).
    rewrite <- (RiemannInt_minus _ _ 0 1 p1 p0 (Riemann_integrable_minus _ _ 0 1 p1 p0)).
    set (D := RiemannInt _ 0 1 _).
    assert (bD : Rabs D ≤ e).
    { refine (Rle_rewrite_r _ (RiemannInt_abs_bound _ 0 1 e _ _)); [ring_paths |].
      intros t h0 h1.
      pose proof (hd k t (Rlt_le_trans _ _ _ hk (Rmin_r r d)) h0 h1) as a. unfold Rdist in a.
      exact (Rlt_le_incl _ _ a). }
    pose proof (Rabs_pos D) as pD.
    pose proof (Rle_abs (D * D)) as a. rewrite Rabs_mult in a.
    pose proof (Rmult_le_compat_l (Rabs D) _ _ pD bD) as b.
    pose proof (Rmult_le_compat_r e _ _ (Rlt_le_incl _ _ pe) bD) as c'.
    linarith.
  Qed.

End Cylinder.
