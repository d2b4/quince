(** Well-posedness of the periodic heat problem for [L²] data. For [f ∈ L²] on the circle,
    with Fourier coefficients [a n], the series solution [u = Σ a n exp (−ν² t) trig n] is
    a classical solution on [t > 0]: it is [2π]-periodic in [x], has the partial
    derivatives [u_x], [u_xx], [u_t] with [u_t = u_xx], and [u] and [u_t] are jointly
    continuous. It attains [f] in [L²] as [t → 0⁺]. And any solution of that class on
    [0 < t < T] attaining [f] in [L²] equals it there: the difference of the two is a
    solution of the class whose energy [∫ (v − u)² = ‖v (s, ·) − u (s, ·)‖₂²] tends to
    [0], since [‖v (s, ·) − u (s, ·)‖₂ ≤ ‖v (s, ·) − f‖₂ + ‖f − u (s, ·)‖₂], so it is [0]
    by [heat_unique].

    Original, following J. K. Hunter and B. Nachtergaele, Applied Analysis (2001),
    section 7.3: the solution (7.20), p. 162, written there with [e^{inx}] where this
    file has the real system [trig n]; the smoothing property, p. 163, that
    [u (·, t)] has continuous partial derivatives of all orders for [t > 0]; property
    (c), p. 163, [T (t) f → f] as [t → 0⁺] in [L²]; and the energy identity, p. 161.
    The source states no well-posedness theorem: the combination, the class of
    solutions (the partial derivatives named here, not those of all orders) and the
    uniqueness statement are this file's.

    Contents:
    1. Existence
    2. Uniqueness
    3. Well-posedness

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import ParamContinuity.
From Quince.Analysis Require Import JointContinuity.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import Integrable.
From Quince.Measure Require Import LpIntegrable.
From Quince.Measure Require Import Minkowski.
From Quince.Measure Require Import L2Inner.
From Quince.Fourier Require Import CircleMeasure.
From Quince.Fourier Require Import TrigSystem.
From Quince.Fourier Require Import RiemannLebesgue.
From Quince.Fourier Require Import Periodic.
From Quince.PDE Require Import HeatSolution.
From Quince.PDE Require Import HeatContinuity.
From Quince.PDE Require Import HeatCoefficients.
From Quince.PDE Require Import HeatInitial.
From Quince.PDE Require Import HeatEnergy.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section WellPosed.
  Context `{HasTrChoice 0 nat} `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) `{!IsLp circle_measure 2 f}.

  (** * 1. Existence *)

  (** The series solution is a classical solution on [t > 0]. *)
  Theorem heat_sol_classical (t x : R) (ht : 0 < t)
    : periodic (heat_sol (fourier_coef f) t)
      * derivable_pt_lim (heat_sol (fourier_coef f) t) x (heat_sol_x (fourier_coef f) t x)
      * derivable_pt_lim (heat_sol_x (fourier_coef f) t) x (heat_sol_xx (fourier_coef f) t x)
      * derivable_pt_lim (fun s => heat_sol (fourier_coef f) s x) t
          (heat_sol_t (fourier_coef f) t x)
      * (heat_sol_t (fourier_coef f) t x = heat_sol_xx (fourier_coef f) t x)
      * cont2_at (heat_sol (fourier_coef f)) t x
      * cont2_at (heat_sol_t (fourier_coef f)) t x.
  Proof.
    pose proof (fourier_coef_bounded f) as hB.
    exact (heat_sol_periodic (fourier_coef f) t, heat_sol_deriv_x (fourier_coef f) _ hB t x ht,
           heat_sol_deriv_xx (fourier_coef f) _ hB t x ht,
           heat_sol_deriv_t (fourier_coef f) _ hB t x ht,
           heat_sol_equation (fourier_coef f) t x, heat_sol_cont2 (fourier_coef f) _ hB t x ht,
           heat_sol_t_cont2 (fourier_coef f) _ hB t x ht).
  Qed.

  (** * 2. Uniqueness *)

  (** [‖v − u‖₂ ≤ ‖v − f‖₂ + ‖f − u‖₂] for continuous [v] and [u]. *)
  Lemma l2_dist_triangle (v w : R -> R) (cv : forall x, continuity_pt v x)
      (cw : forall x, continuity_pt w x)
    : lp_norm circle_measure 2 (fun x => v x - w x)
      ≤ lp_norm circle_measure 2 (fun x => f x - v x)
        + lp_norm circle_measure 2 (fun x => f x - w x).
  Proof.
    pose proof (islp_circle_continuous v cv).
    pose proof (islp_circle_continuous w cw).
    assert (h12 : 1 ≤ (2 : R)) by (pose proof Rlt_0_1; linarith).
    pose proof (islp_minus circle_measure 2 h12 v f).
    pose proof (islp_minus circle_measure 2 h12 f w).
    pose proof (minkowski circle_measure 2 h12 (fun x => v x - f x) (fun x => f x - w x)) as m.
    assert (e1 : (fun x => v x - f x + (f x - w x)) = (fun x => v x - w x))
      by (apply path_forall; intros x; cring_paths).
    assert (e2 : (fun x => - (f x - v x)) = (fun x => v x - f x))
      by (apply path_forall; intros x; cring_paths).
    rewrite e1 in m. rewrite <- e2, (lp_norm_opp circle_measure) in m. exact m.
  Qed.

  Section Unique.
    Context (T : R) (v vt vx vxx : R -> R -> R)
      (hper : forall t, 0 < t -> t < T -> periodic (v t))
      (hx : forall t x, 0 < t -> t < T -> derivable_pt_lim (v t) x (vx t x))
      (hxx : forall t x, 0 < t -> t < T -> derivable_pt_lim (vx t) x (vxx t x))
      (ht : forall t x, 0 < t -> t < T -> derivable_pt_lim (fun s => v s x) t (vt t x))
      (heq : forall t x, 0 < t -> t < T -> vt t x = vxx t x)
      (cv : forall t x, 0 < t -> t < T -> cont2_at v t x)
      (cvt : forall t x, 0 < t -> t < T -> cont2_at vt t x)
      (hf : forall eps : R, 0 < eps -> merely {d : R & prod (0 < d) (forall t, 0 < t -> t < d
              -> lp_norm circle_measure 2 (fun x => f x - v t x) < eps)}).

    (** A solution on [0 < t < T] attaining [f] in [L²] is the series solution. *)
    Theorem heat_periodic_unique (t x : R) (h1 : 0 < t) (h2 : t < T)
      : v t x = heat_sol (fourier_coef f) t x.
    Proof.
      pose proof (fourier_coef_bounded f) as hB.
      assert (hT : 0 < T) by linarith.
      assert (hw : v t x - heat_sol (fourier_coef f) t x = 0).
      2:{ refine ((_ : v t x = v t x - heat_sol (fourier_coef f) t x
                              + heat_sol (fourier_coef f) t x) @ _); [cring_paths |].
          rewrite hw. cring_paths. }
      refine (heat_unique T (fun s y => v s y - heat_sol (fourier_coef f) s y)
                (fun s y => vt s y - heat_sol_t (fourier_coef f) s y)
                (fun s y => vx s y - heat_sol_x (fourier_coef f) s y)
                (fun s y => vxx s y - heat_sol_xx (fourier_coef f) s y)
                _ _ _ _ _ _ _ _ t x h1 h2).
      - intros s h0 h3 y. cbn beta.
        rewrite (hper s h0 h3 y), (heat_sol_periodic (fourier_coef f) s y). reflexivity.
      - intros s y h0 h3.
        exact (derivable_pt_lim_minus _ _ _ _ _ (hx s y h0 h3)
                 (heat_sol_deriv_x (fourier_coef f) _ hB s y h0)).
      - intros s y h0 h3.
        exact (derivable_pt_lim_minus _ _ _ _ _ (hxx s y h0 h3)
                 (heat_sol_deriv_xx (fourier_coef f) _ hB s y h0)).
      - intros s y h0 h3.
        exact (derivable_pt_lim_minus _ _ _ _ _ (ht s y h0 h3)
                 (heat_sol_deriv_t (fourier_coef f) _ hB s y h0)).
      - intros s y h0 h3. cbn beta.
        rewrite (heq s y h0 h3), (heat_sol_equation (fourier_coef f) s y). reflexivity.
      - intros s y h0 h3.
        exact (cont2_plus _ _ _ _ (cv s y h0 h3)
                 (cont2_opp _ _ _ (heat_sol_cont2 (fourier_coef f) _ hB s y h0))).
      - intros s y h0 h3.
        exact (cont2_plus _ _ _ _ (cvt s y h0 h3)
                 (cont2_opp _ _ _ (heat_sol_t_cont2 (fourier_coef f) _ hB s y h0))).
      - intros eps he.
        set (m := Rmin 1 eps).
        assert (hm : 0 < m) by (apply Rmin_pos; [exact Rlt_0_1 | exact he]).
        assert (hm1 : m ≤ 1) by exact (Rmin_l _ _).
        assert (hme : m ≤ eps) by exact (Rmin_r _ _).
        assert (hq : 0 < m / 4) by (apply Rdiv_pos; [exact hm | pose proof Rlt_0_1; linarith]).
        pose proof (hf (m / 4) hq) as w1. pose proof (heat_sol_initial_l2 f (m / 4) hq) as w2.
        strip_truncations. destruct w1 as [d1 [hd1 H1]]. destruct w2 as [d2 [hd2 H2]].
        refine (tr (Rmin (Rmin d1 d2) T; (_, fun s p hs hsd => _))).
        { apply Rmin_pos; [apply Rmin_pos; assumption | exact hT]. }
        pose proof (Rmin_l (Rmin d1 d2) T). pose proof (Rmin_r (Rmin d1 d2) T).
        pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2).
        assert (s1 : s < d1) by linarith. assert (s2 : s < d2) by linarith.
        assert (s3 : s < T) by linarith.
        assert (cs : forall y, continuity_pt (v s) y)
          by (intros y; exact (derivable_continuous_pt _ _ _ (hx s y hs s3))).
        assert (cu : forall y, continuity_pt (heat_sol (fourier_coef f) s) y)
          by exact (continuity_pt_heat_sol (fourier_coef f) _ hB s hs).
        assert (cw : forall y, continuity_pt (fun z => v s z - heat_sol (fourier_coef f) s z) y)
          by (intros y; exact (continuity_pt_minus _ _ _ (cs y) (cu y))).
        pose proof (l2_dist_triangle (v s) (heat_sol (fourier_coef f) s) cs cu) as tri.
        pose proof (H1 s hs s1). pose proof (H2 s hs s2).
        pose proof (lp_norm_nonneg circle_measure 2
                      (fun z => v s z - heat_sol (fourier_coef f) s z)) as hN0.
        set (N := lp_norm circle_measure 2 (fun z => v s z - heat_sol (fourier_coef f) s z)) in *.
        (* [N² ≤ N m/2 < (m/2)² ≤ m/2 < ε] *)
        assert (hN : N < m / 2) by linarith.
        assert (h2' : 0 < m / 2) by (apply Rdiv_pos; [exact hm | pose proof Rlt_0_1; linarith]).
        pose proof (Rmult_le_compat_l _ _ _ hN0 (Rlt_le_incl _ _ hN)).
        pose proof (Rmult_lt_compat_r _ _ _ h2' hN).
        assert (k : m / 2 ≤ 1) by linarith.
        pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ h2') k).
        assert (m / 2 * 1 = m / 2) by cring_paths.
        rewrite <- (integral_circle_continuous _
                      (fun y => continuity_pt_mult _ _ _ (cw y) (cw y)) p).
        change (integral circle_measure (fun y => (fun z => v s z - heat_sol (fourier_coef f) s z) y
                  * (fun z => v s z - heat_sol (fourier_coef f) s z) y)) with
          (l2_inner circle_measure (fun z => v s z - heat_sol (fourier_coef f) s z)
             (fun z => v s z - heat_sol (fourier_coef f) s z)).
        refine (transport (fun y => y < eps) (lp_norm_square circle_measure _) _).
        fold N. linarith.
    Qed.
  End Unique.

  (** * 3. Well-posedness *)

  (** The series solution is a classical solution on [t > 0], it attains [f] in [L²] as
      [t → 0⁺], and on every [0 < t < T] it is the only classical solution that does. *)
  Theorem heat_periodic_wellposed
    : (forall t x, 0 < t ->
         periodic (heat_sol (fourier_coef f) t)
         * derivable_pt_lim (heat_sol (fourier_coef f) t) x (heat_sol_x (fourier_coef f) t x)
         * derivable_pt_lim (heat_sol_x (fourier_coef f) t) x (heat_sol_xx (fourier_coef f) t x)
         * derivable_pt_lim (fun s => heat_sol (fourier_coef f) s x) t
             (heat_sol_t (fourier_coef f) t x)
         * (heat_sol_t (fourier_coef f) t x = heat_sol_xx (fourier_coef f) t x)
         * cont2_at (heat_sol (fourier_coef f)) t x
         * cont2_at (heat_sol_t (fourier_coef f)) t x)
      * (forall eps : R, 0 < eps -> merely {d : R & prod (0 < d) (forall t, 0 < t -> t < d
           -> lp_norm circle_measure 2 (fun x => f x - heat_sol (fourier_coef f) t x) < eps)})
      * (forall (T : R) (v vt vx vxx : R -> R -> R),
           (forall t, 0 < t -> t < T -> periodic (v t))
           -> (forall t x, 0 < t -> t < T -> derivable_pt_lim (v t) x (vx t x))
           -> (forall t x, 0 < t -> t < T -> derivable_pt_lim (vx t) x (vxx t x))
           -> (forall t x, 0 < t -> t < T -> derivable_pt_lim (fun s => v s x) t (vt t x))
           -> (forall t x, 0 < t -> t < T -> vt t x = vxx t x)
           -> (forall t x, 0 < t -> t < T -> cont2_at v t x)
           -> (forall t x, 0 < t -> t < T -> cont2_at vt t x)
           -> (forall eps : R, 0 < eps -> merely {d : R & prod (0 < d) (forall t, 0 < t
                 -> t < d -> lp_norm circle_measure 2 (fun x => f x - v t x) < eps)})
           -> forall t x, 0 < t -> t < T -> v t x = heat_sol (fourier_coef f) t x).
  Proof.
    exact (heat_sol_classical, heat_sol_initial_l2 f, heat_periodic_unique).
  Qed.
End WellPosed.
