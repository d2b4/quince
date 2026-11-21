(** The energy of a periodic solution of the heat equation, and uniqueness. Let [u] be
    a solution of [u_t = u_xx] on [0 < t < T], [2π]-periodic in [x], whose partial
    derivatives [u_x], [u_xx], [u_t] exist there, with [u] and [u_t] jointly continuous.
    Its energy [E (t) = ∫_{−π}^{π} u (t, x)² dx] has derivative
    [∫ 2 u u_t = 2 ∫ u u_xx = −2 ∫ u_x²]: differentiate under the integral sign, replace
    [u_t] by [u_xx], and integrate by parts, the boundary term [u u_x] vanishing because
    [u] and [u_x] are periodic. So [E] is non-increasing on [(0, T)]. If [E (s) → 0] as
    [s → 0⁺], then [E (t) = 0], so [u (t, ·)] vanishes on [[−π, π]], and everywhere by
    periodicity: a solution is determined by its data in this sense.

    [param_derivative] differentiates [t ↦ ∫ f (t, x) dx] for an [f] integrable in [x] at
    every real [t], while [u] lives on [0 < t < T]; the energy is therefore taken along
    [clamp a b t] for [0 < a < b < T], which equals [t] near any [t₀ ∈ (a, b)].

    Original, for the heat equation on the circle of J. K. Hunter and B. Nachtergaele,
    Applied Analysis (2001), section 7.3, p. 161: the unnumbered displays after (7.15),
    [(u²)_t = (2 u u_x)_x − 2 u_x²] and [d/dt ∫_T u² dx = −2 ∫_T |u_x|² dx ≤ 0]. The
    uniqueness statement is not in the source; it is the form proposed in
    [docs/hints/28-pde.md].

    Contents:
    1. The solution's slices
    2. The derivative of the energy
    3. The energy is non-increasing
    4. Uniqueness

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import OrderedSquares.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Dist.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import ChainRule.
From Quince.Analysis Require Import Pi.
From Quince.Analysis Require Import Integral.
From Quince.Analysis Require Import IntegralLinear.
From Quince.Analysis Require Import IntegralContinuous.
From Quince.Analysis Require Import IntegralPositive.
From Quince.Analysis Require Import IntegrationRules.
From Quince.Analysis Require Import ExtremeValue.
From Quince.Analysis Require Import MeanValue.
From Quince.Analysis Require Import ParamContinuity.
From Quince.Analysis Require Import ParamDerivative.
From Quince.Analysis Require Import JointContinuity.
From Quince.Analysis Require Import JointContinuityVec.
From Quince.Fourier Require Import Periodic.

Local Open Scope hierarchy_scope.

Section Energy.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (T : R) (u ut ux uxx : R -> R -> R)
    (hper : forall t, 0 < t -> t < T -> periodic (u t))
    (hx : forall t x, 0 < t -> t < T -> derivable_pt_lim (u t) x (ux t x))
    (hxx : forall t x, 0 < t -> t < T -> derivable_pt_lim (ux t) x (uxx t x))
    (ht : forall t x, 0 < t -> t < T -> derivable_pt_lim (fun s => u s x) t (ut t x))
    (heq : forall t x, 0 < t -> t < T -> ut t x = uxx t x)
    (cu : forall t x, 0 < t -> t < T -> cont2_at u t x)
    (cut : forall t x, 0 < t -> t < T -> cont2_at ut t x).

  (** * 1. The solution's slices *)

  (** [u_x] is periodic, as the derivative of a periodic function. *)
  Lemma heat_ux_periodic (t : R) (h0 : 0 < t) (h1 : t < T) (x : R)
    : ux t (x + 2 * pi) = ux t x.
  Proof.
    pose proof (derivable_pt_lim_shift (u t) (2 * pi) x _ (hx t (2 * pi + x) h0 h1)) as d.
    refine (_ @ uniqueness_limite (u t) x _ _ (derivable_pt_lim_ext _ _ _ _ (fun y => _) d)
                  (hx t x h0 h1)).
    - apply ap. cring_paths.
    - refine (_ @ hper t h0 h1 y). apply ap. cring_paths.
  Qed.

  Lemma heat_energy_integrable (t : R) (h0 : 0 < t) (h1 : t < T)
    : Riemann_integrable (fun x => u t x * u t x) (- pi) pi.
  Proof.
    assert (hpi : - pi ≤ pi) by (pose proof pi_pos; linarith).
    refine (continuity_implies_RiemannInt _ _ _ hpi (fun x _ _ => _)).
    pose proof (derivable_continuous_pt _ _ _ (hx t x h0 h1)) as c.
    exact (continuity_pt_mult _ _ _ c c).
  Qed.

  Lemma heat_ux_integrable (t : R) (h0 : 0 < t) (h1 : t < T)
    : Riemann_integrable (fun x => ux t x * ux t x) (- pi) pi.
  Proof.
    assert (hpi : - pi ≤ pi) by (pose proof pi_pos; linarith).
    refine (continuity_implies_RiemannInt _ _ _ hpi (fun x _ _ => _)).
    pose proof (derivable_continuous_pt _ _ _ (hxx t x h0 h1)) as c.
    exact (continuity_pt_mult _ _ _ c c).
  Qed.

  (** * 2. The derivative of the energy *)

  Theorem heat_energy_deriv (a b t0 : R) (ha : 0 < a) (hb : b < T) (h1 : a < t0) (h2 : t0 < b)
      (pf : forall t, Riemann_integrable (fun x => u (clamp a b t) x * u (clamp a b t) x)
                        (- pi) pi)
      (q : Riemann_integrable (fun x => ux t0 x * ux t0 x) (- pi) pi)
    : derivable_pt_lim
        (fun t => RiemannInt (fun x => u (clamp a b t) x * u (clamp a b t) x) (- pi) pi (pf t))
        t0 (- (2 * RiemannInt (fun x => ux t0 x * ux t0 x) (- pi) pi q)).
  Proof.
    assert (h0 : 0 < t0) by linarith. assert (h3 : t0 < T) by linarith.
    assert (hpi : - pi ≤ pi) by (pose proof pi_pos; linarith).
    set (r := Rmin (t0 - a) (b - t0)).
    assert (hr : 0 < r) by (apply Rmin_pos; linarith).
    assert (near : forall t, Rdist t t0 < r -> (a < t) * (t < b)).
    { intros t d. destruct (Rdist_lt_bounds _ _ _ d) as [d1 d2].
      pose proof (Rmin_l (t0 - a) (b - t0)). pose proof (Rmin_r (t0 - a) (b - t0)).
      split; unfold r in *; linarith. }
    (* the [t]-derivative of [u²], where the clamp is the identity *)
    set (g := fun t x => 2 * (u t x * ut t x)).
    assert (hd : forall x t, - pi ≤ x -> x ≤ pi -> Rdist t t0 < r
                 -> derivable_pt_lim (fun s => u (clamp a b s) x * u (clamp a b s) x) t
                      (g t x)).
    { intros x t _ _ dt. destruct (near t dt) as [n1 n2].
      assert (t0' : 0 < t) by linarith. assert (t1' : t < T) by linarith.
      pose proof (derivable_pt_lim_mult _ _ _ _ _ (ht t x t0' t1') (ht t x t0' t1')) as dm.
      refine (transport (derivable_pt_lim _ t) _
                (derivable_pt_lim_local _ _ t _ (Rmin (t - a) (b - t)) _ (fun y dy => _) dm)).
      - unfold g. cring_paths.
      - apply Rmin_pos; linarith.
      - destruct (Rdist_lt_bounds _ _ _ dy) as [e1 e2].
        pose proof (Rmin_l (t - a) (b - t)). pose proof (Rmin_r (t - a) (b - t)).
        rewrite (clamp_id a b y); [reflexivity | linarith | linarith]. }
    assert (hg : forall x, - pi ≤ x -> x ≤ pi -> cont2_at g t0 x).
    { intros x _ _.
      exact (cont2_scal 2 _ t0 x (cont2_mult u ut t0 x (cu t0 x h0 h3) (cut t0 x h0 h3))). }
    (* integration by parts: [∫ u u_xx = [u u_x] − ∫ u_x²] *)
    assert (fe : forall x, uxx t0 x = ut t0 x) by (intros x; exact (heq t0 x h0 h3)^).
    assert (cux : continuous_on (ux t0) (- pi) pi)
      by exact (fun x _ _ => derivable_continuous_pt _ _ _ (hxx t0 x h0 h3)).
    assert (cuxx : continuous_on (uxx t0) (- pi) pi).
    { intros x _ _. rewrite (path_forall _ _ fe).
      exact (cont2_slice_snd ut t0 x (cut t0 x h0 h3)). }
    destruct (RiemannInt_by_parts_continuous (u t0) (ux t0) (ux t0) (uxx t0) (- pi) pi hpi
                (fun x _ _ => hx t0 x h0 h3) (fun x _ _ => hxx t0 x h0 h3) cux cuxx)
      as [p1 [p2 e]].
    pose (pg := Riemann_integrable_scal 2 _ _ _ p1).
    pose proof (param_derivative (fun t x => u (clamp a b t) x * u (clamp a b t) x) g
                  (- pi) pi t0 r hpi hr hd hg pf) as P.
    assert (pe : (fun y => 2 * (u t0 y * uxx t0 y)) = g t0).
    { apply path_forall. intros y. unfold g. rewrite fe. reflexivity. }
    pose (pg0 := transport (fun h => Riemann_integrable h (- pi) pi) pe pg).
    refine (transport (derivable_pt_lim _ t0) _ (P pg0)).
    rewrite <- (RiemannInt_ext _ _ _ _ pg pg0 (ap10 pe)).
    rewrite (RiemannInt_scal 2 _ _ _ p1 pg), e, (RiemannInt_P_indep _ _ _ p2 q).
    (* the boundary term vanishes by periodicity *)
    assert (e2 : pi = - pi + 2 * pi) by cring_paths.
    assert (bu : u t0 pi = u t0 (- pi)) by exact (ap (u t0) e2 @ hper t0 h0 h3 (- pi)).
    assert (bux : ux t0 pi = ux t0 (- pi))
      by exact (ap (ux t0) e2 @ heat_ux_periodic t0 h0 h3 (- pi)).
    rewrite bu, bux. cring_paths.
  Qed.

  (** * 3. The energy is non-increasing *)

  Theorem heat_energy_decreasing (t1 t2 : R) (h0 : 0 < t1) (h12 : t1 ≤ t2) (h2 : t2 < T)
      (p1 : Riemann_integrable (fun x => u t1 x * u t1 x) (- pi) pi)
      (p2 : Riemann_integrable (fun x => u t2 x * u t2 x) (- pi) pi)
    : RiemannInt (fun x => u t2 x * u t2 x) (- pi) pi p2
      ≤ RiemannInt (fun x => u t1 x * u t1 x) (- pi) pi p1.
  Proof.
    assert (hpi : - pi ≤ pi) by (pose proof pi_pos; linarith).
    set (a := t1 / 2). set (b := (t2 + T) / 2).
    assert (ha : 0 < a) by (unfold a; linarith). assert (ha1 : a < t1) by (unfold a; linarith).
    assert (hb2 : t2 < b) by (unfold b; linarith). assert (hb : b < T) by (unfold b; linarith).
    assert (hab : a ≤ b) by linarith.
    pose (pf := fun t => heat_energy_integrable (clamp a b t)
                  (Rlt_le_trans _ _ _ ha (clamp_lo a b t))
                  (Rle_lt_trans _ _ _ (clamp_hi a b t hab) hb)).
    set (F := fun t => RiemannInt (fun x => u (clamp a b t) x * u (clamp a b t) x)
                         (- pi) pi (pf t)).
    (* [−F] has derivative [2 ∫ u_x² ≥ 0] on [(a, b)] *)
    assert (dF : forall y, a < y -> y < b
                 -> {l : R & prod (derivable_pt_lim (fun t => - F t) y l) (0 ≤ l)}).
    { intros y y1 y2.
      assert (q0 : 0 < y) by linarith. assert (q1 : y < T) by linarith.
      pose (q := heat_ux_integrable y q0 q1).
      exists (2 * RiemannInt (fun x => ux y x * ux y x) (- pi) pi q). split.
      - refine (transport (derivable_pt_lim _ y) _
                  (derivable_pt_lim_opp _ _ _ (heat_energy_deriv a b y ha hb y1 y2 pf q))).
        cring_paths.
      - pose proof (RiemannInt_ge_const _ 0 _ _ hpi q (fun z _ _ => Rle_0_sqr (ux y z))).
        assert (0 * (pi - - pi) = 0) by cring_paths. linarith. }
    assert (hc : continuous_on (fun t => - F t) t1 t2).
    { intros y y1 y2. destruct (dF y ltac:(linarith) ltac:(linarith)) as [l [dl _]].
      exact (derivable_continuous_pt _ _ _ dl). }
    pose proof (derive_increasing_interv (fun t => - F t) t1 t2 hc
                  (fun y y1 y2 => dF y ltac:(linarith) ltac:(linarith))
                  t1 t2 (Rle_refl _) (Rle_refl _) h12) as m.
    cbn beta in m.
    assert (e1 : F t1 = RiemannInt (fun x => u t1 x * u t1 x) (- pi) pi p1).
    { unfold F. refine (RiemannInt_ext _ _ _ _ _ _ (fun x => _)).
      rewrite (clamp_id a b t1); [reflexivity | linarith | linarith]. }
    assert (e2 : F t2 = RiemannInt (fun x => u t2 x * u t2 x) (- pi) pi p2).
    { unfold F. refine (RiemannInt_ext _ _ _ _ _ _ (fun x => _)).
      rewrite (clamp_id a b t2); [reflexivity | linarith | linarith]. }
    rewrite <- e1, <- e2. linarith.
  Qed.

  (** * 4. Uniqueness *)

  (** A solution whose energy tends to [0] as [t → 0⁺] is [0]. *)
  Theorem heat_unique
      (h0 : forall eps : R, 0 < eps -> merely {d : R & prod (0 < d) (forall (s : R)
              (p : Riemann_integrable (fun x => u s x * u s x) (- pi) pi), 0 < s -> s < d
              -> RiemannInt (fun x => u s x * u s x) (- pi) pi p < eps)})
      (t x : R) (h1 : 0 < t) (h2 : t < T)
    : u t x = 0.
  Proof.
    assert (hpi : - pi < pi) by (pose proof pi_pos; linarith).
    pose proof (heat_energy_integrable t h1 h2) as p.
    assert (hE0 : 0 ≤ RiemannInt (fun y => u t y * u t y) (- pi) pi p).
    { pose proof (RiemannInt_ge_const _ 0 _ _ (Rlt_le_incl _ _ hpi) p
                    (fun z _ _ => Rle_0_sqr (u t z))).
      assert (0 * (pi - - pi) = 0) by cring_paths. linarith. }
    (* [E (t) ≤ E (s) < ε] for small [s ≤ t] *)
    assert (hE : RiemannInt (fun y => u t y * u t y) (- pi) pi p ≤ 0).
    { apply Rle_of_le_plus. intros eps he.
      pose proof (h0 eps he) as w. strip_truncations. destruct w as [d [hd H]].
      set (s := Rmin t (d / 2)).
      assert (s0 : 0 < s) by (apply Rmin_pos; [exact h1 | linarith]).
      assert (s1 : s ≤ t) by exact (Rmin_l _ _).
      assert (s2 : s < d) by (pose proof (Rmin_r t (d / 2)); unfold s; linarith).
      assert (s3 : s < T) by linarith.
      pose proof (heat_energy_decreasing s t s0 s1 h2 (heat_energy_integrable s s0 s3) p).
      pose proof (H s (heat_energy_integrable s s0 s3) s0 s2). linarith. }
    (* [u (t, ·)²] is continuous, non-negative and of integral [0] on [[−π, π]] *)
    destruct (period_reduce x) as [s [[r1 r2] r3]].
    refine ((r3 (u t) (hper t h1 h2) x)^ @ _).
    refine (square_zero _ (RiemannInt_nonneg_zero _ _ _ hpi _ (fun z _ _ => Rle_0_sqr (u t z))
                             p _ (x + s) r1 r2)).
    - intros z _ _. pose proof (derivable_continuous_pt _ _ _ (hx t z h1 h2)) as c.
      exact (continuity_pt_mult _ _ _ c c).
    - linarith.
  Qed.
End Energy.
