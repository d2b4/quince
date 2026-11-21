(** The energy of a solution of the Dirichlet problem for the heat equation on [[0, π]],
    and uniqueness. Let [u] solve [u_t = u_xx] for [0 < t < T] and [0 ≤ x ≤ π], with
    [u (t, 0) = u (t, π) = 0], its partial derivatives [u_x], [u_xx], [u_t] existing there
    and [u], [u_t] jointly continuous there. Its energy [E (t) = ∫_0^π u (t, x)² dx] has
    derivative [∫ 2 u u_t = 2 [u u_x]_0^π − 2 ∫ u_x² = −2 ∫ u_x²]: differentiate under the
    integral sign, integrate [u · u_t = u · (u_x)_x] by parts, and the boundary term
    vanishes because [u] is zero at both ends. So [E] is non-increasing on [(0, T)], a
    solution whose energy tends to [0] as [t → 0⁺] is zero on [[0, π]], and two solutions
    the energy of whose difference tends to [0] agree on [[0, π]].

    The derivatives in [x] are two-sided, also at [x = 0] and [x = π], so [u] is a function
    on the whole line; only its values for [0 ≤ x ≤ π] enter the hypotheses beyond that.
    [param_derivative] differentiates [t ↦ ∫ f (t, x) dx] for an [f] integrable in [x] at
    every real [t], so the energy is taken along [clamp a b t] for [0 < a < b < T].

    Written here, following J. K. Hunter, Notes on Partial Differential Equations, the
    problem (6.2), p. 177, with [Ω = (0, π)], [n = 1] and [f = 0], and the display on
    p. 178, [(1/2) d/dt ∫_Ω u² dx + ∫_Ω |Du|² dx = ∫_Ω f u dx], obtained there by
    multiplying by [u], integrating over [Ω] and using [u = 0] on [∂Ω]. The uniqueness
    statements are not in the source.

    Contents:
    1. The solution's slices
    2. The derivative of the energy
    3. The energy is non-increasing
    4. Uniqueness

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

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

Local Open Scope hierarchy_scope.

Section Energy.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (T : R) (u ut ux uxx : R -> R -> R)
    (hx : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi
          -> derivable_pt_lim (u t) x (ux t x))
    (hxx : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi
           -> derivable_pt_lim (ux t) x (uxx t x))
    (ht : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi
          -> derivable_pt_lim (fun s => u s x) t (ut t x))
    (heq : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi -> ut t x = uxx t x)
    (cu : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi -> cont2_at u t x)
    (cut : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi -> cont2_at ut t x)
    (hb0 : forall t, 0 < t -> t < T -> u t 0 = 0)
    (hbpi : forall t, 0 < t -> t < T -> u t pi = 0).

  (** * 1. The solution's slices *)

  Lemma heat_dirichlet_energy_integrable (t : R) (h0 : 0 < t) (h1 : t < T)
    : Riemann_integrable (fun x => u t x * u t x) 0 pi.
  Proof.
    refine (continuity_implies_RiemannInt _ _ _ (Rlt_le_incl _ _ pi_pos) (fun x x0 x1 => _)).
    pose proof (derivable_continuous_pt _ _ _ (hx t x h0 h1 x0 x1)) as c.
    exact (continuity_pt_mult _ _ _ c c).
  Qed.

  Lemma heat_dirichlet_ux_integrable (t : R) (h0 : 0 < t) (h1 : t < T)
    : Riemann_integrable (fun x => ux t x * ux t x) 0 pi.
  Proof.
    refine (continuity_implies_RiemannInt _ _ _ (Rlt_le_incl _ _ pi_pos) (fun x x0 x1 => _)).
    pose proof (derivable_continuous_pt _ _ _ (hxx t x h0 h1 x0 x1)) as c.
    exact (continuity_pt_mult _ _ _ c c).
  Qed.

  (** * 2. The derivative of the energy *)

  Theorem heat_dirichlet_energy_deriv (a b t0 : R) (ha : 0 < a) (hb : b < T) (h1 : a < t0)
      (h2 : t0 < b)
      (pf : forall t, Riemann_integrable (fun x => u (clamp a b t) x * u (clamp a b t) x)
                        0 pi)
      (q : Riemann_integrable (fun x => ux t0 x * ux t0 x) 0 pi)
    : derivable_pt_lim
        (fun t => RiemannInt (fun x => u (clamp a b t) x * u (clamp a b t) x) 0 pi (pf t))
        t0 (- (2 * RiemannInt (fun x => ux t0 x * ux t0 x) 0 pi q)).
  Proof.
    assert (h0 : 0 < t0) by linarith. assert (h3 : t0 < T) by linarith.
    pose proof (Rlt_le_incl _ _ pi_pos) as hpi.
    set (r := Rmin (t0 - a) (b - t0)).
    assert (hr : 0 < r) by (apply Rmin_pos; linarith).
    assert (near : forall t, Rdist t t0 < r -> (a < t) * (t < b)).
    { intros t d. destruct (Rdist_lt_bounds _ _ _ d) as [d1 d2].
      pose proof (Rmin_l (t0 - a) (b - t0)). pose proof (Rmin_r (t0 - a) (b - t0)).
      split; unfold r in *; linarith. }
    (* the [t]-derivative of [u²], where the clamp is the identity *)
    set (g := fun t x => 2 * (u t x * ut t x)).
    assert (hd : forall x t, 0 ≤ x -> x ≤ pi -> Rdist t t0 < r
                 -> derivable_pt_lim (fun s => u (clamp a b s) x * u (clamp a b s) x) t
                      (g t x)).
    { intros x t x0 x1 dt. destruct (near t dt) as [n1 n2].
      assert (t0' : 0 < t) by linarith. assert (t1' : t < T) by linarith.
      pose proof (derivable_pt_lim_mult _ _ _ _ _ (ht t x t0' t1' x0 x1)
                    (ht t x t0' t1' x0 x1)) as dm.
      refine (transport (derivable_pt_lim _ t) _
                (derivable_pt_lim_local _ _ t _ (Rmin (t - a) (b - t)) _ (fun y dy => _) dm)).
      - unfold g. cring_paths.
      - apply Rmin_pos; linarith.
      - destruct (Rdist_lt_bounds _ _ _ dy) as [e1 e2].
        pose proof (Rmin_l (t - a) (b - t)). pose proof (Rmin_r (t - a) (b - t)).
        rewrite (clamp_id a b y); [reflexivity | linarith | linarith]. }
    assert (hg : forall x, 0 ≤ x -> x ≤ pi -> cont2_at g t0 x).
    { intros x x0 x1.
      exact (cont2_scal 2 _ t0 x (cont2_mult u ut t0 x (cu t0 x h0 h3 x0 x1)
                                    (cut t0 x h0 h3 x0 x1))). }
    (* integration by parts: [∫ u u_t = ∫ u (u_x)_x = [u u_x] − ∫ u_x²] *)
    assert (fe : forall x, 0 ≤ x -> x ≤ pi -> derivable_pt_lim (ux t0) x (ut t0 x)).
    { intros x x0 x1. rewrite (heq t0 x h0 h3 x0 x1). exact (hxx t0 x h0 h3 x0 x1). }
    assert (cux : continuous_on (ux t0) 0 pi)
      by exact (fun x x0 x1 => derivable_continuous_pt _ _ _ (hxx t0 x h0 h3 x0 x1)).
    assert (cut0 : continuous_on (ut t0) 0 pi)
      by exact (fun x x0 x1 => cont2_slice_snd ut t0 x (cut t0 x h0 h3 x0 x1)).
    destruct (RiemannInt_by_parts_continuous (u t0) (ux t0) (ux t0) (ut t0) 0 pi hpi
                (fun x x0 x1 => hx t0 x h0 h3 x0 x1) fe cux cut0) as [p1 [p2 e]].
    pose (pg := Riemann_integrable_scal 2 _ _ _ p1).
    pose proof (param_derivative (fun t x => u (clamp a b t) x * u (clamp a b t) x) g
                  0 pi t0 r hpi hr hd hg pf pg) as P.
    refine (transport (derivable_pt_lim _ t0) _ P).
    rewrite (RiemannInt_scal 2 _ _ _ p1 pg), e, (RiemannInt_P_indep _ _ _ p2 q).
    (* the boundary term vanishes by the boundary condition *)
    rewrite (hb0 t0 h0 h3), (hbpi t0 h0 h3). cring_paths.
  Qed.

  (** * 3. The energy is non-increasing *)

  Theorem heat_dirichlet_energy_decreasing (t1 t2 : R) (h0 : 0 < t1) (h12 : t1 ≤ t2)
      (h2 : t2 < T)
      (p1 : Riemann_integrable (fun x => u t1 x * u t1 x) 0 pi)
      (p2 : Riemann_integrable (fun x => u t2 x * u t2 x) 0 pi)
    : RiemannInt (fun x => u t2 x * u t2 x) 0 pi p2
      ≤ RiemannInt (fun x => u t1 x * u t1 x) 0 pi p1.
  Proof.
    pose proof (Rlt_le_incl _ _ pi_pos) as hpi.
    set (a := t1 / 2). set (b := (t2 + T) / 2).
    assert (ha : 0 < a) by (unfold a; linarith). assert (ha1 : a < t1) by (unfold a; linarith).
    assert (hb2 : t2 < b) by (unfold b; linarith). assert (hb : b < T) by (unfold b; linarith).
    assert (hab : a ≤ b) by linarith.
    pose (pf := fun t => heat_dirichlet_energy_integrable (clamp a b t)
                  (Rlt_le_trans _ _ _ ha (clamp_lo a b t))
                  (Rle_lt_trans _ _ _ (clamp_hi a b t hab) hb)).
    set (F := fun t => RiemannInt (fun x => u (clamp a b t) x * u (clamp a b t) x)
                         0 pi (pf t)).
    (* [−F] has derivative [2 ∫ u_x² ≥ 0] on [(a, b)] *)
    assert (dF : forall y, a < y -> y < b
                 -> {l : R & prod (derivable_pt_lim (fun t => - F t) y l) (0 ≤ l)}).
    { intros y y1 y2.
      assert (q0 : 0 < y) by linarith. assert (q1 : y < T) by linarith.
      pose (q := heat_dirichlet_ux_integrable y q0 q1).
      exists (2 * RiemannInt (fun x => ux y x * ux y x) 0 pi q). split.
      - refine (transport (derivable_pt_lim _ y) _
                  (derivable_pt_lim_opp _ _ _
                     (heat_dirichlet_energy_deriv a b y ha hb y1 y2 pf q))).
        cring_paths.
      - pose proof (RiemannInt_ge_const _ 0 _ _ hpi q (fun z _ _ => Rle_0_sqr (ux y z))).
        assert (0 * (pi - 0) = 0) by cring_paths. linarith. }
    assert (hc : continuous_on (fun t => - F t) t1 t2).
    { intros y y1 y2. destruct (dF y ltac:(linarith) ltac:(linarith)) as [l [dl _]].
      exact (derivable_continuous_pt _ _ _ dl). }
    pose proof (derive_increasing_interv (fun t => - F t) t1 t2 hc
                  (fun y y1 y2 => dF y ltac:(linarith) ltac:(linarith))
                  t1 t2 (Rle_refl _) (Rle_refl _) h12) as m.
    cbn beta in m.
    assert (e1 : F t1 = RiemannInt (fun x => u t1 x * u t1 x) 0 pi p1).
    { unfold F. refine (RiemannInt_ext _ _ _ _ _ _ (fun x => _)).
      rewrite (clamp_id a b t1); [reflexivity | linarith | linarith]. }
    assert (e2 : F t2 = RiemannInt (fun x => u t2 x * u t2 x) 0 pi p2).
    { unfold F. refine (RiemannInt_ext _ _ _ _ _ _ (fun x => _)).
      rewrite (clamp_id a b t2); [reflexivity | linarith | linarith]. }
    rewrite <- e1, <- e2. linarith.
  Qed.

  (** * 4. Uniqueness *)

  (** A solution whose energy tends to [0] as [t → 0⁺] is [0] on [[0, π]]. *)
  Theorem heat_dirichlet_zero
      (hE0 : forall eps : R, 0 < eps -> merely {d : R & prod (0 < d) (forall (s : R)
               (p : Riemann_integrable (fun x => u s x * u s x) 0 pi), 0 < s -> s < d
               -> RiemannInt (fun x => u s x * u s x) 0 pi p < eps)})
      (t x : R) (h1 : 0 < t) (h2 : t < T) (x0 : 0 ≤ x) (x1 : x ≤ pi)
    : u t x = 0.
  Proof.
    pose proof (heat_dirichlet_energy_integrable t h1 h2) as p.
    assert (hpos : 0 ≤ RiemannInt (fun y => u t y * u t y) 0 pi p).
    { pose proof (RiemannInt_ge_const _ 0 _ _ (Rlt_le_incl _ _ pi_pos) p
                    (fun z _ _ => Rle_0_sqr (u t z))).
      assert (0 * (pi - 0) = 0) by cring_paths. linarith. }
    (* [E (t) ≤ E (s) < ε] for small [s ≤ t] *)
    assert (hE : RiemannInt (fun y => u t y * u t y) 0 pi p ≤ 0).
    { apply Rle_of_le_plus. intros eps he.
      pose proof (hE0 eps he) as w. strip_truncations. destruct w as [d [hd H]].
      set (s := Rmin t (d / 2)).
      assert (s0 : 0 < s) by (apply Rmin_pos; [exact h1 | linarith]).
      assert (s1 : s ≤ t) by exact (Rmin_l _ _).
      assert (s2 : s < d) by (pose proof (Rmin_r t (d / 2)); unfold s; linarith).
      assert (s3 : s < T) by linarith.
      pose proof (heat_dirichlet_energy_decreasing s t s0 s1 h2
                    (heat_dirichlet_energy_integrable s s0 s3) p).
      pose proof (H s (heat_dirichlet_energy_integrable s s0 s3) s0 s2). linarith. }
    (* [u (t, ·)²] is continuous, non-negative and of integral [0] on [[0, π]] *)
    refine (square_zero _ (RiemannInt_nonneg_zero _ _ _ pi_pos _
                             (fun z _ _ => Rle_0_sqr (u t z)) p _ x x0 x1)).
    - intros z z0 z1. pose proof (derivable_continuous_pt _ _ _ (hx t z h1 h2 z0 z1)) as c.
      exact (continuity_pt_mult _ _ _ c c).
    - linarith.
  Qed.
End Energy.

(** Two solutions of the Dirichlet problem on [0 < t < T] the energy of whose difference
    tends to [0] as [t → 0⁺] agree on [[0, π]]. *)
Theorem heat_dirichlet_unique `{lem : ExcludedMiddle} `{ua : Univalence} (T : R)
    (v vt vx vxx w wt wx wxx : R -> R -> R)
    (hvx : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi
           -> derivable_pt_lim (v t) x (vx t x))
    (hvxx : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi
            -> derivable_pt_lim (vx t) x (vxx t x))
    (hvt : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi
           -> derivable_pt_lim (fun s => v s x) t (vt t x))
    (hveq : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi -> vt t x = vxx t x)
    (cv : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi -> cont2_at v t x)
    (cvt : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi -> cont2_at vt t x)
    (hv0 : forall t, 0 < t -> t < T -> v t 0 = 0)
    (hvpi : forall t, 0 < t -> t < T -> v t pi = 0)
    (hwx : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi
           -> derivable_pt_lim (w t) x (wx t x))
    (hwxx : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi
            -> derivable_pt_lim (wx t) x (wxx t x))
    (hwt : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi
           -> derivable_pt_lim (fun s => w s x) t (wt t x))
    (hweq : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi -> wt t x = wxx t x)
    (cw : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi -> cont2_at w t x)
    (cwt : forall t x, 0 < t -> t < T -> 0 ≤ x -> x ≤ pi -> cont2_at wt t x)
    (hw0 : forall t, 0 < t -> t < T -> w t 0 = 0)
    (hwpi : forall t, 0 < t -> t < T -> w t pi = 0)
    (hE0 : forall eps : R, 0 < eps -> merely {d : R & prod (0 < d) (forall (s : R)
             (p : Riemann_integrable (fun x => (v s x - w s x) * (v s x - w s x)) 0 pi),
             0 < s -> s < d
             -> RiemannInt (fun x => (v s x - w s x) * (v s x - w s x)) 0 pi p < eps)})
    (t x : R) (h1 : 0 < t) (h2 : t < T) (x0 : 0 ≤ x) (x1 : x ≤ pi)
  : v t x = w t x.
Proof.
  assert (hd : v t x - w t x = 0).
  2:{ refine ((_ : v t x = v t x - w t x + w t x) @ _); [cring_paths |].
      rewrite hd. cring_paths. }
  refine (heat_dirichlet_zero T (fun s y => v s y - w s y) (fun s y => vt s y - wt s y)
            (fun s y => vx s y - wx s y) (fun s y => vxx s y - wxx s y)
            _ _ _ _ _ _ _ _ hE0 t x h1 h2 x0 x1).
  - intros s y s0 s1 y0 y1.
    exact (derivable_pt_lim_minus _ _ _ _ _ (hvx s y s0 s1 y0 y1) (hwx s y s0 s1 y0 y1)).
  - intros s y s0 s1 y0 y1.
    exact (derivable_pt_lim_minus _ _ _ _ _ (hvxx s y s0 s1 y0 y1) (hwxx s y s0 s1 y0 y1)).
  - intros s y s0 s1 y0 y1.
    exact (derivable_pt_lim_minus _ _ _ _ _ (hvt s y s0 s1 y0 y1) (hwt s y s0 s1 y0 y1)).
  - intros s y s0 s1 y0 y1. cbn beta.
    rewrite (hveq s y s0 s1 y0 y1), (hweq s y s0 s1 y0 y1). reflexivity.
  - intros s y s0 s1 y0 y1.
    exact (cont2_plus _ _ _ _ (cv s y s0 s1 y0 y1) (cont2_opp _ _ _ (cw s y s0 s1 y0 y1))).
  - intros s y s0 s1 y0 y1.
    exact (cont2_plus _ _ _ _ (cvt s y s0 s1 y0 y1) (cont2_opp _ _ _ (cwt s y s0 s1 y0 y1))).
  - intros s s0 s1. cbn beta. rewrite (hv0 s s0 s1), (hw0 s s0 s1). cring_paths.
  - intros s s0 s1. cbn beta. rewrite (hvpi s s0 s1), (hwpi s s0 s1). cring_paths.
Qed.
