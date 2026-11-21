(** The tangent, and the first positive zero of [cos] as [π / 2]. Where
    [cos x ≠ 0], [tan = sin / cos] has derivative [1 + tan²], so
    substituting [x = tan t] in [∫ dx / (1 + x²)] turns the integrand
    into [1]: over [[a, b]], where [cos] has no zero,
    [b - a = ∫_{tan a}^{tan b} dx / (1 + x²)]. For [z] the zero of
    [Analysis/CosZero], [cos (z / 2) = sin (z / 2)] since
    [cos z = cos² (z / 2) - sin² (z / 2)] and both are positive, so
    [tan (z / 2) = 1] and [z / 2 = ∫₀¹ dx / (1 + x²) = π / 4], [Pi]'s
    definition of [π]. By the addition formulas, [cos π = -1] and
    [sin π = 0] (added 2026-10-21, for [exp (i π) = -1]).

    Original; textbook statements. Under [ExcludedMiddle], as the
    derivatives of [TrigDerivative] and the substitution rule of
    [IntegrationRules] are.

    Contents:
    1. The tangent and its derivative
    2. Substitution by the tangent
    3. The zero of [cos] is [π / 2]; [cos π = -1], [sin π = 0]
    4. The quarter turn: [0 < π / 4 < π / 2], [tan (π / 4) = 1],
       [sin² (π / 4) = cos² (π / 4) = 1 / 2]; [sin] and [cos] positive
       on [(0, π / 2)], where [cos²] decreases and [sin²] increases

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Derivatives Integral IntegralLinear Primitive
  IntegrationRules Pi Reciprocal TaylorPoly TrigSeries TrigDerivative TrigIdentities CosZero.
Local Open Scope hierarchy_scope.

(** * 1. The tangent and its derivative *)

Definition tan `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : R := sin x / cos x.

Example tan_0 `{lem : ExcludedMiddle} `{ua : Univalence} : tan 0 = 0.
Proof. unfold tan. rewrite sin_0, cos_0. cring_paths. Qed.

Section Tan.

  Lemma derivable_pt_lim_tan `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : cos x <> 0)
    : derivable_pt_lim tan x (1 + tan x * tan x).
  Proof.
    refine (derivable_pt_lim_value _ _ _ _ _ (derivable_pt_lim_div sin cos x _ _ hx
                                                (derivable_pt_lim_sin x) (derivable_pt_lim_cos x))).
    unfold tan. cfield_paths. exact hx.
  Qed.

  (** * 2. Substitution by the tangent *)

  (** Over [[a, b]], where [cos] has no zero, the integral of
      [1 / (1 + x²)] from [tan a] to [tan b] is [b - a]. *)
  Lemma primitive_atan_density_tan `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : R) (hab : a ≤ b)
    (hc : forall t, a ≤ t -> t ≤ b -> cos t <> 0)
    : primitive atan_density continuity_atan_density (tan a) (tan b) = b - a.
  Proof.
    assert (e1 : forall t, (fun _ => 1) t
                           = (fun t => atan_density (tan t) * (1 + tan t * tan t)) t).
    { intro t. cbn beta. unfold atan_density. cfield_paths.
      exact (Rlt_neq _ (one_plus_sqr_pos (tan t))). }
    pose proof (integrable_squeezed _ a b (Riemann_integrable_const 1 a b hab)) as sq.
    rewrite RiemannInt_const in sq.
    pose proof (squeezed_ext _ _ a b _ e1 sq) as sq'.
    pose proof (squeeze_integrable _ a b _ sq') as p.
    refine ((RiemannInt_substitution atan_density continuity_atan_density tan _ a b
               (fun t h1 h2 => derivable_pt_lim_tan t (hc t h1 h2)) p)^ @ _).
    refine (RiemannInt_squeeze _ a b _ p sq' @ _). cring_paths.
  Qed.

  (** * 3. The zero of [cos] is [π / 2] *)

  (** A point where [cos] and [sin] are positive and [cos] of the
      double is zero has tangent [1]. *)
  Lemma tan_half_of_cos_double `{lem : ExcludedMiddle} `{ua : Univalence}
    (h : R) (hc : 0 < cos h) (hs : 0 < sin h)
    (e : cos (h + h) = 0) : tan h = 1.
  Proof.
    rewrite (snd (sin_cos_plus h h)) in e.
    assert (e2 : cos h * cos h = sin h * sin h).
    { refine (_ @ ap (fun w => w + sin h * sin h) e @ _); cring_paths. }
    pose proof (square_inj_nonneg _ _ (Rlt_le_incl _ _ hc) (Rlt_le_incl _ _ hs) e2) as e3.
    unfold tan. rewrite e3. cfield_paths. exact (Rlt_neq _ hs).
  Qed.

  Theorem pi_half_first_zero `{lem : ExcludedMiddle} `{ua : Univalence} : pi / 2 = cos_first_zero.1.
  Proof.
    destruct cos_first_zero as [z [[[z0 z2] ez] hpos]]. cbn.
    assert (h0 : 0 < z / 2) by linarith. assert (hz : z / 2 < z) by linarith.
    assert (e : cos (z / 2 + z / 2) = 0).
    { assert (e' : z / 2 + z / 2 = z) by (cfield_paths; exact (Rlt_neq _ Rlt_0_2)).
      rewrite e'. exact ez. }
    pose proof (tan_half_of_cos_double (z / 2) (hpos _ (Rlt_le_incl _ _ h0) hz)
                  (sin_pos_02 _ h0 ltac:(linarith)) e) as t1.
    pose proof (primitive_atan_density_tan 0 (z / 2) (Rlt_le_incl _ _ h0)
                  (fun t a b => Rlt_neq _ (hpos t a (Rle_lt_trans _ _ _ b hz)))) as k.
    rewrite tan_0, t1, (primitive_le atan_density continuity_atan_density 0 1
                          (Rlt_le_incl _ _ Rlt_0_1) atan_density_integrable),
      RiemannInt_atan_density in k.
    pose proof (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2) as p4.
    transitivity (2 * (pi / 4)).
    { cfield_paths. pose proof Rlt_0_1. repeat split; apply Rlt_neq; linarith. }
    rewrite k. cfield_paths. exact (Rlt_neq _ Rlt_0_2).
  Qed.

  Theorem cos_pi_half `{lem : ExcludedMiddle} `{ua : Univalence} : cos (pi / 2) = 0.
  Proof. rewrite pi_half_first_zero. exact (snd (fst cos_first_zero.2)). Qed.

  Lemma pi_half_bounds `{lem : ExcludedMiddle} `{ua : Univalence} : (0 < pi / 2) * (pi / 2 < 2).
  Proof.
    rewrite pi_half_first_zero.
    exact (fst (fst (fst cos_first_zero.2)), snd (fst (fst cos_first_zero.2))).
  Qed.

  Theorem cos_pos_pi_half `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : - (pi / 2) < x -> x < pi / 2 -> 0 < cos x.
  Proof.
    rewrite pi_half_first_zero. destruct cos_first_zero as [z [[[z0 z2] ez] hpos]]. cbn.
    intros a b. destruct (Rle_lt_dec 0 x) as [k | k]; [exact (hpos x k b) |].
    rewrite <- (snd (sin_cos_neg x)). exact (hpos (- x) ltac:(linarith) ltac:(linarith)).
  Qed.

  (** [π / 2] is the least non-negative zero of [cos]. *)
  Theorem cos_zero_ge_pi_half `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : 0 ≤ x -> cos x = 0 -> pi / 2 ≤ x.
  Proof.
    rewrite pi_half_first_zero. destruct cos_first_zero as [z [[[z0 z2] ez] hpos]]. cbn.
    intros a e. destruct (Rle_lt_dec z x) as [k | k]; [exact k |].
    pose proof (hpos x a k) as c. rewrite e in c. exact (Empty_rec (Rlt_irrefl _ c)).
  Qed.

  Theorem sin_pi_half `{lem : ExcludedMiddle} `{ua : Univalence} : sin (pi / 2) = 1.
  Proof.
    pose proof (sin2_cos2 (pi / 2)) as e. rewrite cos_pi_half in e.
    destruct pi_half_bounds as [p q].
    pose proof (sin_pos_02 _ p (Rlt_le_incl _ _ q)) as s.
    refine (square_inj_nonneg _ _ (Rlt_le_incl _ _ s) (Rlt_le_incl _ _ Rlt_0_1) _).
    refine (_ @ e @ _); cring_paths.
  Qed.

  Lemma pi_half_double `{lem : ExcludedMiddle} `{ua : Univalence} : pi / 2 + pi / 2 = pi.
  Proof. cfield_paths. exact (Rlt_neq _ Rlt_0_2). Qed.

  Theorem cos_pi `{lem : ExcludedMiddle} `{ua : Univalence} : cos pi = - (1 : R).
  Proof.
    rewrite <- pi_half_double, (snd (sin_cos_plus _ _)), cos_pi_half, sin_pi_half. cring_paths.
  Qed.

  Theorem sin_pi `{lem : ExcludedMiddle} `{ua : Univalence} : sin pi = 0.
  Proof.
    rewrite <- pi_half_double, (fst (sin_cos_plus _ _)), cos_pi_half, sin_pi_half. cring_paths.
  Qed.

  (** * 4. The quarter turn *)

  Lemma pi_quarter_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
    : (0 < pi / 4) * (pi / 4 < pi / 2) * (pi / 2 - pi / 4 = pi / 4).
  Proof.
    destruct pi_half_bounds as [a b].
    pose proof (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2) as p4.
    assert (e : pi / 4 = pi / 2 / 2).
    { cfield_paths. pose proof Rlt_0_1. repeat split; apply Rlt_neq; linarith. }
    rewrite e. refine ((_, _), _); [linarith | linarith |].
    cfield_paths. exact (Rlt_neq _ Rlt_0_2).
  Qed.

  Lemma sin_cos_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) (h0 : 0 < t) (h1 : t < pi / 2) : (0 < sin t) * (0 < cos t).
  Proof.
    destruct pi_half_bounds as [a b].
    exact (sin_pos_02 t h0 ltac:(linarith), cos_pos_pi_half t ltac:(linarith) h1).
  Qed.

  Theorem tan_pi_quarter `{lem : ExcludedMiddle} `{ua : Univalence} : tan (pi / 4) = 1.
  Proof.
    destruct pi_quarter_bounds as [[p' q'] d].
    destruct (sin_cos_pos _ p' q') as [s c].
    refine (tan_half_of_cos_double _ c s _).
    assert (e2 : pi / 4 + pi / 4 = pi / 2)
      by (refine (ap (fun w => w + pi / 4) d^ @ _); cring_paths).
    rewrite e2. exact cos_pi_half.
  Qed.

  Lemma sin_cos_quarter `{lem : ExcludedMiddle} `{ua : Univalence} : sin (pi / 4) = cos (pi / 4).
  Proof.
    destruct pi_quarter_bounds as [[a b] _].
    pose proof tan_pi_quarter as t. unfold tan in t.
    refine (_ @ ap (fun w => w * cos (pi / 4)) t @ Rmult_1_l _).
    cfield_paths. exact (Rlt_neq _ (snd (sin_cos_pos _ a b))).
  Qed.

  Lemma sin_sq_quarter `{lem : ExcludedMiddle} `{ua : Univalence}
    : sin (pi / 4) * sin (pi / 4) = / 2.
  Proof.
    pose proof (sin2_cos2 (pi / 4)) as k. rewrite <- sin_cos_quarter in k.
    transitivity ((sin (pi / 4) * sin (pi / 4) + sin (pi / 4) * sin (pi / 4)) / 2).
    - cfield_paths. exact (Rlt_neq _ Rlt_0_2).
    - rewrite k. cfield_paths. exact (Rlt_neq _ Rlt_0_2).
  Qed.

  Lemma cos_sq_quarter `{lem : ExcludedMiddle} `{ua : Univalence}
    : cos (pi / 4) * cos (pi / 4) = / 2.
  Proof.
    rewrite <- sin_cos_quarter. exact sin_sq_quarter.
  Qed.

  (** [cos²] decreases and [sin²] increases on [[0, π/2)]. *)
  Lemma cos_sq_anti `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (hx : 0 ≤ x) (xy : x ≤ y) (hy : y < pi / 2)
    : cos y * cos y ≤ cos x * cos x.
  Proof.
    destruct pi_half_bounds as [a b].
    assert (cy : 0 < cos y) by exact (cos_pos_pi_half y ltac:(linarith) hy).
    destruct (Rle_lt_dec y x) as [k | k].
    - assert (e : x = y) by exact (Rle_antisym _ _ xy k). rewrite e. exact (Rle_refl _).
    - exact (square_le _ _ (Rlt_le_incl _ _ cy)
               (Rlt_le_incl _ _ (cos_decreasing_02 x y hx k ltac:(linarith)))).
  Qed.

  Lemma sin_sq_mono `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (hx : 0 ≤ x) (xy : x ≤ y) (hy : y < pi / 2)
    : sin x * sin x ≤ sin y * sin y.
  Proof.
    pose proof (cos_sq_anti x y hx xy hy) as k.
    pose proof (sin2_cos2 x) as ex. pose proof (sin2_cos2 y) as ey.
    linarith.
  Qed.

End Tan.
