(** Legendre's condition: along a local minimum of the action, [L_zz (x, y, y') ≥ 0] on
    [[a, b]] ([legendre_condition]). The hypotheses on the Lagrangian are
    Differential/SecondVariation's.

    Suppose [L_zz < 0] at [x₀]. By continuity [L_zz ≤ -δ] on an interval [[c, d]] of [[a, b]]
    near [x₀], and [|L_yy| ≤ B₁], [|L_yz| ≤ B₂] on [[a, b]]. Take Differential/Plateau's
    plateau [η] on [[c, d]] with ramps of width [ε]: [|η| ≤ m²] and [∫ η'² ≥ m⁴ / ε]. The cross
    term [2 L_yz η η'] is at most [(2 B₂² / δ) η² + (δ / 2) η'²] ([cross_term_bound]), and
    [L_zz η'² ≤ -δ η'²] on [[a, b]] since [η' = 0] outside [[c, d]]. So the second variation is
    at most [K ∫ η² - (δ / 2) ∫ η'²], with [K = B₁ + 2 B₂² / δ], which is at most
    [m⁴ (K (b - a) - δ / (2 ε))]. For [ε] small this is negative, against
    Differential/SecondVariation's [second_variation_nonneg].

    Liberzon rewrites the second variation by parts as [∫ (P η'² + Q η²)] with [P = ½ L_zz],
    which needs [y ∈ C²], and argues from a figure of the test function. Here the test function
    has a formula, and the cross term is bounded directly, so [y] need only be [C¹].

    Original; D. Liberzon, *Calculus of Variations and Optimal Control Theory*, the author's
    preliminary copy of the Princeton book, 2.6.1, pp. 47–49, (2.58)–(2.62) and Figure 2.12.

    Contents:
    1. The cross term
    2. Legendre's condition

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle Dist
  MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity Derivatives ExtremeValue
  Integral IntegralLinear IntegralAdditive IntegralContinuous.
From Quince.Differential Require Import FundamentalLemma Lagrangian SecondVariation Plateau.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The cross term *)

Lemma cross_term_bound (B u v dl : R) (pd : 0 < dl)
  : 2 * (B * (Rabs u * Rabs v)) ≤ 2 * (B * B) / dl * (u * u) + dl / 2 * (v * v).
Proof.
  pose proof (Rmult_le_pos (2 / dl) _ (Rlt_le_incl _ _ (Rdiv_pos _ _ Rlt_0_2 pd))
                (Rle_0_sqr (B * Rabs u - dl / 2 * Rabs v))) as P.
  rewrite <- (Rabs_square u), <- (Rabs_square v).
  assert (E : 2 / dl * ((B * Rabs u - dl / 2 * Rabs v) * (B * Rabs u - dl / 2 * Rabs v))
              = 2 * (B * B) / dl * (Rabs u * Rabs u) + dl / 2 * (Rabs v * Rabs v)
                - 2 * (B * (Rabs u * Rabs v)))
    by (cfield_paths; repeat split; positivity).
  rewrite E in P. linarith.
Qed.

(** * 2. Legendre's condition *)

Section Legendre.

  Context (a b : R) (hab : a < b) (Lag Ly Lz Lyy Lyz Lzz : R -> R -> R -> R)
    (hL : forall x u z, HasDeriv2 (Lag x) u z (Ly x u z) (Lz x u z))
    (hLy : forall x u z, HasDeriv2 (Ly x) u z (Lyy x u z) (Lyz x u z))
    (hLz : forall x u z, HasDeriv2 (Lz x) u z (Lyz x u z) (Lzz x u z))
    (cL : forall x u z, cont3_at Lag x u z) (cLy : forall x u z, cont3_at Ly x u z)
    (cLz : forall x u z, cont3_at Lz x u z) (cLyy : forall x u z, cont3_at Lyy x u z)
    (cLyz : forall x u z, cont3_at Lyz x u z) (cLzz : forall x u z, cont3_at Lzz x u z).

  Theorem legendre_condition (y dy : R -> R) (hy : forall x, derivable_pt_lim y x (dy x))
    (hdy : continuous_on dy a b)
    (hmin : forall eta deta, IsVariation a b eta deta
            -> merely {d : R & prod (0 < d) (forall s, Rabs s < d -> forall p0 p1,
                 action Lag a b y dy p0
                 ≤ action Lag a b (fun x => y x + s * eta x) (fun x => dy x + s * deta x) p1)})
    : forall x, a ≤ x -> x ≤ b -> 0 ≤ Lzz x (y x) (dy x).
  Proof.
    intros x0 x1 x2.
    destruct (Rle_lt_dec 0 (Lzz x0 (y x0) (dy x0))) as [ok | neg]; [exact ok |].
    apply Empty_rec.
    pose proof (Rlt_le_incl _ _ hab) as ab.
    assert (cy : forall x, continuity_pt y x)
      by (intro x; exact (derivable_continuous_pt y x _ (hy x))).
    pose (F := fun w => Lzz w (y w) (dy w)).
    set (dl := - F x0 / 2).
    assert (pdl : 0 < dl) by (unfold dl, F; pose proof (Rhalf_sum (- Lzz x0 (y x0) (dy x0)));
                               linarith).
    (* [L_zz < -δ] near [x₀] *)
    refine (Trunc_rec _ (continuity_pt_full F x0
                           (continuity_along Lzz cLzz y dy x0 (cy x0) (hdy x0 x1 x2)) dl pdl)).
    intros [r [pr hr]].
    assert (Fneg : forall x, Rdist x x0 < r -> F x < - dl).
    { intros x hx. pose proof (fst (Rabs_def2 _ _ (hr x hx))) as E.
      assert (E2 : F x0 = - dl - dl) by (unfold dl; pose proof (Rhalf_sum (- F x0)); linarith).
      linarith. }
    (* bounds for [L_yy] and [L_yz] on [[a, b]] *)
    assert (cA : continuous_on (fun w => Lyy w (y w) (dy w)) a b)
      by (intros x t1 t2; exact (continuity_along Lyy cLyy y dy x (cy x) (hdy x t1 t2))).
    assert (cB : continuous_on (fun w => Lyz w (y w) (dy w)) a b)
      by (intros x t1 t2; exact (continuity_along Lyz cLyz y dy x (cy x) (hdy x t1 t2))).
    refine (Trunc_rec _ (continuous_on_Rabs_bound _ a b ab cA)). intros [B1 hB1].
    refine (Trunc_rec _ (continuous_on_Rabs_bound _ a b ab cB)). intros [B2 hB2].
    pose proof (Rle_trans _ _ _ (Rabs_pos _) (hB1 a (Rle_refl a) ab)) as B10.
    pose proof (Rle_trans _ _ _ (Rabs_pos _) (hB2 a (Rle_refl a) ab)) as B20.
    set (K := B1 + 2 * (B2 * B2) / dl).
    assert (K0 : 0 ≤ K).
    { assert (0 ≤ 2 * (B2 * B2) / dl)
        by exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) (Rle_0_sqr B2))
                    (Rlt_le_incl _ _ (Rinv_pos _ pdl))).
      unfold K. linarith. }
    (* an interval [[c, c + w]] inside [[a, b]] and within [r] of [x₀] *)
    pose proof (Rhalf_pos r pr) as r2.
    assert (ba : 0 < b - a) by linarith.
    pose proof (Rmin_l (r / 2) (b - a)) as w1. pose proof (Rmin_r (r / 2) (b - a)) as w2.
    pose proof (Rmin_pos _ _ r2 ba) as w0.
    set (w := Rmin (r / 2) (b - a)) in *.
    assert (Ic : {c : R & prod (prod (a ≤ c) (c + w ≤ b))
                   (forall x, c ≤ x -> x ≤ c + w -> Rdist x x0 < r)}).
    { pose proof (Rhalf_sum r) as rs.
      destruct (Rle_lt_dec (x0 + w) b) as [h | h].
      - exists x0. refine ((x1, h), fun x t1 t2 => _).
        unfold Rdist. refine (Rle_lt_trans _ _ _ (Rabs_le _ w _ _) _); linarith.
      - exists (b - w). refine ((_, _), fun x t1 t2 => _); [linarith | linarith |].
        unfold Rdist. refine (Rle_lt_trans _ _ _ (Rabs_le _ w _ _) _); linarith. }
    destruct Ic as [c [[ac cwb] hc]].
    set (d := c + w).
    (* the width of the ramps *)
    assert (J0 : 0 < 4 * (K * (b - a) + 1))
      by (pose proof (Rmult_le_pos _ _ K0 (Rlt_le_incl _ _ ba)); linarith).
    set (J := 4 * (K * (b - a) + 1)) in *.
    pose proof (Rhalf_pos w w0) as w3.
    pose proof (Rmin_l (w / 2) (dl / J)) as e1. pose proof (Rmin_r (w / 2) (dl / J)) as e2.
    pose proof (Rmin_pos _ _ w3 (Rdiv_pos _ _ pdl J0)) as pe.
    set (e := Rmin (w / 2) (dl / J)) in *.
    assert (hcd : c + e ≤ d - e) by (unfold d; pose proof (Rhalf_sum w); linarith).
    pose (eta := var_plateau c d e). pose (deta := var_plateau_deriv c d e).
    assert (db : d ≤ b) by exact cwb.
    pose proof (isvariation_plateau c d e pe hcd a b ac db) as he.
    pose proof (rise_top_pos c e pe) as m0.
    set (m := rise c e (c + e)) in *.
    set (M4 := m * m * (m * m)).
    assert (M40 : 0 < M4)
      by exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ m0 m0) (Rmult_lt_0_compat _ _ m0 m0)).
    (* the integrand of the second variation, pointwise *)
    assert (cE : forall x, continuity_pt eta x)
      by (intro x; exact (derivable_continuous_pt _ x _ (derivable_plateau c d e x))).
    assert (cD : forall x, continuity_pt deta x) by exact (continuity_plateau_deriv c d e).
    assert (cS : continuous_on (second_var_integrand Lyy Lyz Lzz y dy eta deta) a b).
    { intros x t1 t2. unfold second_var_integrand.
      refine (continuity_pt_plus _ _ x (continuity_pt_plus _ _ x _ _) _).
      - exact (continuity_pt_mult _ _ x (cA x t1 t2) (continuity_pt_mult _ _ x (cE x) (cE x))).
      - exact (continuity_pt_scal 2 _ x
                 (continuity_pt_mult _ _ x (cB x t1 t2) (continuity_pt_mult _ _ x (cE x) (cD x)))).
      - exact (continuity_pt_mult _ _ x (continuity_along Lzz cLzz y dy x (cy x) (hdy x t1 t2))
                 (continuity_pt_mult _ _ x (cD x) (cD x))). }
    pose (p2 := continuity_implies_RiemannInt _ a b ab cS).
    pose proof (second_variation_nonneg a b hab Lag Ly Lz Lyy Lyz Lzz hL hLy hLz cL cLy cLz
                  cLyy cLyz cLzz y dy hy hdy hmin eta deta he p2) as Q0.
    pose (T := fun x => K * M4 - dl / 2 * (deta x * deta x)).
    assert (cDD : forall x, continuity_pt (fun x => deta x * deta x) x)
      by (intro x; exact (continuity_pt_mult _ _ x (cD x) (cD x))).
    pose (pDD := fun u v (uv : u ≤ v) => continuity_implies_RiemannInt _ u v uv (fun x _ _ => cDD x)).
    assert (pT : Riemann_integrable T a b)
      by exact (continuity_implies_RiemannInt _ a b ab (fun x _ _ =>
                  continuity_pt_minus _ _ x (continuity_pt_const _ x)
                    (continuity_pt_scal _ _ x (cDD x)))).
    assert (ST : RiemannInt _ a b p2 ≤ RiemannInt T a b pT).
    { refine (RiemannInt_le _ _ a b p2 pT (fun x t1 t2 => _)).
      unfold second_var_integrand, T.
      set (A := Lyy x (y x) (dy x)). set (Bz := Lyz x (y x) (dy x)). set (C := Lzz x (y x) (dy x)).
      set (u := eta x). set (v := deta x).
      pose proof (Rle_0_sqr u) as u0. pose proof (Rle_0_sqr v) as v0.
      assert (iA : A * (u * u) ≤ B1 * (u * u))
        by exact (Rmult_le_compat_r _ _ _ u0 (Rle_trans _ _ _ (Rle_abs A) (hB1 x t1 t2))).
      assert (iB : Bz * (u * v) ≤ B2 * (Rabs u * Rabs v)).
      { rewrite <- Rabs_mult.
        exact (Rle_trans _ _ _ (Rle_abs _) (Rabs_mult_le _ _ _ _ (hB2 x t1 t2) (Rle_refl _))). }
      pose proof (cross_term_bound B2 u v dl pdl) as iY.
      assert (iC : C * (v * v) ≤ - dl * (v * v)).
      { destruct (Rle_lt_dec c x) as [cx | xc].
        - destruct (Rle_lt_dec x d) as [xd | dx].
          + refine (Rmult_le_compat_r _ _ _ v0 (Rlt_le_incl _ _ (Fneg x (hc x cx xd)))).
          + assert (v = 0) as -> by exact (plateau_deriv_out c d e pe hcd x
                                             (inr (Rlt_le_incl _ _ dx))).
            assert (z : C * (0 * 0) = - dl * (0 * 0)) by cring_paths. rewrite z. exact (Rle_refl _).
        - assert (v = 0) as -> by exact (plateau_deriv_out c d e pe hcd x
                                           (inl (Rlt_le_incl _ _ xc))).
          assert (z : C * (0 * 0) = - dl * (0 * 0)) by cring_paths. rewrite z. exact (Rle_refl _). }
      assert (iU : K * (u * u) ≤ K * M4)
        by exact (Rmult_le_compat_l _ _ _ K0 (sq_le_of_abs_le _ _ (plateau_abs c d e pe x))).
      assert (EK : K * (u * u) = B1 * (u * u) + 2 * (B2 * B2) / dl * (u * u))
        by (unfold K; cring_paths).
      linarith. }
    (* the integral of [T] *)
    assert (IT : RiemannInt T a b pT
                 = K * M4 * (b - a) - dl / 2 * RiemannInt _ a b (pDD a b ab)).
    { unfold T.
      rewrite (RiemannInt_minus (fun _ => K * M4) (fun x => dl / 2 * (deta x * deta x)) a b
                 (Riemann_integrable_const _ a b ab)
                 (Riemann_integrable_scal _ _ a b (pDD a b ab)) pT).
      rewrite RiemannInt_const, (RiemannInt_scal _ _ a b (pDD a b ab)). reflexivity. }
    (* [∫ₐᵇ η'² ≥ ∫_c^(c+ε) η'² ≥ m⁴ / ε] *)
    assert (ce : c ≤ c + e) by linarith.
    assert (ceb : c + e ≤ b) by (unfold d in db; linarith).
    assert (cb : c ≤ b) by linarith.
    assert (ID : M4 / e ≤ RiemannInt _ a b (pDD a b ab)).
    { rewrite <- (RiemannInt_Chasles _ a c b (pDD a c ac) (pDD c b cb)).
      rewrite <- (RiemannInt_Chasles _ c (c + e) b (pDD c (c + e) ce) (pDD (c + e) b ceb)).
      pose proof (plateau_deriv_sq c d e pe hcd (pDD c (c + e) ce)) as P.
      assert (NN : forall u v (uv : u ≤ v), 0 ≤ RiemannInt _ u v (pDD u v uv)).
      { intros u v uv.
        pose proof (RiemannInt_le (fun _ => 0) _ u v (Riemann_integrable_const 0 u v uv)
                      (pDD u v uv) (fun x _ _ => Rle_0_sqr (deta x))) as L.
        rewrite RiemannInt_const in L. assert (z : 0 * (v - u) = 0) by cring_paths.
        rewrite z in L. exact L. }
      pose proof (NN a c ac) as P1. pose proof (NN (c + e) b ceb) as P2.
      change (M4 / e ≤ RiemannInt (fun x => deta x * deta x) c (c + e) (pDD c (c + e) ce)) in P.
      linarith. }
    (* [K m⁴ (b - a) < (δ / 2) (m⁴ / ε)] *)
    assert (eJ : e * J ≤ dl).
    { refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ J0) e2) _).
      refine (Rle_rewrite_l _ (Rle_refl dl)). cfield_paths. repeat split; positivity. }
    assert (G1 : M4 / e * (e * J) ≤ M4 / e * dl)
      by exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rdiv_pos _ _ M40 pe)) eJ).
    assert (G2 : M4 / e * (e * J) = 4 * (M4 * (K * (b - a))) + 4 * M4)
      by (unfold J; cfield_paths; repeat split; positivity).
    assert (G3 : 0 ≤ M4 * (K * (b - a)))
      by exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ M40) (Rmult_le_pos _ _ K0 (Rlt_le_incl _ _ ba))).
    assert (G4 : dl / 2 * (M4 / e) ≤ dl / 2 * RiemannInt _ a b (pDD a b ab))
      by exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rhalf_pos dl pdl)) ID).
    assert (G5 : K * M4 * (b - a) = M4 * (K * (b - a))) by cring_paths.
    assert (G6 : dl / 2 * (M4 / e) * 2 = M4 / e * dl)
      by (cfield_paths; repeat split; positivity).
    rewrite IT in ST. linarith.
  Qed.

End Legendre.

End Classical.
