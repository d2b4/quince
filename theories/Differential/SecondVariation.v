(** The second variation of the action, nonnegative at a minimum. A Lagrangian [L x u z] has
    partials [L_y], [L_z] in its two last slots, and these have partials in turn: [L_y] has
    [(L_yy, L_yz)] and [L_z] has [(L_yz, L_zz)] ([HasDeriv2]), the mixed partial given once.
    All six are jointly continuous in their three slots ([cont3_at]).

    - [second_var_integrand]: [L_yy η² + 2 L_yz η η' + L_zz η'²] along [y], [y'].
    - [first_variation_at]: the action of [y + s η] has, at every [s], the derivative
      [∫ₐᵇ (L_y η + L_z η')] along [y + s η], [y' + s η'] (Liberzon (2.14), at every [s] rather
      than at [0]).
    - [first_variation_deriv]: that derivative in turn has, at [s = 0], the derivative
      [∫ₐᵇ (L_yy η² + 2 L_yz η η' + L_zz η'²)], the second variation; Liberzon's
      [δ²J (η)] of (2.57) is half of it. Along a line, [L_y] and [L_z] have the derivatives
      [L_yy η + L_yz η'] and [L_yz η + L_zz η'] ([deriv2_line]), and section 5's
      differentiation under the integral sign applies again.
    - [second_deriv_min]: if [f' = df] everywhere, [df] has the derivative [q] at [0], and
      [f] is least at [0] near [0], then [q ≥ 0]. Otherwise [df 0 = 0] and [df < 0] just right
      of [0], and the mean value theorem makes [f s < f 0].
    - [second_variation_nonneg]: if [y] minimises the action locally along every variation,
      the second variation is nonnegative along every variation: Liberzon's [δ²J ≥ 0] from
      (1.40), p. 47, in (2.57)'s form. His (2.61) is the same after the mixed term is
      integrated by parts, which needs [d/dx L_yz], so it is not stated here.

    The curve [y] is differentiable on all of [R] with [y'] continuous on [[a, b]], as in
    Differential/EulerLagrange. Excluded middle enters through section 5's integral and the
    mean value theorem, as a section hypothesis.

    Original; D. Liberzon, *Calculus of Variations and Optimal Control Theory*, the author's
    preliminary copy of the Princeton book, 2.6, pp. 46–48, (2.57) and (2.61), read in the
    author's PDF (dated August 9, 2011) on 2026-11-07, p. 47 and p. 48 rendered.

    Legendre's condition, which follows, is in Differential/Legendre.

    Contents:
    1. The second variation's integrand
    2. A second-derivative test
    3. The first variation at every point, and its derivative
    4. The second variation at a minimum

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity Derivatives ExtremeValue
  Integral IntegralLinear IntegralContinuous Rolle MeanValue ParamContinuity
  JointContinuity ParamDerivative.
From Quince.Differential Require Import FundamentalLemma Lagrangian.
Local Open Scope hierarchy_scope.

(** * 1. The second variation's integrand *)

(** [L_yy η² + 2 L_yz η η' + L_zz η'²] along [y] with derivative [dy]. *)
Definition second_var_integrand (Lyy Lyz Lzz : R -> R -> R -> R) (y dy eta deta : R -> R)
  (x : R) : R
  := Lyy x (y x) (dy x) * (eta x * eta x) + 2 * (Lyz x (y x) (dy x) * (eta x * deta x))
     + Lzz x (y x) (dy x) * (deta x * deta x).

(** For [L = z²] it is [2 η'²]. *)
Example second_var_integrand_sq `{ua : Univalence} (y dy eta deta : R -> R) (x : R)
  : second_var_integrand (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 2) y dy eta deta x
    = 2 * (deta x * deta x).
Proof. unfold second_var_integrand. cring_paths. Qed.

(** * 2. A second-derivative test *)

Lemma second_deriv_min `{lem : ExcludedMiddle} `{ua : Univalence} (f df : R -> R) (q d : R)
  (hf : forall s, derivable_pt_lim f s (df s)) (hq : derivable_pt_lim df 0 q) (pd : 0 < d)
  (hmin : forall s, Rabs s < d -> f 0 ≤ f s)
  : 0 ≤ q.
Proof.
  assert (z : df 0 = 0)
    by exact (deriv_local_min f 0 (df 0) d (hf 0) pd
                (fun s hs => hmin s (Rlt_rewrite_l (Rdist_0_r s) hs))).
  destruct (Rle_lt_dec 0 q) as [ok | nq]; [exact ok |]. apply Empty_rec.
  assert (pq : 0 < - q) by linarith.
  refine (Trunc_rec _ (hq (- q) pq)). intros [e [pe he]].
  (* [df] is negative on [(0, e)] *)
  assert (N : forall h, 0 < h -> h < e -> df h < 0).
  { intros h h0 he'.
    assert (nh : h <> 0) by (intro E; rewrite E in h0; exact (Rlt_irrefl 0 h0)).
    assert (dh : Rdist h 0 < e)
      by (rewrite Rdist_0_r, (Rabs_pos_eq _ (Rlt_le_incl _ _ h0)); exact he').
    pose proof (he h nh dh) as E. cbn beta in E.
    assert (e0 : 0 + h = h) by cring_paths. rewrite e0, z in E.
    unfold Rdist in E. pose proof (fst (Rabs_def2 _ _ E)) as E1.
    assert (E2 : (df h - 0) / h < 0) by linarith.
    assert (E3 : df h = - ((- ((df h - 0) / h)) * h))
      by (cfield_paths; repeat split; positivity).
    rewrite E3. assert (P : 0 < (- ((df h - 0) / h)) * h)
      by (refine (Rmult_lt_0_compat _ _ _ h0); linarith).
    linarith. }
  pose proof (Rmin_l d e) as M1. pose proof (Rmin_r d e) as M2.
  pose proof (Rmin_pos _ _ pd pe) as M0.
  set (m := Rmin d e) in *.
  pose proof (Rhalf_pos m M0) as s0. pose proof (Rhalf_sum m) as sm.
  set (s := m / 2) in *.
  assert (cf : continuous_on f 0 s)
    by (intros x _ _; exact (derivable_continuous_pt f x _ (hf x))).
  refine (Trunc_rec _ (MVT f 0 s s0 cf (fun x _ _ => (df x; hf x)))).
  intros [c [[c0 cs] hc]].
  pose proof (uniqueness_limite f c _ _ (hf c) hc) as U.
  pose proof (N c c0 ltac:(linarith)) as Nc. rewrite U in Nc.
  assert (F : f s - f 0 = ((f s - f 0) * / (s - 0)) * (s - 0)) by (cfield_paths; repeat split; first [positivity | apply Rlt_neq; assumption | apply Rlt_neq; linarith]).
  assert (P : 0 < (- ((f s - f 0) * / (s - 0))) * (s - 0))
    by (refine (Rmult_lt_0_compat _ _ _ _); linarith).
  pose proof (hmin s ltac:(rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ s0)); linarith)) as Ms.
  assert (G : f s - f 0 < 0) by (rewrite F; linarith).
  linarith.
Qed.

(** For [f = s²], with [f' = 2 s] and [q = 2]. *)
Example second_deriv_min_sq `{lem : ExcludedMiddle} `{ua : Univalence} : (0 : R) ≤ 2.
Proof.
  refine (second_deriv_min (fun s => s * s) (fun s => 2 * s) 2 1 _ _ Rlt_0_1 _).
  - intro s. refine (transport (derivable_pt_lim _ s) _
                       (derivable_pt_lim_mult _ _ s 1 1 (derivable_pt_lim_id s)
                          (derivable_pt_lim_id s))).
    cring_paths.
  - refine (transport (derivable_pt_lim _ 0) _ (derivable_pt_lim_scal 2 _ 0 1
                                                   (derivable_pt_lim_id 0))).
    cring_paths.
  - intros s _. assert (e : (0 : R) * 0 = 0) by cring_paths. rewrite e.
    exact (Rle_0_sqr s).
Qed.

Section SecondVariation.

  Context (a b : R) (hab : a < b) (Lag Ly Lz Lyy Lyz Lzz : R -> R -> R -> R).

  (** * 3. The first variation at every point, and its derivative *)

  Section Along.

    Context (y dy : R -> R) (eta deta : R -> R).

    (** The integrand of the first variation along [y + s η]. *)
    Local Definition fv (s x : R) : R
      := Ly x (y x + s * eta x) (dy x + s * deta x) * eta x
         + Lz x (y x + s * eta x) (dy x + s * deta x) * deta x.

    (** Its derivative in [s]. *)
    Local Definition fv' (s x : R) : R
      := (Lyy x (y x + s * eta x) (dy x + s * deta x) * eta x
          + Lyz x (y x + s * eta x) (dy x + s * deta x) * deta x) * eta x
         + (Lyz x (y x + s * eta x) (dy x + s * deta x) * eta x
            + Lzz x (y x + s * eta x) (dy x + s * deta x) * deta x) * deta x.

    Local Definition ce `{lem : ExcludedMiddle} `{ua : Univalence}
        (he : IsVariation a b eta deta) (x : R) : continuity_pt eta x
      := derivable_continuous_pt eta x _ (fst (fst he) x).

    Local Definition cy `{lem : ExcludedMiddle} `{ua : Univalence}
        (hy : forall x, derivable_pt_lim y x (dy x))
        (x : R) : continuity_pt y x := derivable_continuous_pt y x _ (hy x).

    Local Lemma cont2_fv `{lem : ExcludedMiddle} `{ua : Univalence}
        (cLy : forall x u z, cont3_at Ly x u z) (cLz : forall x u z, cont3_at Lz x u z)
        (hy : forall x, derivable_pt_lim y x (dy x)) (hdy : continuous_on dy a b)
        (he : IsVariation a b eta deta) (t x : R) (x1 : a ≤ x) (x2 : x ≤ b) : cont2_at fv t x.
    Proof.
      pose proof (snd (fst he) x x1 x2) as cd.
      refine (cont2_plus _ _ t x (cont2_mult _ _ t x _ _) (cont2_mult _ _ t x _ _)).
      - exact (cont2_along Ly cLy y dy eta deta t x (cy hy x) (hdy x x1 x2) (ce he x) cd).
      - exact (cont2_comp eta _ t x (cont2_snd t x) (ce he x)).
      - exact (cont2_along Lz cLz y dy eta deta t x (cy hy x) (hdy x x1 x2) (ce he x) cd).
      - exact (cont2_comp deta _ t x (cont2_snd t x) cd).
    Qed.

    Local Lemma cont2_fv' `{lem : ExcludedMiddle} `{ua : Univalence}
        (cLyy : forall x u z, cont3_at Lyy x u z) (cLyz : forall x u z, cont3_at Lyz x u z)
        (cLzz : forall x u z, cont3_at Lzz x u z) (hy : forall x, derivable_pt_lim y x (dy x))
        (hdy : continuous_on dy a b) (he : IsVariation a b eta deta)
        (t x : R) (x1 : a ≤ x) (x2 : x ≤ b) : cont2_at fv' t x.
    Proof.
      pose proof (snd (fst he) x x1 x2) as cd.
      pose proof (cont2_comp eta _ t x (cont2_snd t x) (ce he x)) as E.
      pose proof (cont2_comp deta _ t x (cont2_snd t x) cd) as D.
      pose proof (cont2_along Lyy cLyy y dy eta deta t x (cy hy x) (hdy x x1 x2) (ce he x) cd) as A1.
      pose proof (cont2_along Lyz cLyz y dy eta deta t x (cy hy x) (hdy x x1 x2) (ce he x) cd) as A2.
      pose proof (cont2_along Lzz cLzz y dy eta deta t x (cy hy x) (hdy x x1 x2) (ce he x) cd) as A3.
      refine (cont2_plus _ _ t x (cont2_mult _ _ t x _ E) (cont2_mult _ _ t x _ D)).
      - exact (cont2_plus _ _ t x (cont2_mult _ _ t x A1 E) (cont2_mult _ _ t x A2 D)).
      - exact (cont2_plus _ _ t x (cont2_mult _ _ t x A2 E) (cont2_mult _ _ t x A3 D)).
    Qed.

    (** Every slice of the first variation's integrand is integrable. *)
    Definition fv_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
        (cLy : forall x u z, cont3_at Ly x u z) (cLz : forall x u z, cont3_at Lz x u z)
        (hy : forall x, derivable_pt_lim y x (dy x)) (hdy : continuous_on dy a b)
        (he : IsVariation a b eta deta) (s : R) : Riemann_integrable (fv s) a b
      := continuity_implies_RiemannInt _ a b (Rlt_le_incl _ _ hab)
           (fun x x1 x2 => cont2_slice _ s x (cont2_fv cLy cLz hy hdy he s x x1 x2)).

    Theorem first_variation_at `{lem : ExcludedMiddle} `{ua : Univalence}
        (hL : forall x u z, HasDeriv2 (Lag x) u z (Ly x u z) (Lz x u z))
        (cLy : forall x u z, cont3_at Ly x u z) (cLz : forall x u z, cont3_at Lz x u z)
        (hy : forall x, derivable_pt_lim y x (dy x)) (hdy : continuous_on dy a b)
        (he : IsVariation a b eta deta)
      (pr : forall s, Riemann_integrable
              (fun x => Lag x (y x + s * eta x) (dy x + s * deta x)) a b)
      (s0 : R)
      : derivable_pt_lim
          (fun s => action Lag a b (fun x => y x + s * eta x) (fun x => dy x + s * deta x) (pr s))
          s0 (RiemannInt (fv s0) a b (fv_integrable cLy cLz hy hdy he s0)).
    Proof.
      exact (param_derivative (fun s x => Lag x (y x + s * eta x) (dy x + s * deta x)) fv a b s0 1
               (Rlt_le_incl _ _ hab) Rlt_0_1
               (fun x t _ _ _ => deriv2_line (Lag x) (y x) (dy x) (eta x) (deta x) t _ _
                                   (hL x _ _))
               (fun x x1 x2 => (cont2_fv cLy cLz hy hdy he) s0 x x1 x2) pr (fv_integrable cLy cLz hy hdy he s0)).
    Qed.

    Theorem first_variation_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
        (hLy : forall x u z, HasDeriv2 (Ly x) u z (Lyy x u z) (Lyz x u z))
        (hLz : forall x u z, HasDeriv2 (Lz x) u z (Lyz x u z) (Lzz x u z))
        (cLy : forall x u z, cont3_at Ly x u z) (cLz : forall x u z, cont3_at Lz x u z)
        (cLyy : forall x u z, cont3_at Lyy x u z) (cLyz : forall x u z, cont3_at Lyz x u z)
        (cLzz : forall x u z, cont3_at Lzz x u z) (hy : forall x, derivable_pt_lim y x (dy x))
        (hdy : continuous_on dy a b) (he : IsVariation a b eta deta)
      (p2 : Riemann_integrable (second_var_integrand Lyy Lyz Lzz y dy eta deta) a b)
      : derivable_pt_lim (fun s => RiemannInt (fv s) a b (fv_integrable cLy cLz hy hdy he s)) 0
          (RiemannInt (second_var_integrand Lyy Lyz Lzz y dy eta deta) a b p2).
    Proof.
      assert (hd : forall x t, derivable_pt_lim (fun s => fv s x) t (fv' t x)).
      { intros x t.
        pose proof (derivable_pt_lim_mult _ _ t _ _
                      (deriv2_line (Ly x) (y x) (dy x) (eta x) (deta x) t _ _ (hLy x _ _))
                      (derivable_pt_lim_const (eta x) t)) as D1.
        pose proof (derivable_pt_lim_mult _ _ t _ _
                      (deriv2_line (Lz x) (y x) (dy x) (eta x) (deta x) t _ _ (hLz x _ _))
                      (derivable_pt_lim_const (deta x) t)) as D2.
        refine (transport (derivable_pt_lim _ t) _ (derivable_pt_lim_plus _ _ t _ _ D1 D2)).
        unfold fv'. cring_paths. }
      pose (pg := continuity_implies_RiemannInt (fv' 0) a b (Rlt_le_incl _ _ hab)
                    (fun x x1 x2 => cont2_slice _ 0 x (cont2_fv' cLyy cLyz cLzz hy hdy he 0 x x1 x2))).
      pose proof (param_derivative fv fv' a b 0 1 (Rlt_le_incl _ _ hab) Rlt_0_1
                    (fun x t _ _ _ => hd x t) (fun x x1 x2 => (cont2_fv' cLyy cLyz cLzz hy hdy he) 0 x x1 x2)
                    (fv_integrable cLy cLz hy hdy he) pg) as D.
      refine (transport _ _ D).
      apply RiemannInt_ext. intro x. unfold fv', second_var_integrand.
      assert (e1 : y x + 0 * eta x = y x) by cring_paths.
      assert (e2 : dy x + 0 * deta x = dy x) by cring_paths.
      rewrite e1, e2. cring_paths.
    Qed.

  End Along.

  (** * 4. The second variation at a minimum *)

  Theorem second_variation_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (hL : forall x u z, HasDeriv2 (Lag x) u z (Ly x u z) (Lz x u z))
      (hLy : forall x u z, HasDeriv2 (Ly x) u z (Lyy x u z) (Lyz x u z))
      (hLz : forall x u z, HasDeriv2 (Lz x) u z (Lyz x u z) (Lzz x u z))
      (cL : forall x u z, cont3_at Lag x u z) (cLy : forall x u z, cont3_at Ly x u z)
      (cLz : forall x u z, cont3_at Lz x u z) (cLyy : forall x u z, cont3_at Lyy x u z)
      (cLyz : forall x u z, cont3_at Lyz x u z) (cLzz : forall x u z, cont3_at Lzz x u z)
      (y dy : R -> R) (hy : forall x, derivable_pt_lim y x (dy x))
    (hdy : continuous_on dy a b)
    (hmin : forall eta deta, IsVariation a b eta deta
            -> merely {d : R & prod (0 < d) (forall s, Rabs s < d -> forall p0 p1,
                 action Lag a b y dy p0
                 ≤ action Lag a b (fun x => y x + s * eta x) (fun x => dy x + s * deta x) p1)})
    (eta deta : R -> R) (he : IsVariation a b eta deta)
    (p2 : Riemann_integrable (second_var_integrand Lyy Lyz Lzz y dy eta deta) a b)
    : 0 ≤ RiemannInt (second_var_integrand Lyy Lyz Lzz y dy eta deta) a b p2.
  Proof.
    pose proof (Rlt_le_incl _ _ hab) as ab.
    pose proof (ce eta deta he) as cex. pose proof (cy y dy hy) as cyx.
    pose (pr := fun s => continuity_implies_RiemannInt _ a b ab
                  (fun x x1 x2 => cont2_slice _ s x (cont2_along Lag cL y dy eta deta s x (cyx x)
                                   (hdy x x1 x2) (cex x) (snd (fst he) x x1 x2)))).
    refine (Trunc_rec _ (hmin eta deta he)). intros [d [pd hd]].
    refine (second_deriv_min _ _ _ d (first_variation_at y dy eta deta hL cLy cLz hy hdy he pr)
              (first_variation_deriv y dy eta deta hLy hLz cLy cLz cLyy cLyz cLzz hy hdy he p2) pd (fun s hs => _)).
    pose (p0 := continuity_implies_RiemannInt (fun x => Lag x (y x) (dy x)) a b ab
                  (fun x x1 x2 => continuity_along Lag cL y dy x (cyx x) (hdy x x1 x2))).
    refine (Rle_rewrite_l _ (hd s hs p0 (pr s))).
    unfold action. apply RiemannInt_ext. intro x.
    assert (e1 : y x + 0 * eta x = y x) by cring_paths.
    assert (e2 : dy x + 0 * deta x = dy x) by cring_paths.
    rewrite e1, e2. reflexivity.
  Qed.

End SecondVariation.
