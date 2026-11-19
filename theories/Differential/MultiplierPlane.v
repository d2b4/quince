(** The Lagrange multiplier rule in the plane, under weak hypotheses. Let [Ψ] and [G] be functions
    of [(α, β)] with derivatives [(p_α, p_β)] and [(q_α, q_β)] at [(0, 0)] in the sense of
    [HasDeriv2], with [q_β ≠ 0], and with [G] continuous in [β] for each [α]. If [Ψ] is least at
    [(0, 0)] among the points near [(0, 0)] where [G = G (0, 0)], then
    [p_α q_β = p_β q_α] ([multiplier_plane]): the gradients of [Ψ] and [G] at [(0, 0)] are
    parallel.

    Nothing is assumed of [G] away from [(0, 0)] beyond continuity in [β], so the implicit
    function theorem is not available; the intermediate value theorem replaces it. For
    [q_β > 0] and [K = 2 (|q_α| + 1) / q_β], the derivative at [(0, 0)] makes
    [G (α, K |α|) ≥ G (0, 0) ≥ G (α, -K |α|)] for small [α], so the level set has a point
    [β] with [|β| ≤ K |α|] over each small [α], and there [|q_α α + q_β β|] is small against
    [|α|] ([level_point]). At such points [0 ≤ Ψ (α, β) - Ψ (0, 0)] is
    [(p_α - p_β q_α / q_β) α] up to a term small against [|α|]; taking [α] of both signs forces
    the coefficient to vanish.

    Original; the rule is D. Liberzon, *Calculus of Variations and Optimal Control Theory*, the
    author's preliminary copy of the Princeton book, 1.2.2, pp. 9–11, in two variables. This
    proof, through the intermediate value theorem, is not the book's.

    Differential/LagrangeMultiplier applies it to functionals.

    Contents:
    1. Derivatives at the origin
    2. Points of the level set
    3. The multiplier rule

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle
  MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity ExtremeValue IntermediateValue.
From Quince.Differential Require Import Lagrangian.
Local Open Scope hierarchy_scope.

(** * 1. Derivatives at the origin *)

Lemma hasderiv2_origin `{lem : ExcludedMiddle} `{ua : Univalence}
    (F : R -> R -> R) (p q : R) (hF : HasDeriv2 F 0 0 p q) (eps : R)
  (pe : 0 < eps)
  : merely {d : R & prod (0 < d) (forall h k, Rabs h < d -> Rabs k < d
      -> Rabs (F h k - F 0 0 - (p * h + q * k)) ≤ eps * (Rabs h + Rabs k))}.
Proof.
  refine (Trunc_functor (-1) _ (hF eps pe)). intros [d [pd hd]].
  exists d. refine (pd, fun h k hh hk => _).
  pose proof (hd h k hh hk) as E.
  assert (e1 : 0 + h = h) by cring_paths. assert (e2 : 0 + k = k) by cring_paths.
  rewrite e1, e2 in E. exact E.
Qed.

Lemma hasderiv2_opp `{lem : ExcludedMiddle} `{ua : Univalence}
    (F : R -> R -> R) (u z p q : R) (hF : HasDeriv2 F u z p q)
  : HasDeriv2 (fun s t => - F s t) u z (- p) (- q).
Proof.
  intros eps pe. refine (Trunc_functor (-1) _ (hF eps pe)). intros [d [pd hd]].
  exists d. refine (pd, fun h k hh hk => _).
  assert (E : - F (u + h) (z + k) - - F u z - (- p * h + - q * k)
              = - (F (u + h) (z + k) - F u z - (p * h + q * k))) by cring_paths.
  rewrite E, Rabs_Ropp. exact (hd h k hh hk).
Qed.

Example hasderiv2_opp_linear `{lem : ExcludedMiddle} `{ua : Univalence} (c e : R)
  : HasDeriv2 (fun s t => - (c * s + e * t)) 0 0 (- c) (- e)
  := hasderiv2_opp _ 0 0 c e (hasderiv2_linear c e 0 0).

Lemma abs_bound_lo `{lem : ExcludedMiddle} `{ua : Univalence} (X Y : R) (h : Rabs X ≤ Y) : - Y ≤ X.
Proof. pose proof (Rle_abs (- X)) as A. rewrite Rabs_Ropp in A. linarith. Qed.

Lemma abs_bound_hi `{lem : ExcludedMiddle} `{ua : Univalence} (X Y : R) (h : Rabs X ≤ Y) : X ≤ Y.
Proof. pose proof (Rle_abs X). linarith. Qed.

(** * 2. Points of the level set *)

Section Level.

  Context (G : R -> R -> R) (qa qb : R) (hq : 0 < qb).

  (** The slope of the cone the level set stays in. *)
  Definition level_slope `{lem : ExcludedMiddle} `{ua : Univalence} : R := 2 * (Rabs qa + 1) / qb.

  Local Notation K := level_slope.

  Example level_slope_value `{lem : ExcludedMiddle} `{ua : Univalence} : qa = 0 -> qb = 1 -> K = 2.
  Proof.
    intros e0 e1. unfold level_slope. rewrite e0, e1, Rabs_R0. cfield_paths.
  Qed.

  Lemma level_slope_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < K.
  Proof.
    unfold level_slope. pose proof (Rabs_pos qa).
    assert (t : 0 < 2 * (Rabs qa + 1)) by linarith. exact (Rdiv_pos _ _ t hq).
  Qed.

  Lemma level_point `{lem : ExcludedMiddle} `{ua : Univalence}
      (hG : HasDeriv2 G 0 0 qa qb) (hc : forall al be, continuity_pt (G al) be)
      (e1 : R) (pe1 : 0 < e1) (he1 : e1 * (1 + K) ≤ 1)
    : merely {s : R & prod (0 < s) (forall al, Rabs al < s
        -> {be : R & prod (prod (Rabs be ≤ K * Rabs al) (G al be = G 0 0))
                       (Rabs (qa * al + qb * be) ≤ e1 * (1 + K) * Rabs al)})}.
  Proof.
    pose proof level_slope_pos as K0.
    assert (qbK : qb * K = 2 * (Rabs qa + 1))
      by (unfold level_slope; cfield_paths; repeat split; positivity).
    refine (Trunc_functor (-1) _ (hasderiv2_origin G qa qb hG e1 pe1)). intros [d [pd hd]].
    assert (pK1 : 0 < K + 1) by linarith.
    exists (d / (K + 1)). refine (Rdiv_pos _ _ pd pK1, fun al hal => _).
    pose proof (Rabs_pos al) as a0. pose proof (Rabs_pos qa) as q0.
    set (A := Rabs al) in *.
    assert (dK : d / (K + 1) * (K + 1) = d) by (cfield_paths; repeat split; positivity).
    assert (AK : A * (K + 1) < d) by (rewrite <- dK; exact (Rmult_lt_compat_r _ _ _ pK1 hal)).
    assert (AKp : 0 ≤ A * K) by exact (Rmult_le_pos _ _ a0 (Rlt_le_incl _ _ K0)).
    assert (AKe : A * (K + 1) = A * K + A) by cring_paths.
    assert (Ad : A < d) by linarith.
    set (r := K * A).
    assert (rA : r = A * K) by (unfold r; cring_paths).
    assert (r0 : 0 ≤ r) by linarith.
    assert (rd : Rabs r < d) by (rewrite (Rabs_pos_eq _ r0); linarith).
    assert (rd' : Rabs (- r) < d) by (rewrite Rabs_Ropp; exact rd).
    (* the error terms are at most [A] *)
    assert (EB : e1 * (1 + K) * A ≤ A).
    { pose proof (Rmult_le_compat_r _ _ _ a0 he1) as X.
      assert (e : 1 * A = A) by cring_paths. rewrite e in X. exact X. }
    assert (ER : e1 * (A + r) = e1 * (1 + K) * A) by (rewrite rA; cring_paths).
    assert (QA : - (Rabs qa * A) ≤ qa * al).
    { pose proof (Rle_abs (- (qa * al))) as X. rewrite Rabs_Ropp, Rabs_mult in X. linarith. }
    assert (QA' : qa * al ≤ Rabs qa * A).
    { pose proof (Rle_abs (qa * al)) as X. rewrite Rabs_mult in X. exact X. }
    assert (QR : qb * r = 2 * (Rabs qa * A) + 2 * A).
    { assert (X : qb * r = qb * K * A) by (unfold r; cring_paths).
      rewrite X, qbK. cring_paths. }
    assert (qA0 : 0 ≤ Rabs qa * A) by exact (Rmult_le_pos _ _ q0 a0).
    pose proof (hd al r Ad rd) as Er.
    pose proof (hd al (- r) Ad rd') as Em.
    rewrite (Rabs_pos_eq _ r0) in Er. rewrite Rabs_Ropp, (Rabs_pos_eq _ r0) in Em.
    rewrite ER in Er, Em.
    pose proof (abs_bound_lo _ _ Er) as Er1. pose proof (abs_bound_hi _ _ Em) as Em1.
    pose (f := fun be => G al be - G 0 0).
    assert (cf : continuous_on f (- r) r)
      by (intros t _ _; exact (continuity_pt_minus _ _ t (hc al t) (continuity_pt_const _ t))).
    assert (fa : f (- r) ≤ 0) by (unfold f; linarith).
    assert (fb : 0 ≤ f r) by (unfold f; linarith).
    destruct (ivt_zero f (- r) r ltac:(linarith) cf fa fb) as [c [[c1 c2] fc]].
    exists c. unfold f in fc.
    assert (Gc : G al c = G 0 0) by linarith.
    assert (cr : Rabs c ≤ r) by exact (Rabs_le _ _ c1 c2).
    refine ((cr, Gc), _).
    pose proof (hd al c Ad (Rle_lt_trans _ _ _ cr (Rlt_rewrite_l (Rabs_pos_eq _ r0) rd))) as Ec.
    rewrite Gc in Ec.
    assert (e : G 0 0 - G 0 0 - (qa * al + qb * c) = - (qa * al + qb * c)) by cring_paths.
    rewrite e, Rabs_Ropp in Ec.
    refine (Rle_trans _ _ _ Ec _). rewrite <- ER.
    refine (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pe1) _). unfold A. linarith.
  Qed.

End Level.

(** * 3. The multiplier rule *)

Section Rule.

  Context (Psi G : R -> R -> R) (pa pb qa qb : R).

  Lemma multiplier_plane_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (hP : HasDeriv2 Psi 0 0 pa pb) (hc : forall al be, continuity_pt (G al) be)
      (hmin : merely {d : R & prod (0 < d) (forall al be, Rabs al < d -> Rabs be < d
              -> G al be = G 0 0 -> Psi 0 0 ≤ Psi al be)})
      (hq : 0 < qb) (hG : HasDeriv2 G 0 0 qa qb) : pa * qb = pb * qa.
  Proof.
    set (D := pa * qb - pb * qa).
    assert (D0 : D = 0).
    { apply Rabs_eq_0. destruct (Rle_lt_dec (Rabs D) 0) as [z | pD].
      { exact (Rle_antisym _ _ z (Rabs_pos D)). }
      apply Empty_rec.
      pose proof (level_slope_pos qa qb hq) as K0.
      set (K := level_slope qa qb) in *.
      pose proof (Rabs_pos pb) as b0.
      assert (pK1 : 0 < 1 + K) by linarith.
      set (M := (Rabs pb + qb + 1) * (1 + K)).
      assert (M1 : 0 < Rabs pb + qb + 1) by linarith.
      assert (M0 : 0 < M) by exact (Rmult_lt_0_compat _ _ M1 pK1).
      assert (M2 : 0 < 2 * M) by linarith.
      assert (DM : 0 < Rabs D / (2 * M)) by exact (Rdiv_pos _ _ pD M2).
      pose proof (Rmin_l (/ (1 + K)) (Rabs D / (2 * M))) as m1.
      pose proof (Rmin_r (/ (1 + K)) (Rabs D / (2 * M))) as m2.
      pose proof (Rmin_pos _ _ (Rinv_pos _ pK1) DM) as pe.
      set (e := Rmin (/ (1 + K)) (Rabs D / (2 * M))) in *.
      assert (he : e * (1 + K) ≤ 1).
      { refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pK1) m1) _).
        refine (Rle_rewrite_l _ (Rle_refl 1)). cfield_paths. repeat split; positivity. }
      assert (Me : M * e ≤ Rabs D / 2).
      { refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ M0) m2) _).
        refine (Rle_rewrite_l _ (Rle_refl _)). cfield_paths. repeat split; positivity. }
      refine (Trunc_rec _ (level_point G qa qb hq hG hc e pe he)). intros [s [ps hs]].
      refine (Trunc_rec _ (hasderiv2_origin Psi pa pb hP e pe)). intros [d2 [pd2 hd2]].
      refine (Trunc_rec _ hmin). intros [d [pd hd]].
      pose proof (Rmin_l s (Rmin d2 d)) as t1. pose proof (Rmin_r s (Rmin d2 d)) as t2.
      pose proof (Rmin_l d2 d) as t3. pose proof (Rmin_r d2 d) as t4.
      pose proof (Rmin_pos _ _ ps (Rmin_pos _ _ pd2 pd)) as t0.
      set (t' := Rmin s (Rmin d2 d)) in *.
      assert (tt : 0 < t' / (1 + K)) by exact (Rdiv_pos _ _ t0 pK1).
      set (t := t' / (1 + K)) in *.
      assert (tK : t * (1 + K) = t') by (unfold t; cfield_paths; repeat split; positivity).
      assert (Kt0 : 0 ≤ K * t) by exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ K0) (Rlt_le_incl _ _ tt)).
      assert (tlt : t < t')
        by (pose proof (Rmult_lt_0_compat _ _ tt K0);
            assert (t * (1 + K) = t + t * K) by cring_paths; linarith).
      (* one side: [0 ≤ D α + |D| t / 2] when [|α| = t] *)
      assert (S : forall al, Rabs al = t -> 0 ≤ D * al + Rabs D * t / 2).
      { intros al ha.
        assert (hs' : Rabs al < s) by (rewrite ha; linarith).
        destruct (hs al hs') as [be [[hb hG0] hZ]].
        rewrite ha in hb, hZ.
        assert (KtE : K * t + t = t') by (rewrite <- tK; cring_paths).
        assert (b1 : Rabs be < d2) by linarith. assert (b2 : Rabs be < d) by linarith.
        assert (a1 : Rabs al < d2) by (rewrite ha; linarith).
        assert (a2 : Rabs al < d) by (rewrite ha; linarith).
        pose proof (hd al be a2 b2 hG0) as P0.
        pose proof (abs_bound_hi _ _ (hd2 al be a1 b1)) as P1. rewrite ha in P1.
        set (W := e * (1 + K) * t) in *.
        assert (B1 : e * (t + Rabs be) ≤ W).
        { unfold W. assert (X : e * (1 + K) * t = e * (t + K * t)) by cring_paths. rewrite X.
          refine (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pe) _). linarith. }
        assert (L1 : 0 ≤ pa * al + pb * be + W) by linarith.
        pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hq) L1) as L2.
        assert (E2 : qb * (pa * al + pb * be + W)
                     = D * al + pb * (qa * al + qb * be) + qb * W) by (unfold D; cring_paths).
        rewrite E2 in L2.
        assert (L3 : pb * (qa * al + qb * be) ≤ Rabs pb * W).
        { refine (Rle_trans _ _ _ (Rle_abs _) _). rewrite Rabs_mult.
          exact (Rmult_le_compat_l _ _ _ b0 hZ). }
        assert (L4 : Rabs pb * W + qb * W ≤ M * e * t).
        { assert (X : Rabs pb * W + qb * W = ((Rabs pb + qb) * (1 + K)) * (e * t))
            by (unfold W; cring_paths).
          assert (Y : M * e * t = M * (e * t)) by cring_paths.
          rewrite X, Y. refine (Rmult_le_compat_r _ _ _ _ _).
          - exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ pe) (Rlt_le_incl _ _ tt)).
          - unfold M. assert (Z : (Rabs pb + qb + 1) * (1 + K)
                                  = (Rabs pb + qb) * (1 + K) + (1 + K)) by cring_paths.
            rewrite Z. linarith. }
        assert (L5 : M * e * t ≤ Rabs D / 2 * t)
          by exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ tt) Me).
        assert (L6 : Rabs D / 2 * t = Rabs D * t / 2) by cring_paths.
        linarith. }
      assert (ht : Rabs t = t) by exact (Rabs_pos_eq _ (Rlt_le_incl _ _ tt)).
      assert (hmt : Rabs (- t) = t) by (rewrite Rabs_Ropp; exact ht).
      pose proof (S t ht) as S1. pose proof (S (- t) hmt) as S2.
      assert (Y0 : 0 < Rabs D * t) by exact (Rmult_lt_0_compat _ _ pD tt).
      assert (X : Rabs (D * t) ≤ Rabs D * t / 2).
      { refine (Rabs_le _ _ _ _).
        - linarith.
        - assert (eD : D * - t = - (D * t)) by cring_paths. rewrite eD in S2. linarith. }
      rewrite Rabs_mult, ht in X. linarith. }
    unfold D in D0. linarith.
  Qed.

End Rule.

Theorem multiplier_plane `{lem : ExcludedMiddle} `{ua : Univalence}
    (Psi G : R -> R -> R) (pa pb qa qb : R) (hP : HasDeriv2 Psi 0 0 pa pb)
  (hG : HasDeriv2 G 0 0 qa qb) (hq : qb <> 0) (hc : forall al be, continuity_pt (G al) be)
  (hmin : merely {d : R & prod (0 < d) (forall al be, Rabs al < d -> Rabs be < d
            -> G al be = G 0 0 -> Psi 0 0 ≤ Psi al be)})
  : pa * qb = pb * qa.
Proof.
  destruct (Rle_lt_dec qb 0) as [n | p].
  - assert (nq : 0 < - qb).
    { destruct (Rle_lt_dec 0 qb) as [z | m]; [| linarith].
      apply Empty_rec. exact (hq (Rle_antisym _ _ n z)). }
    assert (hmin' : merely {d : R & prod (0 < d) (forall al be, Rabs al < d -> Rabs be < d
                      -> - G al be = - G 0 0 -> Psi 0 0 ≤ Psi al be)}).
    { refine (Trunc_functor (-1) _ hmin). intros [d [pd hd]].
      exists d. refine (pd, fun al be h1 h2 e => hd al be h1 h2 _).
      assert (X : G al be = - - G al be) by cring_paths. rewrite X, e. cring_paths. }
    pose proof (multiplier_plane_pos Psi (fun al be => - G al be) pa pb (- qa) (- qb) hP
                  (fun al be => continuity_pt_opp _ be (hc al be)) hmin' nq
                  (hasderiv2_opp G 0 0 qa qb hG)) as Y.
    assert (Z : pa * qb = - (pa * - qb)) by cring_paths. rewrite Z, Y. cring_paths.
  - exact (multiplier_plane_pos Psi G pa pb qa qb hP hc hmin p hG).
Qed.
