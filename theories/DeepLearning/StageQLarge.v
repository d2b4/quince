(** [xₙᵀq(t) → ∞] at every point that leaves the stages, for Lemma 14
    of Soudry et al. DeepLearning/StageQPoint writes [xₙᵀq(t)] on [S_m]
    ([supp_q_margin]) and on [S_m⁺] ([plus_q_margin]). While the levels
    [ln∘ʳ t] are at least [1]:

    - on [S_m], [xₙᵀq(t) ≥ ln t - Bₙ] ([supp_q_lower]), where [Bₙ]
      bounds [|xₙᵀw̃|], eq. 92's exponent and [|sₙ(t)|]
      ([supp_shift]);
    - on [S_m⁺], [xₙᵀq(t) ≥ ln∘ᵐ⁺¹ t - Cₙ ln∘ᵐ⁺² t - Dₙ]
      ([plus_q_lower]), since [xₙᵀŵ_m > 1], the later stages'
      [ln∘ˡ⁺¹ t] are at most [ln∘ᵐ⁺² t] ([plus_coef]), and
      [|xₙᵀh_l(t)| ≤ ‖xₙ‖ ‖h_l(t)‖] is bounded by eq. 84
      ([plus_shift]); and [ln∘ᵐ⁺¹ t = e^u ≥ u²/4] for
      [u = ln∘ᵐ⁺² t].

    So [xₙᵀq(t) ≥ A] once [t ≥ exp∘^{Ms+1}(aₙ)] for an explicit level
    [aₙ = q_level A m n] ([q_point_large]). That the other conditions
    of DeepLearning/StageGradBound's [grad_part_le] hold past a
    threshold, uniformly over the points, is a later row.

    The stages are built by [mm_stage], which assumes excluded middle
    and countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.3, eqs. 88 and 90
    (pp. 32-33).

    Contents:
    1. [S_m]
    2. [S_m⁺]
    3. Past a level
    4. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations DecField RangeSum Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Sequences Exp Ln IteratedLog IteratedLogRecip AbsoluteSeries.
From Quince.DeepLearning Require Import LogisticSeparable MaxMarginStages StageTildes
  StageBlocks StageChecks StageMargins StageH StageResidual StageQPoint.

Local Open Scope hierarchy_scope.

Section Large.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta)
    (Ms : nat).

  #[local] Existing Instance isinnerproduct_dot.

  Local Notation nrm := (inner_norm (V := fvec (R := R) d) dot).
  Local Notation wh m := (st_wh X (mm_stage X sep m)).
  Local Notation wt := (w_tilde X sep eta heta).
  Local Notation wc := (w_check X sep eta heta).
  Local Notation hs := (h_stage X sep eta heta).
  Local Notation q := (q_stage X sep eta heta Ms).

  (** * 1. [S_m] *)

  (** [Bₙ = |xₙᵀw̃| + Σ_{j<m} Σ_{l>j} |xₙᵀw̌_{l,j}| + Σ_{l>m} |xₙᵀw̌_{l,m}|]. *)
  Definition supp_shift `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (i : Fin N) : R
    := Rabs (dot (X i) (w_tilde_total X sep eta heta))
       + sum_range (fun j => sum_range (fun q => Rabs (dot (X i) (wc (S j + q)%nat j)))
                               (Ms - S j)) m
       + sum_range (fun q => Rabs (dot (X i) (wc (S m + q)%nat m))) (Ms - S m).

  Lemma supp_shift_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) : 0 ≤ supp_shift m i.
  Proof.
    unfold supp_shift.
    pose proof (Rabs_pos (dot (X i) (w_tilde_total X sep eta heta))).
    assert (a : 0 ≤ sum_range (fun j => sum_range (fun q => Rabs (dot (X i) (wc (S j + q)%nat j)))
                                          (Ms - S j)) m).
    { apply sum_range_nonneg. intros j _. apply sum_range_nonneg. intros q0 _.
      exact (Rabs_pos _). }
    assert (b : 0 ≤ sum_range (fun q => Rabs (dot (X i) (wc (S m + q)%nat m))) (Ms - S m)).
    { apply sum_range_nonneg. intros q0 _. exact (Rabs_pos _). }
    linarith.
  Qed.

  (** [ln t ≤ Σ_{l≤m} ln∘ˡ⁺¹ t] while the levels are at least [1]. *)
  Lemma levels_ge_first `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (hm : (m < Ms)%nat) (t : R)
    (hx : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r t)
    : iter_ln 1 t ≤ sum_range (fun l => iter_ln (S l) t) (S m).
  Proof.
    assert (k : forall k, (k <= m)%nat -> iter_ln 1 t ≤ sum_range (fun l => iter_ln (S l) t) (S k)).
    { intro k. induction k as [|k IH]; intro hk.
      - change (iter_ln 1 t ≤ 0 + iter_ln 1 t). linarith.
      - change (iter_ln 1 t ≤ sum_range (fun l => iter_ln (S l) t) (S k) + iter_ln (S (S k)) t).
        pose proof (IH (leq_succ_l hk)) as p.
        pose proof (hx (S (S k)) (leq_trans (leq_succ hk) hm)) as p'. linarith. }
    exact (k m (leq_refl m)).
  Qed.

  (** Eq. 90's margin: [xₙᵀq(t) ≥ ln t - Bₙ] on [S_m]. *)
  Theorem supp_q_lower `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    (e : stage_supp X sep m i = true) (t : R)
    (hx : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r t)
    : iter_ln 1 t - supp_shift m i ≤ dot (X i) (q t).
  Proof.
    rewrite (supp_q_margin X sep eta heta Ms m hm i e t).
    pose proof (levels_ge_first m hm t hx) as hA.
    set (wtt := dot (X i) (w_tilde_total X sep eta heta)).
    pose proof (Rle_abs (- wtt)) as hw. rewrite Rabs_Ropp in hw.
    set (C := sum_range (fun j => sum_range (fun q => Rabs (dot (X i) (wc (S j + q)%nat j)))
                                    (Ms - S j)) m).
    assert (C0 : 0 ≤ C).
    { apply sum_range_nonneg. intros j _. apply sum_range_nonneg. intros q0 _.
      exact (Rabs_pos _). }
    assert (hE : Rabs (psi_exponent m (fun j => (Ms - S j)%nat)
                         (fun j q => dot (X i) (wc (S j + q)%nat j)) t) ≤ C).
    { refine (Rle_trans _ _ _ (psi_exponent_abs Ms t hx m (leq_succ_l hm) _ _ _) _).
      - intros j hj.
        assert (jM : (j <= Ms)%nat) by exact (leq_trans (leq_succ_l hj) (leq_succ_l hm)).
        pose proof (nat_add_l_monotone j (nat_sub_monotone_l (S j) (leq_succ_r (leq_refl Ms))))
          as l.
        change (S Ms - S j)%nat with (Ms - j)%nat in l.
        rewrite (nat_add_sub_r_cancel jM) in l. exact l.
      - fold C. pose proof (hx m (leq_succ_l hm)) as p.
        assert (p0 : 0 < iter_ln m t) by linarith.
        assert (p1 : / iter_ln m t ≤ 1).
        { pose proof (Rinv_le_contravar _ _ Rlt_0_1 p) as k.
          rewrite decfield_inv_one in k. exact k. }
        pose proof (Rmult_le_compat_l _ _ _ C0 p1) as k.
        assert (r : C * 1 = C) by cring_paths. rewrite r in k. exact k. }
    pose proof (Rle_abs (- psi_exponent m (fun j => (Ms - S j)%nat)
                          (fun j q => dot (X i) (wc (S j + q)%nat j)) t)) as hE'.
    rewrite Rabs_Ropp in hE'.
    assert (hs : Rabs (s_point X sep eta heta Ms m i t)
                 ≤ sum_range (fun q => Rabs (dot (X i) (wc (S m + q)%nat m))) (Ms - S m)).
    { unfold s_point. refine (Rle_trans _ _ _ (Rabs_sum_range_le _ _) _).
      apply sum_range_le. intros q0 hq.
      assert (hn : (S m + S q0 <= S Ms)%nat).
      { rewrite nat_add_succ_r. apply leq_succ.
        pose proof (nat_add_l_strictly_monotone (S m) hq) as l.
        rewrite (nat_add_sub_r_cancel hm) in l. exact (leq_succ_l l). }
      pose proof (iter_ln_seg_ge_1 Ms t hx (S m) (S q0) hn) as g1.
      pose proof (iter_ln_seg_recip_le_1 Ms t hx (S m) (S q0) hn) as g2.
      assert (g0 : 0 < / iter_ln_seg (S m) (S q0) t) by (apply Rinv_pos; linarith).
      rewrite Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ g0)).
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (dot (X i) (wc (S m + q0)%nat m))) g2) as k.
      assert (r : Rabs (dot (X i) (wc (S m + q0)%nat m)) * 1
                  = Rabs (dot (X i) (wc (S m + q0)%nat m))) by cring_paths.
      rewrite r in k. exact k. }
    pose proof (Rle_abs (- s_point X sep eta heta Ms m i t)) as hs'. rewrite Rabs_Ropp in hs'.
    assert (eB : supp_shift m i
                 = Rabs wtt + C
                   + sum_range (fun q => Rabs (dot (X i) (wc (S m + q)%nat m))) (Ms - S m))
      by reflexivity.
    rewrite eB. linarith.
  Qed.

  (** * 2. [S_m⁺] *)

  (** [Cₙ = Σ_{l>m} |xₙᵀŵ_l|], over [l < Ms]. *)
  Definition plus_coef `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (i : Fin N) : R
    := sum_range (fun q => Rabs (dot (X i) (wh (S m + q)%nat))) (Ms - S m).

  (** [Dₙ = ‖xₙ‖ Σ_{l<Ms} (‖w̃_l‖ + Σ_{j<l} ‖w̌_{l,j}‖)], eq. 84's bound. *)
  Definition plus_shift `{lem : ExcludedMiddle} `{ua : Univalence} (i : Fin N) : R
    := nrm (X i) * sum_range (fun l => nrm (wt l) + sum_range (fun j => nrm (wc l j)) l) Ms.

  Lemma plus_coef_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) : 0 ≤ plus_coef m i.
  Proof. apply sum_range_nonneg. intros q0 _. exact (Rabs_pos _). Qed.

  Lemma plus_shift_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (i : Fin N) : 0 ≤ plus_shift i.
  Proof.
    apply Rmult_le_pos; [exact (inner_norm_nonneg dot _) |].
    apply sum_range_nonneg. intros l _.
    pose proof (inner_norm_nonneg dot (wt l)).
    assert (a : 0 ≤ sum_range (fun j => nrm (wc l j)) l).
    { apply sum_range_nonneg. intros j _. exact (inner_norm_nonneg dot _). }
    linarith.
  Qed.

  (** Eq. 88's step (1): [xₙᵀq(t) ≥ ln∘ᵐ⁺¹ t - Cₙ ln∘ᵐ⁺² t - Dₙ] on [S_m⁺]. *)
  Theorem plus_q_lower `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    (e : stage_plus X sep m i = true) (t : R)
    (hx : forall r, (r <= S Ms)%nat -> 1 ≤ iter_ln r t)
    : iter_ln (S m) t - plus_coef m i * iter_ln (S (S m)) t - plus_shift i ≤ dot (X i) (q t).
  Proof.
    rewrite (plus_q_margin X sep eta heta Ms m hm i e t).
    assert (hx' : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r t)
      by (intros r hr; exact (hx r (leq_succ_r hr))).
    assert (h1 : 0 ≤ sum_range (fun l => iter_ln (S l) t) m).
    { apply sum_range_nonneg. intros l hl.
      pose proof (hx' (S l) (leq_trans hl (leq_succ_l hm))). linarith. }
    assert (h2 : iter_ln (S m) t ≤ dot (X i) (wh m) * iter_ln (S m) t).
    { pose proof (snd (plus_margin X sep m i e)) as p.
      pose proof (hx' (S m) hm) as p'.
      assert (k : 0 ≤ (dot (X i) (wh m) - 1) * iter_ln (S m) t)
        by (apply Rmult_le_pos; linarith).
      assert (r : (dot (X i) (wh m) - 1) * iter_ln (S m) t
                  = dot (X i) (wh m) * iter_ln (S m) t - iter_ln (S m) t) by cring_paths.
      rewrite r in k. linarith. }
    set (u := iter_ln (S (S m)) t).
    assert (h3 : Rabs (sum_range (fun q => iter_ln (S (S m + q)) t * dot (X i) (wh (S m + q)%nat))
                         (Ms - S m))
                 ≤ plus_coef m i * u).
    { refine (Rle_trans _ _ _ (Rabs_sum_range_le _ _) _).
      unfold plus_coef. rewrite sum_range_mult_r.
      apply sum_range_le. intros q0 hq.
      assert (hn : (S m + q0 < Ms)%nat).
      { pose proof (nat_add_l_strictly_monotone (S m) hq) as l.
        rewrite (nat_add_sub_r_cancel hm) in l. exact l. }
      assert (lv : iter_ln (S (S m) + q0) t ≤ iter_ln (S (S m)) t).
      { apply iter_ln_level_le. intros j hj.
        pose proof (hx j (leq_trans (leq_succ_l hj : (j <= S (S m + q0))%nat) (leq_succ_r hn))). linarith. }
      pose proof (hx (S (S m + q0)) (leq_succ_r hn)) as p.
      rewrite Rabs_mult, (Rabs_pos_eq (iter_ln (S (S m + q0)) t) ltac:(linarith)).
      assert (r : Rabs (dot (X i) (wh (S m + q0)%nat)) * u
                  = u * Rabs (dot (X i) (wh (S m + q0)%nat))) by cring_paths.
      rewrite r. apply Rmult_le_compat_r; [exact (Rabs_pos _) | exact lv]. }
    assert (h4 : Rabs (sum_range (fun l => dot (X i) (hs l t)) Ms) ≤ plus_shift i).
    { refine (Rle_trans _ _ _ (Rabs_sum_range_le _ _) _).
      unfold plus_shift. rewrite sum_range_mult_l.
      apply sum_range_le. intros l hl.
      refine (Rle_trans _ _ _ (inner_abs_le_norm dot _ _) _).
      apply Rmult_le_compat_l; [exact (inner_norm_nonneg dot _) |].
      apply h_stage_bounded. intros r hr. exact (hx' r (leq_trans hr (leq_succ_l hl))). }
    pose proof (Rle_abs (- sum_range (fun q => iter_ln (S (S m + q)) t
                                               * dot (X i) (wh (S m + q)%nat)) (Ms - S m)))
      as h3'.
    pose proof (Rle_abs (- sum_range (fun l => dot (X i) (hs l t)) Ms)) as h4'.
    rewrite Rabs_Ropp in h3', h4'.
    linarith.
  Qed.

  (** * 3. Past a level *)

  Theorem supp_q_large `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : R) (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    (e : stage_supp X sep m i = true) (t : R)
    (hx : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r t)
    (ha : A + supp_shift m i ≤ iter_ln 1 t)
    : A ≤ dot (X i) (q t).
  Proof. pose proof (supp_q_lower m hm i e t hx). linarith. Qed.

  (** With [u = ln∘ᵐ⁺² t ≥ 4(Cₙ + |A| + Dₙ)]: [ln∘ᵐ⁺¹ t = e^u ≥ (u/2)²
      ≥ Cₙu + |A| + Dₙ]. *)
  Theorem plus_q_large `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : R) (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    (e : stage_plus X sep m i = true) (t : R)
    (hx : forall r, (r <= S Ms)%nat -> 1 ≤ iter_ln r t)
    (hu : 4 * (plus_coef m i + Rabs A + plus_shift i) ≤ iter_ln (S (S m)) t)
    : A ≤ dot (X i) (q t).
  Proof.
    pose proof (plus_q_lower m hm i e t hx) as k.
    pose proof (plus_coef_nonneg m i) as c0. pose proof (plus_shift_nonneg i) as s0.
    pose proof (Rle_abs A) as a0. pose proof (Rabs_pos A) as a1.
    set (Cw := plus_coef m i) in *. set (Ch := plus_shift i) in *.
    assert (eL : exp (iter_ln (S (S m)) t) = iter_ln (S m) t).
    { apply exp_ln. pose proof (hx (S m) (leq_succ_r hm)). linarith. }
    assert (u1 : 1 ≤ iter_ln (S (S m)) t) by exact (hx (S (S m)) (leq_succ hm)).
    set (u := iter_ln (S (S m)) t) in *.
    set (h := u / 2). assert (hh : h + h = u) by exact (Rhalf_sum u).
    assert (h0 : 0 ≤ h) by linarith.
    assert (ex : h * h ≤ exp u).
    { rewrite <- hh, exp_plus. pose proof (exp_ineq1_le h) as p.
      assert (p' : h ≤ exp h) by linarith.
      exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ h0 p')
               (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (exp_pos h)) p')). }
    assert (b : h * (2 * (Cw + Rabs A + Ch)) ≤ h * h)
      by (apply Rmult_le_compat_l; [exact h0 | linarith]).
    assert (r : h * (2 * (Cw + Rabs A + Ch)) = Cw * u + (Rabs A + Ch) * u)
      by (rewrite <- hh; cring_paths).
    assert (r2 : (Rabs A + Ch) * 1 ≤ (Rabs A + Ch) * u)
      by (apply Rmult_le_compat_l; linarith).
    assert (r3 : (Rabs A + Ch) * 1 = Rabs A + Ch) by cring_paths.
    linarith.
  Qed.

  (** [aₙ = 1 + |A| + Bₙ + 4(Cₙ + |A| + Dₙ)]. *)
  Definition q_level `{lem : ExcludedMiddle} `{ua : Univalence} (A : R) (m : nat) (i : Fin N) : R
    := 1 + Rabs A + supp_shift m i + 4 * (plus_coef m i + Rabs A + plus_shift i).

  (** [xₙᵀq(t) ≥ A] at a point of [S_m] or [S_m⁺] once [t ≥ exp∘^{Ms+1}(aₙ)]. *)
  Theorem q_point_large `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : R) (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    (hi : (stage_supp X sep m i = true) + (stage_plus X sep m i = true)) (t : R)
    (ht : nat_iter (S Ms) exp (q_level A m i) ≤ t)
    : A ≤ dot (X i) (q t).
  Proof.
    pose proof (iter_ln_from_all (S Ms) _ t ht) as hl.
    pose proof (supp_shift_nonneg m i). pose proof (plus_coef_nonneg m i).
    pose proof (plus_shift_nonneg i). pose proof (Rle_abs A). pose proof (Rabs_pos A).
    assert (ha : (1 ≤ q_level A m i) * (A + supp_shift m i ≤ q_level A m i)
                 * (4 * (plus_coef m i + Rabs A + plus_shift i) ≤ q_level A m i)).
    { unfold q_level. refine ((_, _), _); linarith. }
    destruct ha as [[a1 a2] a3].
    assert (hx : forall r, (r <= S Ms)%nat -> 1 ≤ iter_ln r t).
    { intros r hr. pose proof (hl r hr). linarith. }
    destruct hi as [e | e].
    - apply (supp_q_large A m hm i e t (fun r hr => hx r (leq_succ_r hr))).
      pose proof (hl 1%nat (leq_succ (leq_zero_l Ms))). linarith.
    - apply (plus_q_large A m hm i e t hx).
      pose proof (hl (S (S m)) (leq_succ hm)). linarith.
  Qed.

End Large.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta).

  (** With no stages, [Bₙ] at stage [0] is [|xₙᵀw̃|]. *)
  Example supp_shift_no_stages `{lem : ExcludedMiddle} `{ua : Univalence} (i : Fin N)
    : supp_shift X sep eta heta 0 0 i
      = Rabs (dot (X i) (w_tilde_total X sep eta heta)) + 0 + 0 := idpath.

  (** With no stages, [Cₙ = 0]. *)
  Example plus_coef_last `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (i : Fin N)
    : plus_coef X sep 0 m i = 0 := idpath.

  (** With no stages, [Dₙ = ‖xₙ‖ · 0]. *)
  Example plus_shift_no_stages `{lem : ExcludedMiddle} `{ua : Univalence} (i : Fin N)
    : plus_shift X sep eta heta 0 i = inner_norm dot (X i) * 0 := idpath.

  (** The level, unfolded. *)
  Example q_level_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
      (Ms : nat) (A : R) (m : nat) (i : Fin N)
    : q_level X sep eta heta Ms A m i
      = 1 + Rabs A + supp_shift X sep eta heta Ms m i
        + 4 * (plus_coef X sep Ms m i + Rabs A + plus_shift X sep eta heta Ms i) := idpath.

End Examples.
