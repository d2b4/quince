(** Theorem 9 of Soudry et al. for losses with a tight exponential tail:
    with the genericity conditions as hypotheses, the gradient-descent
    residual [w(t) - ŵ ln t - w̃] is bounded and
    [w(t)/‖w(t)‖ → ŵ/‖ŵ‖].

    The loss [ℓ] satisfies Assumption 2 as in DeepLearning LossDescent,
    and [g = -ℓ'] has a tight exponential tail with [a = c = 1]:
    [g(u) ≤ (1 + e^(-μ₊u)) e^(-u)] for [u > u₊] and
    [g(u) ≥ (1 - e^(-μ₋u)) e^(-u)] for [u > u₋]. With [τ = t + 1],
    [zᵢ = ⟨xᵢ, r(t)⟩], [aᵢ = exp(-⟨xᵢ, w̃⟩)] and
    [uᵢ = ⟨xᵢ, w(t+1)⟩ = zᵢ + ⟨xᵢ, ŵ⟩ ln τ - ln aᵢ], eq. 41
    (DeepLearning ResidualBound) makes [⟨r(t+1) - r(t), r(t)⟩] a sum of
    [(g(uᵢ) - c aᵢ) zᵢ / L] on the support set and [g(uᵢ) zᵢ / L] off
    it, with [c = ln (τ+1) - ln τ]. Once [τ] is large, DeepLearning
    TailBounds bounds each term, with [g ≥ δ > 0] below a threshold [M]
    by Assumption 2. The bounds are summable (InverseSquares and
    Analysis PSeries), so the residual is bounded
    ([tail_residual_bounded]) and the direction follows
    ([tail_direction]).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: Definition 2 and Assumption 3 (p. 3,
    with the normalisation [a = c = 1] stated there), Theorem 9
    (p. 15), and the tail bounds eqs. 39-40 with eq. 41 (Appendix A.5,
    p. 21), whose terms are bounded here point by point with the exact
    identity [ŵ = (1/L) Σ_{i∈S} aᵢ xᵢ] in place of the projection [P₁]
    of A.5; the genericity that Lemma 12 gives for almost every dataset
    is assumed. Step [1/L] and [ExcludedMiddle] as in DeepLearning
    LossDescent.

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule FreeModuleRec.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Derivatives Sqrt Exp Ln Rpower Series AbsoluteSeries
  HarmonicSeries InverseSquares PSeries.
From Quince.Optimization Require Import GradientDescent.
From Quince.DeepLearning Require Import LogisticSmooth LossRisk MaxMargin ResidualSequence
  ResidualBound TailBounds.

Local Open Scope hierarchy_scope.


(** [aᵢ = exp(-⟨xᵢ, w̃⟩)]. *)
Definition kkt_weight `{lem : ExcludedMiddle} `{ua : Univalence}
    {d N : nat} (X : Fin N -> fvec (R := R) d) (wt : fvec (R := R) d)
  (i : Fin N) : R
  := exp (- dot (X i) wt).

Example kkt_weight_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {d N : nat} (X : Fin N -> fvec (R := R) d) (wt : fvec (R := R) d)
  (i : Fin N)
  : kkt_weight X wt i = exp (- dot (X i) wt)
  := idpath.

(** The multiplier of point [i], [αᵢ] on [S] and [0] off it. *)
Definition kkt_mult {N : nat} (supp : Fin N -> Bool) (alpha : Fin N -> R) (i : Fin N) : R
  := if supp i then alpha i else 0.

Example kkt_mult_at {N : nat} (supp : Fin N -> Bool) (alpha : Fin N -> R) (i : Fin N)
  : kkt_mult supp alpha i = (if supp i then alpha i else 0)
  := idpath.

Section Descent.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
    (l dl : R -> R) (beta L : R) (w0 wh wt : fvec (R := R) d) (supp : Fin N -> Bool)
    (alpha : Fin N -> R) (mup mum up um : R).

  Local Notation w := (gd_iter L (loss_grad X dl) w0).
  Local Notation r := (loss_residual X dl L w0 wh wt).
  Local Notation kw := (kkt_weight X wt).

  (** The bound on point [i]'s term at time [t]. *)
  Definition tail_bound `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) (i : Fin N) : R
    := / L * (if supp i
              then kw i * / (INR (S t) * INR (S t))
                   + kw i * exp (mup * ln (kw i)) * Rpower (INR (S t)) (- (1 + mup))
                   + 2 * exp ((1 + 2 * mum) * (ln (kw i) + 1))
                       * Rpower (INR (S t)) (- (1 + 2 * mum))
              else 2 * kw i * Rpower (INR (S t)) (- dot (X i) wh)).

  Example tail_bound_off `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) (i : Fin N) (si : supp i = false)
    : tail_bound t i = / L * (2 * kw i * Rpower (INR (S t)) (- dot (X i) wh)).
  Proof. unfold tail_bound. rewrite si. reflexivity. Qed.

  Lemma tail_bound_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (h0 : 0 < L) (t : nat) (i : Fin N) : 0 ≤ tail_bound t i.
  Proof.
    pose proof (exp_pos (- dot (X i) wt)) as a0. change (0 < kw i) in a0.
    apply Rmult_le_pos; [exact (Rlt_le_incl _ _ (Rinv_pos _ h0))|].
    pose proof (INR_S_pos t) as tp.
    destruct (supp i); apply Rlt_le_incl.
    - pose proof (Rmult_lt_0_compat _ _ a0 (Rinv_pos _ (Rmult_lt_0_compat _ _ tp tp))).
      pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ a0 (exp_pos (mup * ln (kw i))))
                    (Rpower_pos (INR (S t)) (- (1 + mup)))).
      pose proof (Rmult_lt_0_compat _ _
                    (Rmult_lt_0_compat _ _ Rlt_0_2 (exp_pos ((1 + 2 * mum) * (ln (kw i) + 1))))
                    (Rpower_pos (INR (S t)) (- (1 + 2 * mum)))).
      linarith.
    - exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 a0) (Rpower_pos _ _)).
  Qed.

  (** Each point's term is at most [tail_bound] once
      [τ > e^(|u₊|) aᵢ] and [aᵢ ≤ δ τ], where [g ≥ δ] below
      [M = |u₋| + 1/μ₋]. *)
  Lemma tail_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hneg : forall u, dl u < 0) (hmup : 0 < mup) (hmum : 0 < mum)
      (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
      (htm : forall u, um < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u)
      (hS : forall i, (supp i = true -> dot (X i) wh = 1)
                   * (supp i = false -> 1 < dot (X i) wh))
      (hwt : forall i, supp i = true -> / L * kw i = alpha i) (h0 : 0 < L) (delta : R)
    (hdelta : forall u, u ≤ Rabs um + / mum -> delta ≤ - dl u) (t : nat) (i : Fin N)
    (hT1 : exp (Rabs up + ln (kw i)) < INR (S t)) (hT2 : kw i ≤ delta * INR (S t))
    : - / L * dl (dot (X i) (w (S t))) * dot (X i) (r t)
      + - (ln (INR (S (S t))) - ln (INR (S t))) * (kkt_mult supp alpha i * dot (X i) (r t))
      ≤ tail_bound t i.
  Proof.
    pose proof (INR_S_pos t) as tp.
    assert (t1 : 1 ≤ INR (S t)).
    { change (1 ≤ 1 + INR t). pose proof (INR_nonneg t). linarith. }
    pose proof (exp_pos (- dot (X i) wt)) as a0. change (0 < kw i) in a0.
    assert (la : ln (kw i) = - dot (X i) wt) by (unfold kkt_weight; apply ln_exp).
    pose proof (loss_margin_split X dl L w0 wh wt t i) as hu.
    assert (hT1' : Rabs up + ln (kw i) < ln (INR (S t)))
      by (apply exp_lt_inv; rewrite exp_ln; [exact hT1 | exact tp]).
    pose proof (ln_le 1 (INR (S t)) Rlt_0_1 t1) as lt0. rewrite ln_1 in lt0.
    pose proof (Rle_abs up) as hup. pose proof (Rabs_pos up) as hup0.
    pose proof (Rinv_pos _ h0) as li.
    set (z := dot (X i) (r t)) in *. set (u := dot (X i) (w (S t))) in *.
    set (c := ln (INR (S (S t))) - ln (INR (S t))). set (tau := INR (S t)) in *.
    set (a := kw i) in *.
    unfold tail_bound, kkt_mult. change (kkt_weight X wt i) with a.
    destruct (hS i) as [hS1 hS0]. recall (supp i) as b eqn:si. rewrite si. destruct b.
    - rewrite <- (hwt i si). change (kkt_weight X wt i) with a.
      rewrite (hS1 si) in hu.
      assert (hu' : u = z + ln tau - ln a) by (rewrite hu, la; cring_paths).
      pose proof (ln_succ_lower t) as cl. pose proof (ln_succ_step t) as cu. fold c in cl, cu.
      assert (cl' : / (tau + 1) ≤ c).
      { assert (e : tau + 1 = INR (S (S t)))
          by (unfold tau; change (INR (S t) + 1 = 1 + INR (S t)); cring_paths).
        rewrite e. exact cl. }
      assert (e : - / L * dl u * z + - c * (/ L * a * z) = / L * ((- dl u - c * a) * z))
        by cring_paths.
      rewrite e. apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ li)|].
      pose proof (Rmult_lt_0_compat _ _ a0 (Rinv_pos _ (Rmult_lt_0_compat _ _ tp tp))) as nA.
      pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ a0 (exp_pos (mup * ln a)))
                    (Rpower_pos tau (- (1 + mup)))) as nB.
      pose proof (Rmult_lt_0_compat _ _
                    (Rmult_lt_0_compat _ _ Rlt_0_2 (exp_pos ((1 + 2 * mum) * (ln a + 1))))
                    (Rpower_pos tau (- (1 + 2 * mum)))) as nC.
      destruct (Rle_lt_dec 0 z) as [hz | hz].
      + assert (hup' : up < u) by (rewrite hu'; linarith).
        pose proof (tail_support_pos_le a tau c z u mup (- dl u) a0 t1 cl' hz hu' hmup
                      (htp u hup')).
        linarith.
      + destruct (Rle_lt_dec u (Rabs um + / mum)) as [hM | hM].
        * pose proof (tail_support_low a tau c z (- dl u) delta a0 tp cu hz (hdelta u hM) hT2).
          linarith.
        * pose proof (Rinv_pos _ hmum) as im. pose proof (Rle_abs um) as hum0.
          pose proof (Rabs_pos um) as hum1.
          assert (hum : um < u) by linarith.
          assert (hP : exp (- (mum * u)) ≤ / 2).
          { pose proof (Rmult_lt_compat_l _ _ _ hmum hM) as m.
            assert (e2 : mum * (Rabs um + / mum) = mum * Rabs um + 1)
              by (cfield_paths; repeat split; positivity).
            rewrite e2 in m. pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hmum) hum1).
            assert (k : exp (- (mum * u)) ≤ exp (- 1)) by (apply exp_le; linarith).
            rewrite (exp_Ropp 1) in k. refine (Rle_trans _ _ _ k _).
            apply Rinv_le_contravar; [exact Rlt_0_2|].
            exact (exp_ineq1_le 1). }
          pose proof (tail_support_neg_le a tau c z u mum (- dl u) a0 t1 cu hz hu' hmum hP
                        (htm u hum)).
          linarith.
    - set (m := dot (X i) wh) in *.
      assert (hu' : u = z + m * ln tau - ln a) by (rewrite hu, la; cring_paths).
      assert (e : - / L * dl u * z + - c * (0 * z) = / L * (- dl u * z)) by cring_paths.
      rewrite e. apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ li)|].
      assert (G0 : 0 ≤ - dl u) by (pose proof (hneg u); linarith).
      assert (hG : 0 < z -> - dl u ≤ 2 * exp (- u)).
      { intro hz.
        pose proof (Rmult_le_compat_r _ _ _ lt0 (Rlt_le_incl _ _ (hS0 si))) as k.
        assert (e1 : 1 * ln tau = ln tau) by cring_paths. rewrite e1 in k.
        assert (hu1 : up < u) by (rewrite hu'; linarith).
        assert (hu0 : 0 ≤ u) by (rewrite hu'; linarith).
        exact (tail_upper_two mup u (- dl u) hmup hu0 (htp u hu1)). }
      exact (tail_nonsupport_le a tau m z u (- dl u) a0 tp hu' G0 hG).
  Qed.

  (** The bounds have bounded partial sums. *)
  Lemma tail_bound_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (hmup : 0 < mup) (hmum : 0 < mum)
      (hS : forall i, (supp i = true -> dot (X i) wh = 1)
                   * (supp i = false -> 1 < dot (X i) wh))
      (s : R) (hs : infinite_sum (fun k => / (INR (S k) * INR (S k))) s)
    (h0 : 0 < L) (T : nat)
    : sum_range (fun t => sum_fin N (tail_bound t)) T
      ≤ sum_fin N (fun i => / L * (if supp i
          then kw i * s + kw i * exp (mup * ln (kw i)) * (1 + / (1 + mup - 1))
               + 2 * exp ((1 + 2 * mum) * (ln (kw i) + 1)) * (1 + / (1 + 2 * mum - 1))
          else 2 * kw i * (1 + / (dot (X i) wh - 1)))).
  Proof.
    assert (sp : forall f g : nat -> R, forall n,
               sum_range (fun t => f t + g t) n = sum_range f n + sum_range g n)
      by (intros f g n; unfold sum_range; apply fold_range_op).
    rewrite (sum_fin_hom_pointwise (fun g => sum_range g T)).
    - apply sum_fin_le. intro i.
      pose proof (exp_pos (- dot (X i) wt)) as a0. change (0 < kw i) in a0.
      unfold tail_bound. set (a := kw i) in *.
      rewrite <- sum_range_mult_l.
      apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (Rinv_pos _ h0))|].
      destruct (hS i) as [_ hS0]. recall (supp i) as b eqn:si. rewrite si. destruct b.
      + rewrite !sp, <- !sum_range_mult_l.
        assert (k1 : sum_range (fun k => / (INR (S k) * INR (S k))) T ≤ s).
        { refine (sum_range_le_lim _ _ _ hs T). intro k.
          exact (Rlt_le_incl _ _
                   (Rinv_pos _ (Rmult_lt_0_compat _ _ (INR_S_pos k) (INR_S_pos k)))). }
        assert (p1 : 1 < 1 + mup) by (pose proof Rlt_0_1; linarith).
        assert (p2 : 1 < 1 + 2 * mum) by (pose proof Rlt_0_1; linarith).
        pose proof (p_series_le _ p1 T) as k2. pose proof (p_series_le _ p2 T) as k3.
        pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ a0) k1).
        pose proof (Rmult_le_compat_l _ _ _
                      (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ a0 (exp_pos (mup * ln a)))) k2).
        pose proof (Rmult_le_compat_l _ _ _
                      (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2
                                          (exp_pos ((1 + 2 * mum) * (ln a + 1))))) k3).
        linarith.
      + rewrite <- sum_range_mult_l.
        apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 a0))|].
        exact (p_series_le _ (hS0 si) T).
    - induction T as [|T IH]; [reflexivity|].
      rewrite !sum_range_succ, IH. cring_paths.
    - intros f g. unfold sum_range. apply fold_range_op.
  Qed.

  (** Theorem 9 for a loss with a tight exponential tail: the residual
      [w(t) - ŵ ln t - w̃] is bounded. *)
  Theorem tail_residual_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (hneg : forall u, dl u < 0) (hmup : 0 < mup) (hmum : 0 < mum)
      (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
      (htm : forall u, um < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u)
      (hS : forall i, (supp i = true -> dot (X i) wh = 1)
                   * (supp i = false -> 1 < dot (X i) wh))
      (hKKT : wh = fvec_rec N X (kkt_mult supp alpha))
      (hwt : forall i, supp i = true -> / L * kw i = alpha i)
      (hd : forall u, derivable_pt_lim l u (dl u)) (hpos : forall u, 0 ≤ l u) (hb : 0 ≤ beta)
      (hlip : forall u v, Rabs (dl u - dl v) ≤ beta * Rabs (u - v))
      (hsup : merely {u0 : R & {d0 : R & ((0 < d0) * (forall u, u ≤ u0 -> d0 ≤ - dl u))%type}})
      (hL : beta * data_sq X ≤ L) (h0 : 0 < L)
    (hwh : IsMaxMargin X wh)
    : merely {C : R & forall t : nat, (1 <= t)%nat ->
        norm sqrt (w t - (scalar (ln (INR t)) wh + wt)) ≤ C}.
  Proof.
    pose proof (slope_below dl beta hneg hsup hlip (Rabs um + / mum)) as hm.
    strip_truncations. destruct hm as [delta [hd0 hdelta]].
    set (K := sum_fin N (fun i => exp (Rabs up + ln (kw i)) + kw i * / delta)).
    pose proof (archimedes K) as hm. strip_truncations.
    destruct hm as [t1 ht1]. apply tr.
    assert (hw : forall i, 0 ≤ dot (X i) wh)
      by (intro i; pose proof (fst hwh i); pose proof Rlt_0_1; linarith).
    destruct inverse_squares_summable as [s hs].
    set (f := fun t => sum_fin N (tail_bound t)).
    assert (f0 : forall t, 0 ≤ f t)
      by (intro t; apply sum_fin_nonneg; intro i; exact (tail_bound_nonneg h0 t i)).
    assert (hin : forall t, (t1 <= t)%nat -> dot (r (S t) - r t) (r t) ≤ f t).
    { intros t ht. rewrite (loss_inner_sum X dl L w0 wh wt (kkt_mult supp alpha) hKKT).
      apply sum_fin_le. intro i.
      pose proof (exp_pos (- dot (X i) wt)) as a0. change (0 < kw i) in a0.
      assert (q : 0 ≤ kw i * / delta) by exact (Rlt_le_incl _ _ (Rdiv_pos _ _ a0 hd0)).
      assert (q0 : forall j, 0 ≤ exp (Rabs up + ln (kw j)) + kw j * / delta).
      { intro j. pose proof (exp_pos (Rabs up + ln (kw j))).
        pose proof (exp_pos (- dot (X j) wt)) as a1. change (0 < kw j) in a1.
        pose proof (Rdiv_pos _ _ a1 hd0). linarith. }
      pose proof (sum_fin_term_le N (fun j => exp (Rabs up + ln (kw j)) + kw j * / delta) q0 i)
        as k.
      change (exp (Rabs up + ln (kw i)) + kw i * / delta ≤ K) in k.
      pose proof (INR_le _ _ (leq_trans ht (leq_succ_r (leq_refl t)))) as k2.
      apply (tail_term_le hneg hmup hmum htp htm hS hwt h0 delta hdelta t i).
      - pose proof (exp_pos (Rabs up + ln (kw i))). linarith.
      - assert (k3 : kw i * / delta < INR (S t))
          by (pose proof (exp_pos (Rabs up + ln (kw i))); linarith).
        pose proof (Rmult_lt_compat_l _ _ _ hd0 k3) as m.
        assert (e : delta * (kw i * / delta) = kw i)
          by (cfield_paths; repeat split; positivity).
        rewrite e in m. exact (Rlt_le_incl _ _ m). }
    assert (l0 : forall v, 0 ≤ loss_risk X l v)
      by (intro v; apply sum_fin_nonneg; intro i; apply hpos).
    assert (hdl : forall u, dl u ≤ 0) by (intro u; exact (Rlt_le_incl _ _ (hneg u))).
    pose proof (residual_sq_le_from r t1 _ _ f f0
                  (loss_residual_inc_sum X dl L w0 wh wt (loss_risk X l)
                     (loss_risk_smooth X l dl beta hb hd hlip L hL) l0 h0 hdl hw s hs)
                  hin (tail_bound_sum hmup hmum hS s hs h0)) as hr.
    eexists. intros [|t] ht; [destruct (not_lt_zero_r 0 ht)|].
    exact (norm_le_of_sq_le (r t) _ (hr t)).
  Qed.

  (** With one point, the direction [w(t)/‖w(t)‖ → ŵ/‖ŵ‖]. *)
  Theorem tail_direction `{lem : ExcludedMiddle} `{ua : Univalence}
      (hneg : forall u, dl u < 0) (hmup : 0 < mup) (hmum : 0 < mum)
      (htp : forall u, up < u -> - dl u ≤ (1 + exp (- (mup * u))) * exp (- u))
      (htm : forall u, um < u -> (1 - exp (- (mum * u))) * exp (- u) ≤ - dl u)
      (hS : forall i, (supp i = true -> dot (X i) wh = 1)
                   * (supp i = false -> 1 < dot (X i) wh))
      (hKKT : wh = fvec_rec N X (kkt_mult supp alpha))
      (hwt : forall i, supp i = true -> / L * kw i = alpha i)
      (hd : forall u, derivable_pt_lim l u (dl u)) (hpos : forall u, 0 ≤ l u) (hb : 0 ≤ beta)
      (hlip : forall u v, Rabs (dl u - dl v) ≤ beta * Rabs (u - v))
      (hsup : merely {u0 : R & {d0 : R & ((0 < d0) * (forall u, u ≤ u0 -> d0 ≤ - dl u))%type}})
      (i0 : Fin N) (hL : beta * data_sq X ≤ L) (h0 : 0 < L)
    (hwh : IsMaxMargin X wh) (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat ->
        norm sqrt (scalar (/ norm sqrt (w t)) (w t) - scalar (/ norm sqrt wh) wh) < eps}.
  Proof.
    pose proof (tail_residual_bounded hneg hmup hmum htp htm hS hKKT hwt hd hpos hb hlip hsup hL h0 hwh) as hr. strip_truncations.
    destruct hr as [C hC].
    exact (loss_direction_of_bounded X dl L w0 wh wt h0 hwh i0 C hC eps he).
  Qed.

End Descent.
