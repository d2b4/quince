(** The [S_m] terms of [κ₂] in Lemma 14 of Soudry et al. have bounded
    partial sums. DeepLearning/StageGradBound bounds a point [n] of
    [S_m] by [supp_bound = Kₙ(4sₙ² + 3εₙ²)], [εₙ = 3(δₙ + cₙ)]. Here,
    while the levels [r ≤ Ms] are at least [1]:

    - [Kₙsₙ² ≤ β̃ₙ Sₙ² / (∏_{r≤m} ln∘ʳ t · (ln∘ᵐ⁺¹ t)²)], with
      [Sₙ = Σ_{l>m} |xₙᵀw̌_{l,m}|] (eq. 94);
    - [Kₙcₙ² = β̃ₙ (Cₙ / ln∘ᵐ t)² / ∏_{r≤m} ln∘ʳ t], with
      [Cₙ = Σ_{j<m} Σ_{l>j} |xₙᵀw̌_{l,j}|];
    - each tail [e = e^{-μ(xₙᵀq(t) - 3)}] of [δₙ] has
      [Kₙe² ≤ β̃ₙ e^{2μ(Bₙ+3)} t^{-1-2μ}], from [xₙᵀq(t) ≥ ln t - Bₙ]
      (DeepLearning/StageQLarge) and [Kₙ ≤ β̃ₙ/t];

    and [εₙ² ≤ 18(δₙ² + cₙ²)], [δₙ² ≤ 2(e₊² + e₋²)]
    ([supp_bound_le_terms]). Lemma 16 (Analysis/IteratedLogSeries) and
    DeepLearning/StageGamma's [level_sq_series] sum the three along
    [a + 1, a + 2, …] ([supp_series]). The paper bounds the same terms
    inside its case analysis of [Γ_{m,n}].

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.3, eqs. 94-100 (pp. 34-38).

    Contents:
    1. Inequalities
    2. One point at one time
    3. The series
    4. Examples

    Layer: DeepLearning.
    Dependencies: DeepLearning StageGradLarge, StageGradBound, StageQLarge,
    StageGamma, StageQPoint, StageResidual, StageChecks, StageBlocks,
    StageTildes, MaxMarginStages, LogisticSeparable; Analysis Exp, Ln,
    Rpower, IteratedLog, IteratedLogStep, IteratedLogSeries; Topology
    InnerNorm; LinearAlgebra DotProduct; Algebra FreeModule; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    Archimedean; Hierarchy FinSets, Operations, Notations, DecField,
    RangeSum, Projective; HoTT Basics, Types, Spaces.Nat.Core,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations DecField RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Exp Ln Rpower IteratedLog IteratedLogStep IteratedLogSeries.
From Quince.DeepLearning Require Import LogisticSeparable MaxMarginStages StageTildes
  StageBlocks StageChecks StageResidual StageQPoint StageGamma StageGradBound StageQLarge
  StageGradLarge.

Local Open Scope hierarchy_scope.

(** * 1. Inequalities *)

(** [3(3(d + c))² ≤ 54d² + 54c²] and [(e + f)² ≤ 2e² + 2f²]. *)
Lemma sq_sum_le (x y : R) : (x + y) * (x + y) ≤ 2 * (x * x) + 2 * (y * y).
Proof.
  pose proof (Rle_0_sqr (x - y)) as k.
  assert (r : (x - y) * (x - y) = 2 * (x * x) + 2 * (y * y) - (x + y) * (x + y)) by ring_paths.
  rewrite r in k. linarith.
Qed.

(** [|s| ≤ b] gives [s² ≤ b²]. *)
Lemma sq_le_of_abs (s b : R) (h : Rabs s ≤ b) : s * s ≤ b * b.
Proof.
  rewrite <- Rabs_square. pose proof (Rabs_pos s) as p.
  refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ p h) _).
  exact (Rmult_le_compat_r _ _ _ (Rle_trans _ _ _ p h) h).
Qed.

(** A nonnegative multiple of partial sums bounded by [B]. *)
Lemma sum_scaled_le (c : R) (g : nat -> R) (B : R) (T : nat) (hc : 0 ≤ c)
  (h : sum_range g T ≤ B)
  : sum_range (fun t => c * g t) T ≤ c * B.
Proof. rewrite <- sum_range_mult_l. exact (Rmult_le_compat_l _ _ _ hc h). Qed.

Section Series.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta)
    (Ms : nat) (mup mum : R) (hmup : 0 < mup) (hmum : 0 < mum).

  Local Notation wc := (w_check X sep eta heta).
  Local Notation q := (q_stage X sep eta heta Ms).
  Local Notation S_ m := (stage_supp X sep m).
  Local Notation K := (k_point X sep eta heta).
  Local Notation s := (s_point X sep eta heta Ms).
  Local Notation bt := (tilde_beta X sep eta heta).

  (** [Sₙ = Σ_{l>m} |xₙᵀw̌_{l,m}|], the numerator of [sₙ]'s bound. *)
  Definition s_num (m : nat) (i : Fin N) : R
    := sum_range (fun q => Rabs (dot (X i) (wc (S m + q)%nat m))) (Ms - S m).

  (** [Cₙ = Σ_{j<m} Σ_{l>j} |xₙᵀw̌_{l,j}|], the numerator of [cₙ]. *)
  Definition c_num (m : nat) (i : Fin N) : R
    := sum_range (fun j => sum_range (fun q => Rabs (dot (X i) (wc (S j + q)%nat j)))
                             (Ms - S j)) m.

  (** One tail of [δₙ]: [e^{-μ(xₙᵀq(t) - 3)}]. *)
  Definition tail_point (mu : R) (i : Fin N) (t : R) : R := exp (- (mu * (dot (X i) (q t) - 3))).

  (** The bound on [Σ_t supp_bound]: [4β̃ₙSₙ²/ln∘ᵐ⁺¹ a + 54β̃ₙCₙ²/ln∘ᵐ a
      + 108β̃ₙ Σ_μ e^{2μ(Bₙ+3)} a^{-2μ}/(2μ)]. *)
  Definition supp_series_bound (m : nat) (i : Fin N) (a : R) : R
    := 4 * (bt i * (s_num m i * s_num m i) * (/ 1 * Rpower (iter_ln (S m) a) (- 1)))
       + 54 * (bt i * (c_num m i * c_num m i * / iter_ln m a))
       + 108 * (bt i * exp (2 * mup * (supp_shift X sep eta heta Ms m i + 3))
                * (/ (2 * mup) * Rpower (iter_ln 0 a) (- (2 * mup))))
       + 108 * (bt i * exp (2 * mum * (supp_shift X sep eta heta Ms m i + 3))
                * (/ (2 * mum) * Rpower (iter_ln 0 a) (- (2 * mum)))).

  (** * 2. One point at one time *)

  Lemma bt_pos (i : Fin N) : 0 < bt i.
  Proof. exact (exp_pos _). Qed.

  Lemma k_point_nonneg (m : nat) (i : Fin N) (t : R)
    (hx : forall r, (r <= m)%nat -> 1 ≤ iter_ln r t)
    : (0 < iter_ln_prod (S m) t) * (0 ≤ K m i t).
  Proof.
    assert (p : 1 ≤ iter_ln_prod (S m) t).
    { apply iter_ln_prod_ge_1. intros r hr. exact (hx r (leq_pred' hr)). }
    assert (p' : 0 < iter_ln_prod (S m) t) by linarith.
    split; [exact p' |].
    unfold k_point. apply Rmult_le_pos; [exact (Rlt_le_incl _ _ (bt_pos i)) |].
    exact (Rlt_le_incl _ _ (Rinv_pos _ p')).
  Qed.

  (** [Kₙ(4sₙ² + 3εₙ²) ≤ 4Kₙsₙ² + 54Kₙcₙ² + 108Kₙe₊² + 108Kₙe₋²]. *)
  Lemma supp_bound_le_terms (m : nat) (i : Fin N) (t : R)
    (hx : forall r, (r <= m)%nat -> 1 ≤ iter_ln r t)
    : supp_bound X sep eta heta Ms mup mum m i t
      ≤ 4 * (K m i t * (s m i t * s m i t))
        + 54 * (K m i t * (c_point X sep eta heta Ms m i t * c_point X sep eta heta Ms m i t))
        + 108 * (K m i t * (tail_point mup i t * tail_point mup i t))
        + 108 * (K m i t * (tail_point mum i t * tail_point mum i t)).
  Proof.
    pose proof (snd (k_point_nonneg m i t hx)) as K0.
    unfold supp_bound, d_point.
    change (exp (- (mup * (dot (X i) (q t) - 3)))) with (tail_point mup i t).
    change (exp (- (mum * (dot (X i) (q t) - 3)))) with (tail_point mum i t).
    set (ep := tail_point mup i t). set (em := tail_point mum i t).
    set (c := c_point X sep eta heta Ms m i t). set (k := K m i t). set (sv := s m i t).
    pose proof (sq_sum_le (ep + em) c) as a1.
    pose proof (sq_sum_le ep em) as a2.
    assert (b : 3 * ((3 * (ep + em + c)) * (3 * (ep + em + c)))
                ≤ 54 * (c * c) + 108 * (ep * ep) + 108 * (em * em)).
    { assert (r : 3 * ((3 * (ep + em + c)) * (3 * (ep + em + c)))
                  = 27 * ((ep + em + c) * (ep + em + c))) by ring_paths.
      rewrite r. linarith. }
    pose proof (Rmult_le_compat_l _ _ _ K0
                  (Rplus_le_compat_l (4 * (sv * sv)) _ _ b)) as k1.
    assert (r : k * (4 * (sv * sv) + (54 * (c * c) + 108 * (ep * ep) + 108 * (em * em)))
                = 4 * (k * (sv * sv)) + 54 * (k * (c * c)) + 108 * (k * (ep * ep))
                  + 108 * (k * (em * em))) by ring_paths.
    rewrite r in k1. exact k1.
  Qed.

  (** [Kₙsₙ² ≤ β̃ₙSₙ² · 1/∏_{r≤m} ln∘ʳ t · (ln∘ᵐ⁺¹ t)^{-2}]. *)
  Lemma ks_le (m : nat) (hm : (m < Ms)%nat) (i : Fin N) (t : R)
    (hx : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r t)
    : K m i t * (s m i t * s m i t)
      ≤ bt i * (s_num m i * s_num m i)
        * (/ iter_ln_prod (S m) t * Rpower (iter_ln (S m) t) (- (1 + 1))).
  Proof.
    pose proof (s_abs_le X sep eta heta Ms m hm i t hx) as hs.
    pose proof (hx (S m) hm) as l1.
    assert (l0 : 0 < iter_ln (S m) t) by linarith.
    assert (e : Rpower (iter_ln (S m) t) (- (1 + 1)) = / iter_ln (S m) t * / iter_ln (S m) t).
    { assert (r : - (1 + 1) = - 1 + - 1) by ring_paths.
      rewrite r, Rpower_plus, (rpower_neg_one _ l0). reflexivity. }
    rewrite e.
    pose proof (snd (k_point_nonneg m i t (fun r hr => hx r (leq_trans hr (leq_succ_l hm)))))
      as K0.
    pose proof (Rmult_le_compat_l _ _ _ K0 (sq_le_of_abs _ _ hs)) as k.
    refine (Rle_trans _ _ _ k (Rle_of_eq _ _ _)).
    unfold k_point, s_num. ring_paths.
  Qed.

  (** [Kₙcₙ² = β̃ₙ (Cₙ/ln∘ᵐ t)² / ∏_{r≤m} ln∘ʳ t]. *)
  Lemma kc_eq (m : nat) (i : Fin N) (t : R)
    : K m i t * (c_point X sep eta heta Ms m i t * c_point X sep eta heta Ms m i t)
      = bt i * ((c_num m i * / iter_ln m t) * (c_num m i * / iter_ln m t)
                * / iter_ln_prod (S m) t).
  Proof. unfold k_point, c_point, c_num. ring_paths. Qed.

  (** [Kₙe² ≤ β̃ₙ e^{2μ(Bₙ+3)} t^{-1-2μ}] for a tail [e] of [δₙ]. *)
  Lemma ktail_le (mu : R) (hmu : 0 ≤ mu) (m : nat) (hm : (m < Ms)%nat) (i : Fin N)
    (e : S_ m i = true) (t : R) (hx : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r t)
    : K m i t * (tail_point mu i t * tail_point mu i t)
      ≤ bt i * exp (2 * mu * (supp_shift X sep eta heta Ms m i + 3))
        * (/ iter_ln_prod 0 t * Rpower (iter_ln 0 t) (- (1 + 2 * mu))).
  Proof.
    pose proof (supp_q_lower X sep eta heta Ms m hm i e t hx) as v.
    set (B := supp_shift X sep eta heta Ms m i) in *.
    pose proof (hx 0%nat (leq_zero_l _)) as t1. change (1 ≤ t) in t1.
    assert (t0 : 0 < t) by linarith.
    change (iter_ln_prod 0 t) with 1. change (iter_ln 0 t) with t.
    rewrite decfield_inv_one.
    assert (eR : Rpower t (- (1 + 2 * mu)) = / t * exp (- (2 * mu) * ln t)).
    { assert (r : - (1 + 2 * mu) = - 1 + - (2 * mu)) by ring_paths.
      rewrite r, Rpower_plus, (rpower_neg_one _ t0). reflexivity. }
    rewrite eR.
    assert (ee : tail_point mu i t * tail_point mu i t
                 ≤ exp (2 * mu * (B + 3)) * exp (- (2 * mu) * ln t)).
    { unfold tail_point. rewrite <- !exp_plus. apply exp_le.
      change (iter_ln 1 t) with (ln t) in v.
      pose proof (Rmult_le_compat_l _ _ _ hmu v). linarith. }
    assert (kt : K m i t ≤ bt i * / t).
    { unfold k_point. apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (bt_pos i)) |].
      apply Rinv_le_contravar; [exact t0 |].
      apply iter_ln_prod_ge_x. intros r hr. exact (hx r (leq_trans hr (leq_succ_l hm))). }
    pose proof (snd (k_point_nonneg m i t (fun r hr => hx r (leq_trans hr (leq_succ_l hm)))))
      as K0.
    pose proof (Rmult_le_compat_l _ _ _ K0 ee) as k1.
    assert (p : 0 ≤ exp (2 * mu * (B + 3)) * exp (- (2 * mu) * ln t))
      by exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (exp_pos _) (exp_pos _))).
    pose proof (Rmult_le_compat_r _ _ _ p kt) as k2.
    refine (Rle_trans _ _ _ k1 (Rle_trans _ _ _ k2 (Rle_of_eq _ _ _))). ring_paths.
  Qed.

  (** * 3. The series *)

  (** Along [a + 1, a + 2, …] from [a] with its levels [r ≤ Ms] at least
      [1], the partial sums of a point's term are at most
      [supp_series_bound]. *)
  Theorem supp_series (m : nat) (hm : (m < Ms)%nat) (i : Fin N) (e : S_ m i = true) (a : R)
    (ha : forall r, (r <= Ms)%nat -> 1 ≤ iter_ln r a) (T : nat)
    : sum_range (fun t => supp_bound X sep eta heta Ms mup mum m i (a + INR (S t))) T
      ≤ supp_series_bound m i a.
  Proof.
    assert (lv : forall t r, (r <= Ms)%nat -> 1 ≤ iter_ln r (a + INR (S t))).
    { intros t r hr. pose proof (INR_nonneg (S t)).
      pose proof (iter_ln_mono Ms a (a + INR (S t)) ha ltac:(linarith) r hr). pose proof (ha r hr).
      linarith. }
    assert (hm' : forall r, (r <= m)%nat -> (r <= Ms)%nat)
      by (intros r hr; exact (leq_trans hr (leq_succ_l hm))).
    set (u := fun t => a + INR (S t)).
    set (F1 := fun t => / iter_ln_prod (S m) (u t) * Rpower (iter_ln (S m) (u t)) (- (1 + 1))).
    set (F2 := fun t => (c_num m i * / iter_ln m (u t)) * (c_num m i * / iter_ln m (u t))
                        * / iter_ln_prod (S m) (u t)).
    set (F3 := fun mu t => / iter_ln_prod 0 (u t) * Rpower (iter_ln 0 (u t)) (- (1 + 2 * mu))).
    set (Bp := bt i * exp (2 * mup * (supp_shift X sep eta heta Ms m i + 3))).
    set (Bm := bt i * exp (2 * mum * (supp_shift X sep eta heta Ms m i + 3))).
    assert (pt : forall t, supp_bound X sep eta heta Ms mup mum m i (u t)
                 ≤ 4 * (bt i * (s_num m i * s_num m i) * F1 t) + 54 * (bt i * F2 t)
                   + 108 * (Bp * F3 mup t) + 108 * (Bm * F3 mum t)).
    { intro t.
      refine (Rle_trans _ _ _ (supp_bound_le_terms m i (u t) (fun r hr => lv t r (hm' r hr))) _).
      apply Rplus_le_compat; [apply Rplus_le_compat; [apply Rplus_le_compat |] |];
        (apply Rmult_le_compat_l; [linarith |]).
      - exact (ks_le m hm i (u t) (lv t)).
      - exact (Rle_of_eq _ _ (kc_eq m i (u t))).
      - exact (ktail_le mup (Rlt_le_incl _ _ hmup) m hm i e (u t) (lv t)).
      - exact (ktail_le mum (Rlt_le_incl _ _ hmum) m hm i e (u t) (lv t)). }
    refine (Rle_trans _ _ _ (sum_range_le _ _ T (fun t _ => pt t)) _).
    rewrite !sum_range_plus.
    pose proof (Rlt_le_incl _ _ (bt_pos i)) as b0.
    assert (s1 : sum_range (fun t => 4 * (bt i * (s_num m i * s_num m i) * F1 t)) T
                 ≤ 4 * (bt i * (s_num m i * s_num m i) * (/ 1 * Rpower (iter_ln (S m) a) (- 1)))).
    { apply sum_scaled_le; [linarith |].
      apply sum_scaled_le; [exact (Rmult_le_pos _ _ b0 (Rle_0_sqr _)) |].
      exact (iter_ln_series_le (S m) 1 Rlt_0_1 a (fun r hr => ha r (leq_trans hr hm)) T). }
    assert (s2 : sum_range (fun t => 54 * (bt i * F2 t)) T
                 ≤ 54 * (bt i * (c_num m i * c_num m i * / iter_ln m a))).
    { apply sum_scaled_le; [linarith |]. apply sum_scaled_le; [exact b0 |].
      exact (level_sq_series m a (c_num m i) (fun r hr => ha r (hm' r hr)) T). }
    assert (s3 : forall mu, 0 < mu ->
              sum_range (fun t => 108 * (bt i * exp (2 * mu * (supp_shift X sep eta heta Ms m i + 3))
                                         * F3 mu t)) T
              ≤ 108 * (bt i * exp (2 * mu * (supp_shift X sep eta heta Ms m i + 3))
                       * (/ (2 * mu) * Rpower (iter_ln 0 a) (- (2 * mu))))).
    { intros mu hmu. apply sum_scaled_le; [linarith |].
      apply sum_scaled_le; [exact (Rmult_le_pos _ _ b0 (Rlt_le_incl _ _ (exp_pos _))) |].
      assert (h2 : 0 < 2 * mu) by linarith.
      exact (iter_ln_series_le 0 (2 * mu) h2 a (fun r hr => ha r (leq_trans hr (leq_zero_l _))) T). }
    unfold supp_series_bound.
    apply Rplus_le_compat; [apply Rplus_le_compat; [apply Rplus_le_compat |] |].
    - exact s1.
    - exact s2.
    - exact (s3 mup hmup).
    - exact (s3 mum hmum).
  Qed.

End Series.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta).

  (** With no stages, [Sₙ = 0]. *)
  Example s_num_no_stages (m : nat) (i : Fin N) : s_num X sep eta heta 0 m i = 0 := idpath.

  (** At stage [0], [Cₙ] is an empty sum. *)
  Example c_num_zero (Ms : nat) (i : Fin N) : c_num X sep eta heta Ms 0 i = 0 := idpath.

  (** A tail of [δₙ], unfolded. *)
  Example tail_point_unfold (Ms : nat) (mu : R) (i : Fin N) (t : R)
    : tail_point X sep eta heta Ms mu i t
      = exp (- (mu * (dot (X i) (q_stage X sep eta heta Ms t) - 3))) := idpath.

  (** The series bound, unfolded at stage [0]. *)
  Example supp_series_bound_zero (Ms : nat) (mup mum : R) (i : Fin N) (a : R)
    : supp_series_bound X sep eta heta Ms mup mum 0 i a
      = 4 * (tilde_beta X sep eta heta i * (s_num X sep eta heta Ms 0 i * s_num X sep eta heta Ms 0 i)
             * (/ 1 * Rpower (iter_ln 1 a) (- 1)))
        + 54 * (tilde_beta X sep eta heta i * (0 * 0 * / a))
        + 108 * (tilde_beta X sep eta heta i
                 * exp (2 * mup * (supp_shift X sep eta heta Ms 0 i + 3))
                 * (/ (2 * mup) * Rpower a (- (2 * mup))))
        + 108 * (tilde_beta X sep eta heta i
                 * exp (2 * mum * (supp_shift X sep eta heta Ms 0 i + 3))
                 * (/ (2 * mum) * Rpower a (- (2 * mum)))) := idpath.

End Examples.
