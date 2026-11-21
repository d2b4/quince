(** The probabilistic steps of Jaakkola, Jordan and Singh's lemma 3. The
    tail event [T c k] says that the run's norm stays at most [c] from
    time [k] on; it is measurable and grows with [k]. If almost every
    outcome of an event [B] lies in some [A k] of an increasing
    sequence, then [P (B ∩ A k)] is eventually within [δ] of [P B], by
    continuity from below. For the clipped recursion of
    [MDP/JaakkolaCompare] this turns a tail bound [c] held with
    probability [p] into a tail bound [c'] held with probability
    [p (1 - ε)], whenever [γ c < c']; [k] such steps from the clip
    radius [C] give the bound [C (1 + ε₁)⁻ᵏ] with probability
    [∏ⱼ₍ₖ (1 - εⱼ)].

    Re-proved from FormalML (QLearn/jaakkola_vector,
    [lemma3_helper_vector_forall_almost_eventually_le],
    [rvmaxabs_vecrvclip],
    [lemma3_vector_forall_eventually_cond_prob_almost],
    [lemma3_vector_forall_eventually_prob_inter_almost],
    [lemma3_vector_forall_eventually_prob_almost],
    [lemma3_vector_forall_eventually_prob_iter_almost] and [_alt], lines
    811-846 and 1433-1788 read; QLearn/vecslln,
    [conv_as_prob_1_forall] and [conv_as_prob_1_eps_forall], lines
    58-109 and 304-322 read; the modules name no author; IBM's FormalML
    project).
    Changes: the source conditions on the event of the tail bound by
    restricting the probability space to it; here continuity from
    below on [B ∩ A k] gives the same bound with no conditioned space;
    the product over [j < k] in place of [j ≤ k], so [k = 0] is the
    sure event; the bound [C (1 + ε₁)⁻ᵏ] written with [pow]; only the
    start bounded by [C] as a hypothesis, the later iterates being
    clipped to it.
    The steps are of the proof of Lemma 3 of Jaakkola, Jordan and
    Singh (Neural Computation 6(6), 1994, p. 1199), which repeats the
    bound for [C_k = C_{k-1}/(1 + ε)]; this file is those steps, not the
    lemma.

    Contents:
    1. Tail events
    2. Eventual tails as probabilities
    3. One step and [k] steps

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/jaakkola_vector
    (`lemma3_helper_vector_forall_almost_eventually_le`, `rvmaxabs_vecrvclip`,
    `lemma3_vector_forall_eventually_cond_prob_almost`, `_prob_inter_almost`,
    `_prob_almost`, `_prob_iter_almost`, `_prob_iter_alt_almost`, lines
    811-846 and 1433-1788 read), QLearn/vecslln (`conv_as_prob_1_forall`,
    `conv_as_prob_1_eps_forall`, lines 58-109 and 304-322 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 7583 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations RangeSum
  Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Dist
  Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import ProductDivergent InfiniteProduct.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra Borel
  MeasurableMap MeasurableReal FiniteMeasure MeasureMonotone MeasureContinuity
  AlmostEverywhere.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation.
From Quince.MDP Require Import TsitsiklisNorm JaakkolaClip JaakkolaCompare.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Tail events *)

(** [Y (m + k) ≤ c] for every [m]. *)
Definition tail_le `{ua : Univalence}
    {X : Type} (Y : nat -> X -> R) (c : R) (k : nat) : X -> HProp
  := inf_seq (fun m => preimage (Y (m + k)%nat) (ray_le c)).

Lemma tail_le_succ `{ua : Univalence} {X : Type} (Y : nat -> X -> R) (c : R) (k : nat)
  : subset (tail_le Y c k) (tail_le Y c (S k)).
Proof.
  intros z h m. change (Y (m + S k)%nat z ≤ c). rewrite nat_add_succ_r. exact (h (S m)).
Qed.

Example tail_le_const `{ua : Univalence}
    {X : Type} (c : R) (k : nat) (z : X) : tail_le (fun _ _ => c) c k z
  := fun _ => Rle_refl c.

Section Tails.
  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R).

  Lemma measurable_tail_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (Y : nat -> X -> R) (mY : forall t, IsMeasurableMap (Y t)) (c : R) (k : nat)
    : is_measurable (tail_le Y c k).
  Proof.
    refine (measurable_inf_seq _ (fun m => _)).
    exact (measurable_real_le (Y (m + k)%nat) (IsMeasurableMap0 := mY _) c).
  Qed.

  (** * 2. Eventual tails as probabilities *)

  Lemma prob_ae_null `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (Q : X -> Type) (a : ae (pmeasure P) Q) : P (ae_null a) = 0.
  Proof. exact (of_real_eq_zero _ (measure_nonneg _ (ae_measurable a)) (ae_zero a)). Qed.

  Theorem prob_eventually_inter `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (B : X -> HProp) (mB : is_measurable B) (A : nat -> X -> HProp)
    (mA : forall k, is_measurable (A k)) (inc : forall k, subset (A k) (A (S k)))
    (h : ae (pmeasure P) (fun z => B z -> merely {k : nat & A k z})) (d : R) (hd : 0 < d)
    : merely {N : nat & forall k, (N <= k)%nat -> P B - d ≤ P (B ⊓ A k)}.
  Proof.
    pose (U := fun k => B ⊓ A k).
    assert (mU : forall k, is_measurable (U k)) by exact (fun k => measurable_meet _ _ mB (mA k)).
    assert (incU : forall k, subset (U k) (U (S k))) by exact (fun k z w => (fst w, inc k z (snd w))).
    pose proof (measurable_sup U mU) as mS.
    assert (hB : P B ≤ P (sup U)).
    { pose proof (ae_measurable h) as mN.
      assert (s : subset B (sup U ⊔ ae_null h)).
      { intros z b. destruct (LEM (ae_null h z) _) as [nz | nz]; [exact (tr (inr nz)) |].
        refine (tr (inl _)). refine (Trunc_functor _ _ (ae_holds h z nz b)). intros [k a]. exact (k; (b, a)). }
      pose proof (measure_mono P _ _ mB (measurable_join _ _ mS mN) s) as m1.
      pose proof (measure_join_meet P _ _ mS mN) as e.
      pose proof (measure_nonneg (mu := P) _ (measurable_meet _ _ mS mN)).
      pose proof (Rle_rewrite_r e (Rle_refl _)). pose proof (Rle_rewrite_r (prob_ae_null _ h) (Rle_refl _)).
      linarith. }
    refine (Trunc_functor _ _ (measure_continuous_below P U mU incU d hd)). intros [N hN].
    exists N. intros k hk. pose proof (hN k hk) as e. unfold Rdist in e.
    pose proof (Rle_abs (- (P (U k) - P (sup U)))) as e'. rewrite Rabs_Ropp in e'.
    change (P B - d ≤ P (U k)). linarith.
  Qed.

  (** * 3. One step and [k] steps *)

  Context (n : nat) (C g : R) (hC : 0 < C) (hg : 0 ≤ g) (hg1 : g < 1)
    (alpha beta x : nat -> Fin n -> X -> R).

  Local Notation T := (tail_le (fun t z => vmax_abs n (fun j => x t j z))).

  Lemma measurable_T `{lem : ExcludedMiddle} `{ua : Univalence}
      (mx : forall t i, IsMeasurableMap (x t i)) (c : R) (k : nat) : is_measurable (T c k).
  Proof. exact (measurable_tail_le _ (fun t => measurable_vmax_abs n (x t) (mx t)) c k). Qed.

  Lemma ae_tail_eventually `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (ha : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (hd : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hrec : forall t i z, x (S t) i z
                          = clip n C (fun j => (1 - alpha t j z) * x t j z + g * vmax_abs n (fun j => x t j z) * beta t j z) i)
      (c c' : R) (hc : g * c < c') (k : nat)
    : ae (pmeasure P) (fun z => T c k z -> merely {K : nat & T c' K z}).
  Proof.
    refine (ae_mono _ _ _ _ (ae_and _ _ _ (ae_and _ _ _ ha hb0) (ae_and _ _ _ hba hd))).
    intros z [[a b] [ba d]] t.
    exact (tail_bound_eventually n C g hg (fun t i => alpha t i z) (fun t i => beta t i z) (fun t i => x t i z)
             (fun t i => fst (a t i)) (fun t i => snd (a t i)) (fun t i => b t i) (fun t i => ba t i)
             (fun t i => hrec t i z) k c c' hc t d).
  Qed.

  Theorem tail_step `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mx : forall t i, IsMeasurableMap (x t i))
      (ha : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (hd : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hrec : forall t i z, x (S t) i z
                          = clip n C (fun j => (1 - alpha t j z) * x t j z + g * vmax_abs n (fun j => x t j z) * beta t j z) i)
      (c c' : R) (hc : g * c < c') (p e : R) (hp : 0 < p) (he : 0 < e)
    (h : merely {N : nat & forall k, (N <= k)%nat -> p ≤ P (T c k)})
    : merely {N : nat & forall k, (N <= k)%nat -> p * (1 - e) ≤ P (T c' k)}.
  Proof.
    refine (Trunc_rec _ h). intros [N hN].
    refine (Trunc_functor _ _ (prob_eventually_inter (T c N) (measurable_T mx c N) (T c') (measurable_T mx c')
                                 (fun k => tail_le_succ _ c' k) (ae_tail_eventually ha hb0 hba hd hrec c c' hc N) (p * e)
                                 (Rmult_lt_0_compat _ _ hp he))).
    intros [M hM]. exists M. intros k hk.
    pose proof (hM k hk). pose proof (hN N (leq_refl N)).
    pose proof (measure_mono P _ _ (measurable_meet _ _ (measurable_T mx c N) (measurable_T mx c' k)) (measurable_T mx c' k)
                  (subset_meet_r _ _)).
    assert (q : p * (1 - e) = p - p * e) by cring_paths. rewrite q. linarith.
  Qed.

  Lemma norm_le_C `{lem : ExcludedMiddle} `{ua : Univalence}
      (hx0 : forall z, vmax_abs n (fun j => x 0%nat j z) ≤ C)
      (hrec : forall t i z, x (S t) i z
                          = clip n C (fun j => (1 - alpha t j z) * x t j z + g * vmax_abs n (fun j => x t j z) * beta t j z) i)
      (t : nat) (z : X) : vmax_abs n (fun j => x t j z) ≤ C.
  Proof.
    destruct t as [| t]; [exact (hx0 z) |].
    refine (transport (fun v => vmax_abs n v ≤ C) (path_forall _ _ (fun i => (hrec t i z)^)) _).
    exact (clip_le n C hC _).
  Qed.

  Theorem tail_iter `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mx : forall t i, IsMeasurableMap (x t i))
      (ha : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (hd : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hx0 : forall z, vmax_abs n (fun j => x 0%nat j z) ≤ C)
      (hrec : forall t i z, x (S t) i z
                          = clip n C (fun j => (1 - alpha t j z) * x t j z + g * vmax_abs n (fun j => x t j z) * beta t j z) i)
      (eps : R) (heps : 0 < eps) (hm : g + (1 - g) / 2 ≤ / (1 + eps))
    (e : nat -> R) (he0 : forall j, 0 < e j) (he1 : forall j, e j < 1) (k : nat)
    : merely {N : nat & forall m, (N <= m)%nat
                                  -> prod_range (fun j => 1 - e j) k ≤ P (T (C * pow (/ (1 + eps)) k) m)}.
  Proof.
    induction k as [| k IH].
    - refine (tr (0%nat; fun m _ => _)). rewrite pow_0, Rmult_1_r.
      exact (Rle_rewrite_l probability_top
               (measure_mono P ⊤ _ measurable_top (measurable_T mx C m) (fun z _ t => (norm_le_C hx0 hrec) _ z))).
    - pose proof (pow_lt (/ (1 + eps)) k (Rinv_pos _ (ltac:(linarith) : 0 < 1 + eps))) as hk.
      pose proof (Rmult_lt_0_compat _ _ hC hk) as hc.
      assert (lt : g * (C * pow (/ (1 + eps)) k) < C * pow (/ (1 + eps)) (S k)).
      { assert (e1 : C * pow (/ (1 + eps)) (S k) = / (1 + eps) * (C * pow (/ (1 + eps)) k))
          by (rewrite pow_S; cring_paths).
        rewrite e1.
        refine (Rlt_le_trans _ ((g + (1 - g) / 2) * (C * pow (/ (1 + eps)) k)) _ _
                  (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hc) hm)).
        exact (Rmult_lt_compat_r _ _ _ hc (ltac:(linarith) : g < g + (1 - g) / 2)). }
      pose proof (tail_step mx ha hb0 hba hd hrec _ _ lt _ (e k)
                    (prod_range_pos _ (fun j => (ltac:(pose proof (he1 j); linarith) : 0 < 1 - e j)) k)
                    (he0 k) IH) as s.
      refine (Trunc_functor _ _ s). intros [N hN]. exists N. intros m hm'.
      rewrite prod_range_S. exact (hN m hm').
  Qed.
End Tails.
