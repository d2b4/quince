(** Jaakkola, Jordan and Singh's lemma 3 for the clipped recursion: with
    [0 ≤ βₜ ≤ αₜ ≤ 1], each [Σₜ αₜ,ᵢ] divergent and a factor
    [0 < γ < 1], the run [xₜ₊₁ = clip_C ((1 - αₜ) xₜ + γ ‖xₜ‖ βₜ)] from
    [‖x₀‖ ≤ C] tends to 0 almost surely. By [MDP/JaakkolaTailProb] the
    event [Eₖ] that the norm is eventually at most [C (1 + ε)⁻ᵏ] has
    probability at least [∏ⱼ₍ₖ (1 - εʲ⁺¹)], which is at least [1 - δ]
    for every [k] once [ε] is small ([Analysis/PowerProduct]). The
    [Eₖ] decrease, so their meet has probability at least [1 - δ] by
    continuity from above, and on it the norm tends to 0. A union of
    such meets over [δ = 1/(m + 1)] has probability 1.

    Re-proved from FormalML (QLearn/jaakkola_vector, [lemma3_almost],
    lines 1832-2235 read; the module names no author; IBM's FormalML
    project).
    Changes: the probability of the event of convergence bounded below
    by [1 - δ] for each [δ] through one measurable event per [δ], and
    their union taken, in place of a limit of the products as [ε] tends
    to 0 and a measurable event of convergence; the products bounded
    uniformly by [prod_pow_near_one] rather than through their limits;
    [ε] chosen as a minimum of three bounds, with the margin of
    [Analysis/AveragingLimit].
    Against Lemma 3 of the paper (Jaakkola, Jordan and Singh, Neural
    Computation 6(6), 1994; p. 15 of the authors' copy), whose proof
    clips as here: [βₜ ≤ αₜ ≤ 1] at every point almost surely in place
    of [E{βₙ(x) | Pₙ} ≤ E{αₙ(x) | Pₙ}]; the lemma's square-summability,
    divergent [Σ βₙ] and conditional independence of [αₙ] and [βₙ] not
    used.

    Contents:
    1. Eventual bounds
    2. The meet of the decreasing events
    3. Lemma 3

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/jaakkola_vector (`lemma3_almost`,
    lines 1832-2235 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886;
    7583 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations DecField
  RangeSum Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Archimedean
  Abs Dist MinMax Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitOrder ProductDivergent
  AveragingLimit PowerProduct.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra Borel
  MeasurableMap MeasureMonotone MeasureContinuity ExtendedSeries
  AlmostEverywhere.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation.
From Quince.MDP Require Import TsitsiklisNorm JaakkolaClip JaakkolaTailProb.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Eventual bounds *)

(** [Y m ≤ c] for every [m] from some point on. *)
Definition eventually_le `{ua : Univalence}
    {X : Type} (Y : nat -> X -> R) (c : R) : X -> HProp
  := sup (fun N => tail_le Y c N).

Lemma eventually_le_mono `{ua : Univalence}
    {X : Type} (Y : nat -> X -> R) (c c' : R) (h : c ≤ c')
  : subset (eventually_le Y c) (eventually_le Y c').
Proof.
  intros z w. refine (Trunc_functor _ _ w). intros [N t]. exact (N; fun m => Rle_trans _ _ _ (t m) h).
Qed.

Example eventually_le_const `{ua : Univalence}
    {X : Type} (c : R) (z : X) : eventually_le (fun _ _ => c) c z
  := tr (0%nat; tail_le_const c 0 z).

(** The geometric bounds [C (1 + ε)⁻ᵏ]. *)
Definition shrink `{lem : ExcludedMiddle} `{ua : Univalence}
    (C eps : R) (k : nat) : R := C * pow (/ (1 + eps)) k.

Example shrink_zero `{lem : ExcludedMiddle} `{ua : Univalence} (C eps : R) : shrink C eps 0 = C.
Proof. unfold shrink. rewrite pow_0. exact (Rmult_1_r C). Qed.

Lemma shrink_succ_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (C eps : R) (hC : 0 ≤ C) (heps : 0 ≤ eps) (k : nat) : shrink C eps (S k) ≤ shrink C eps k.
Proof.
  unfold shrink. rewrite pow_S.
  pose proof (Rinv_pos _ (ltac:(linarith) : 0 < 1 + eps)) as p.
  pose proof (Rinv_le_contravar _ _ Rlt_0_1 (ltac:(linarith) : 1 ≤ 1 + eps)) as q. rewrite decfield_inv_one in q.
  pose proof (Rmult_le_pos _ _ hC (pow_le _ k (Rlt_le_incl _ _ p))) as a.
  pose proof (Rmult_le_compat_r _ _ _ a q) as b.
  assert (e : C * (/ (1 + eps) * pow (/ (1 + eps)) k) = / (1 + eps) * (C * pow (/ (1 + eps)) k)) by cring_paths.
  rewrite e. rewrite Rmult_1_l in b. exact b.
Qed.

Section Lemma3.
  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R).
  Context (n : nat) (C g : R) (hC : 0 < C) (hg : 0 < g) (hg1 : g < 1)
    (alpha beta x : nat -> Fin n -> X -> R).

  Local Notation Y := (fun t z => vmax_abs n (fun j => x t j z)).

  Lemma measurable_eventually_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (mx : forall t i, IsMeasurableMap (x t i)) (c : R) : is_measurable (eventually_le Y c).
  Proof. exact (measurable_sup _ (fun N => measurable_T n x mx c N)). Qed.

  (** * 2. The meet of the decreasing events *)

  Definition shrink_meet `{lem : ExcludedMiddle} `{ua : Univalence}
      (eps : R) : X -> HProp := inf_seq (fun k => eventually_le Y (shrink C eps k)).

  Lemma measurable_shrink_meet `{lem : ExcludedMiddle} `{ua : Univalence}
      (mx : forall t i, IsMeasurableMap (x t i)) (eps : R) : is_measurable (shrink_meet eps).
  Proof. exact (measurable_inf_seq _ (fun k => (measurable_eventually_le mx) _)). Qed.

  Lemma prob_eventually_shrink `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mx : forall t i, IsMeasurableMap (x t i))
      (ha : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (hd : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hx0 : forall z, vmax_abs n (fun j => x 0%nat j z) ≤ C)
      (hrec : forall t i z, x (S t) i z
                          = clip n C (fun j => (1 - alpha t j z) * x t j z + g * vmax_abs n (fun j => x t j z) * beta t j z) i)
      (eps : R) (heps : 0 < eps) (heps1 : eps < 1)
    (hm : g + (1 - g) / 2 ≤ / (1 + eps)) (k : nat)
    : prod_range (fun j => 1 - pow eps (S j)) k ≤ P (eventually_le Y (shrink C eps k)).
  Proof.
    refine (Trunc_rec _ (tail_iter P n C g hC (Rlt_le_incl _ _ hg) hg1 alpha beta x mx ha hb0 hba hd hx0 hrec eps
                           heps hm (fun j => pow eps (S j)) (fun j => pow_lt _ _ heps) _ k)).
    - intros [N hN]. refine (Rle_trans _ _ _ (hN N (leq_refl N)) _).
      exact (measure_mono P _ _ (measurable_T n x mx _ N) (measurable_eventually_le mx _)
               (subset_sup_in (fun N => tail_le Y (shrink C eps k) N) N)).
    - intros j. exact (Rle_lt_trans _ _ _ (snd (pow_succ_bounds eps (Rlt_le_incl _ _ heps) heps1 j)) heps1).
  Qed.

  Lemma prob_shrink_meet `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mx : forall t i, IsMeasurableMap (x t i))
      (ha : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (hd : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hx0 : forall z, vmax_abs n (fun j => x 0%nat j z) ≤ C)
      (hrec : forall t i z, x (S t) i z
                          = clip n C (fun j => (1 - alpha t j z) * x t j z + g * vmax_abs n (fun j => x t j z) * beta t j z) i)
      (eps d : R) (heps : 0 < eps) (heps1 : eps < 1) (hm : g + (1 - g) / 2 ≤ / (1 + eps))
    (hd0 : 0 < d) (hed : eps ≤ d / (1 + d))
    : 1 - d ≤ P (shrink_meet eps).
  Proof.
    refine (Un_cv_ge_const _ _ _ (measure_continuous_above P _ (fun k => (measurable_eventually_le mx) _) _) _).
    - intros k. exact (eventually_le_mono _ _ _ (shrink_succ_le C eps (Rlt_le_incl _ _ hC) (Rlt_le_incl _ _ heps) k)).
    - intros k. exact (Rle_trans _ _ _ (prod_pow_near_one d eps hd0 (Rlt_le_incl _ _ heps) hed k)
                         (prob_eventually_shrink mx ha hb0 hba hd hx0 hrec eps heps heps1 hm k)).
  Qed.

  Lemma shrink_meet_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (eps : R) (heps : 0 < eps) (z : X) (h : shrink_meet eps z)
    : Un_cv (fun t => vmax_abs n (fun j => x t j z)) 0.
  Proof.
    intros e he.
    refine (Trunc_rec _ (geometric_shrink_cv C eps heps e he)). intros [K hK].
    refine (Trunc_functor _ _ (h K)). intros [N hN]. exists N. intros t ht.
    pose proof (hN (t - N)%nat) as b. cbn in b. rewrite (nat_add_sub_l_cancel ht) in b.
    pose proof (hK K (leq_refl K)) as d. unfold Rdist in d |- *.
    pose proof (Rle_abs (C * pow (/ (1 + eps)) K - 0)).
    pose proof (vmax_abs_nonneg n (fun j => x t j z)) as v0.
    rewrite (Rabs_pos_eq (vmax_abs n _ - 0) (ltac:(linarith) : 0 ≤ vmax_abs n (fun j => x t j z) - 0)).
    unfold shrink in b. linarith.
  Qed.

  (** * 3. Lemma 3 *)

  (** The size of [ε] for [δ = 1/(m + 1)]. *)
  Definition shrink_eps `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) : R
    := Rmin (contraction_margin (g + (1 - g) / 2))
         (Rmin (/ INR (S m) / (1 + / INR (S m))) (/ (1 + 1))).

  Lemma shrink_eps_spec `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat)
    : (0 < shrink_eps m) * (shrink_eps m < 1) * (g + (1 - g) / 2 ≤ / (1 + shrink_eps m))
      * (shrink_eps m ≤ / INR (S m) / (1 + / INR (S m))).
  Proof.
    destruct (contraction_margin_mid g hg hg1) as [c0 c1].
    pose proof (Rinv_pos _ (INR_S_pos m)) as d0.
    pose proof (Rmult_lt_0_compat _ _ d0 (Rinv_pos _ (ltac:(linarith) : 0 < 1 + / INR (S m)))) as d1.
    pose proof (Rinv_pos _ (ltac:(linarith) : (0 : R) < 1 + 1)) as h0.
    assert (h1 : / (1 + 1) < (1 : R)).
    { refine (Rlt_le_trans _ _ _ (Rinv_lt_contravar _ _ Rlt_0_1 (ltac:(linarith) : (1 : R) < 1 + 1)) _).
      rewrite decfield_inv_one. exact (Rle_refl 1). }
    unfold shrink_eps.
    pose proof (Rmin_l (contraction_margin (g + (1 - g) / 2)) (Rmin (/ INR (S m) / (1 + / INR (S m))) (/ (1 + 1)))) as m1.
    pose proof (Rmin_r (contraction_margin (g + (1 - g) / 2)) (Rmin (/ INR (S m) / (1 + / INR (S m))) (/ (1 + 1)))) as m2.
    pose proof (Rmin_l (/ INR (S m) / (1 + / INR (S m))) (/ (1 + 1))) as m3.
    pose proof (Rmin_r (/ INR (S m) / (1 + / INR (S m))) (/ (1 + 1))) as m4.
    pose proof (Rmin_pos _ _ c0 (Rmin_pos _ _ d1 h0)) as p.
    set (cm := contraction_margin (g + (1 - g) / 2)) in *. set (ep := Rmin cm _) in *.
    refine (p, _, _, _).
    - linarith.
    - refine (Rle_trans _ _ _ c1 (Rinv_le_contravar (1 + ep) (1 + cm) _ _)); linarith.
    - linarith.
  Qed.

  (** The union over [m] of the meets for [ε = shrink_eps m]. *)
  Definition shrink_union `{lem : ExcludedMiddle} `{ua : Univalence}
      : X -> HProp := sup (fun m => shrink_meet (shrink_eps m)).

  Lemma prob_shrink_union `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mx : forall t i, IsMeasurableMap (x t i))
      (ha : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (hd : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hx0 : forall z, vmax_abs n (fun j => x 0%nat j z) ≤ C)
      (hrec : forall t i z, x (S t) i z
                          = clip n C (fun j => (1 - alpha t j z) * x t j z + g * vmax_abs n (fun j => x t j z) * beta t j z) i)
      : P shrink_union = 1.
  Proof.
    pose proof (measurable_sup _ (fun m => (measurable_shrink_meet mx) (shrink_eps m))) as mH.
    assert (pm : forall m, 1 - / INR (S m) ≤ P shrink_union).
    { intros m. destruct (shrink_eps_spec m) as [[[p0 p1] p2] p3].
      refine (Rle_trans _ _ _ (prob_shrink_meet mx ha hb0 hba hd hx0 hrec _ _ p0 p1 p2 (Rinv_pos _ (INR_S_pos m)) p3) _).
      exact (measure_mono P _ _ (measurable_shrink_meet mx _) mH
               (subset_sup_in (fun m => shrink_meet (shrink_eps m)) m)). }
    assert (q : 1 - P shrink_union ≤ 0).
    { apply Rle_0_epsilon. intros e he. refine (Trunc_rec _ (archimedes_inv e he)). intros [m hm].
      pose proof (pm m). linarith. }
    pose proof (prob_le_one P shrink_union mH) as l. exact (Rle_antisym _ _ l (ltac:(linarith))).
  Qed.

  Theorem jaakkola_lemma3_clipped `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (mx : forall t i, IsMeasurableMap (x t i))
      (ha : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (hd : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hx0 : forall z, vmax_abs n (fun j => x 0%nat j z) ≤ C)
      (hrec : forall t i z, x (S t) i z
                          = clip n C (fun j => (1 - alpha t j z) * x t j z + g * vmax_abs n (fun j => x t j z) * beta t j z) i)
      : ae (pmeasure P) (fun z => Un_cv (fun t => vmax_abs n (fun j => x t j z)) 0).
  Proof.
    pose proof (measurable_sup _ (fun m => (measurable_shrink_meet mx) (shrink_eps m))) as mH.
    refine (Build_ae (pmeasure P) (complement shrink_union) (measurable_compl _ mH) _ _).
    - unfold pmeasure. rewrite (prob_compl P shrink_union mH), (prob_shrink_union mx ha hb0 hba hd hx0 hrec).
      refine (ap of_real _ @ of_real_zero). cring_paths.
    - intros z nz. destruct (LEM (shrink_union z) _) as [u | u]; [| destruct (nz u)].
      refine (Trunc_rec _ u). intros [m hm]. exact (shrink_meet_cv _ (fst (fst (fst (shrink_eps_spec m)))) z hm).
  Qed.
End Lemma3.
