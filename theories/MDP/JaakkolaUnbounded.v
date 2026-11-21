(** The theorem of Jaakkola, Jordan and Singh without the bound on the
    iterates. Under the hypotheses of [MDP/JaakkolaBounded] less the
    almost-sure bound on the iterates, the conditional second moments of
    the noise are at most [A (1 + ‖xₜ‖)² ≤ 2A + 2A Mₜ²], [Mₜ] the
    running maximum of the norms, and the drift at most [γ ‖xₜ‖ + 0], so
    Tsitsiklis's theorem 1 with step sizes [α] and [β]
    ([MDP/TsitsiklisBeta]) bounds the iterates almost surely, and the
    bounded theorem applies: [xₜ] tends to 0 almost surely.

    Re-proved from FormalML (QLearn/jaakkola_vector,
    [jaakkola_tsitsiklis_coefs1], [Jaakkola_alpha_beta_unbounded], lines
    4593-4602 and 4650-4884 read; [jaakkola_tsitsiklis_coefs2] and its
    variants, lines 4603-4649, not needed; the module names no author;
    IBM's FormalML project).
    Changes: coordinates [Fin n]; the drift and the noise given apart;
    [(1 + y)² ≤ 2 + 2y²] in place of [3 + 3y²]; [Σ βₜ²] bounded as a
    second form beside upstream's uniform tails.
    Against Theorem 1 of the paper (Jaakkola, Jordan and Singh, Neural
    Computation 6(6), 1994; pp. 6 and 15 of the authors' copy), as in
    [MDP/JaakkolaBounded]: [βₜ ≤ αₜ ≤ 1] at every point almost surely in
    place of [E{βₙ | Pₙ} ≤ E{αₙ | Pₙ}]; [Σ βₜ²] below a constant; the
    maximum norm; the noise square integrable.

    Contents:
    1. The moment bound
    2. The theorem

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/jaakkola_vector
    (`jaakkola_tsitsiklis_coefs1`, `Jaakkola_alpha_beta_unbounded`, lines
    4593-4602 and 4650-4884 read; `jaakkola_tsitsiklis_coefs2` and its
    variants, lines 4603-4649, not needed; lines 4138-4592 off the path);
    commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 7583 upstream lines;
    reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations Orders RangeSum
  OrderedSquares Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries AlmostEverywhere LpIntegrable L2Hilbert
  CondExpL2 CondExpPos.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 TsitsiklisNorm TsitsiklisScale TsitsiklisBeta JaakkolaBounded.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The moment bound *)

(** [A (1 + y)² ≤ 2A + 2A M²] for [0 ≤ y ≤ M]. *)
Lemma moment_one_plus_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (A y M : R) (hA : 0 ≤ A) (hy : 0 ≤ y) (hyM : y ≤ M)
  : A * ((1 + y) * (1 + y)) ≤ 2 * A + 2 * A * (M * M).
Proof.
  pose proof (Rle_0_sqr (1 - y)) as s.
  pose proof (mult_le_both _ _ _ _ hy hy hyM hyM) as m.
  assert (q : (1 + y) * (1 + y) = 2 + 2 * (y * y) - (1 - y) * (1 - y)) by cring_paths.
  assert (k : (1 + y) * (1 + y) ≤ 2 + 2 * (M * M)) by (rewrite q; linarith).
  pose proof (Rmult_le_compat_l _ _ _ hA k) as l.
  assert (q' : A * (2 + 2 * (M * M)) = 2 * A + 2 * A * (M * M)) by cring_paths.
  rewrite q' in l. exact l.
Qed.

Example moment_one_plus_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (A : R) (hA : 0 ≤ A) : A * ((1 + 0) * (1 + 0)) ≤ 2 * A + 2 * A * (0 * 0)
  := moment_one_plus_le A 0 0 hA (Rle_refl 0) (Rle_refl 0).

(** * 2. The theorem *)

Section Unbounded.
  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context {n : nat} (x alpha beta w Fd : nat -> Fin n -> X -> R) (g A : R) (hg0 : 0 < g) (hg1 : g < 1)
    (hA : 0 ≤ A)
    (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z)).

  Local Notation M := (fun t z => runmax (fun s => vmax_abs n (fun j => x s j z)) t).

  (** The bound of Tsitsiklis's theorem 1, [2A + 2A Mₜ²]. *)
  Lemma moment_runmax `{lem : ExcludedMiddle} `{ua : Univalence}
      (hv : forall t i, {h : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) h)
                           (ae (pmeasure P) (fun z => h z ≤ of_real
                              (A * ((1 + vmax_abs n (fun j => x t j z)) * (1 + vmax_abs n (fun j => x t j z))))))})
      (t : nat) (i : Fin n)
    : {h : X -> ennreal
       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) h)
           (ae (pmeasure P) (fun z => h z ≤ of_real (2 * A + 2 * A * (M t z * M t z))))}.
  Proof.
    destruct (hv t i) as [h [hc hle]]. exists h. refine (hc, _).
    refine (ae_mono _ _ _ _ hle). intros z k.
    pose proof (vmax_abs_nonneg n (fun j => x t j z)) as h0.
    pose proof (runmax_ge (fun s => vmax_abs n (fun j => x s j z)) t) as h1. cbn beta in h1.
    pose proof (moment_one_plus_le A _ _ hA h0 h1) as l.
    exact (transitivity k (of_real_le _ _ l)).
  Qed.

  Local Lemma hF0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ g * vmax_abs n (fun j => x t j z)))
      : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ g * vmax_abs n (fun j => x t j z) + 0).
  Proof. refine (ae_mono _ _ _ _ hF). intros z h t i. pose proof (h t i). linarith. Qed.

  Local Lemma h2A `{lem : ExcludedMiddle} `{ua : Univalence} : 0 ≤ 2 * A.
  Proof. linarith. Qed.

  (** With [Σ βₜ(i)²] bounded almost surely. *)
  Theorem jaakkola_unbounded `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {h : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) h)
                           (ae (pmeasure P) (fun z => h z ≤ of_real
                              (A * ((1 + vmax_abs n (fun j => x t j z)) * (1 + vmax_abs n (fun j => x t j z))))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ g * vmax_abs n (fun j => x t j z)))
      (Cb : R)
    (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => beta t i z * beta t i z) N ≤ Cb))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof.
    pose proof (tsitsiklis_theorem1_beta P F x alpha beta w Fd g 0 (2 * A) (2 * A) (Rlt_le_incl _ _ hg0) hg1
                  (Rle_refl 0) h2A h2A hrec mx0 ma mb mF mw ha01 hb0 hba ha hce (moment_runmax hv) (hF0 hF) Cb hC) as hbd.
    exact (jaakkola_bounded P F x alpha beta w Fd g A hg0 hg1 hA hrec mx0 ma mb mF mw ha01 hb0 hba ha hce hv hF
             hbd Cb hC).
  Qed.

  (** With the tails of [Σ βₜ(i)²] from [N] on bounded almost surely. *)
  Theorem jaakkola_unbounded_uniform `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mb : forall i, IsAdapted F (fun t => beta t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha t i z) * (alpha t i z ≤ 1)))
      (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
      (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {h : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) h)
                           (ae (pmeasure P) (fun z => h z ≤ of_real
                              (A * ((1 + vmax_abs n (fun j => x t j z)) * (1 + vmax_abs n (fun j => x t j z))))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ g * vmax_abs n (fun j => x t j z)))
      (eps : R) (N : nat)
    (hT : forall i, ae (pmeasure P) (fun z => forall L, sum_range (fun k => beta (N + k)%nat i z
                                                                       * beta (N + k)%nat i z) L ≤ eps))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof.
    pose proof (tsitsiklis_theorem1_beta_uniform P F x alpha beta w Fd g 0 (2 * A) (2 * A) (Rlt_le_incl _ _ hg0)
                  hg1 (Rle_refl 0) h2A h2A hrec mx0 ma mb mF mw ha01 hb0 hba ha hce (moment_runmax hv) (hF0 hF) eps N hT)
      as hbd.
    exact (jaakkola_bounded_uniform P F x alpha beta w Fd g A hg0 hg1 hA hrec mx0 ma mb mF mw ha01 hb0 hba ha hce hv
             hF hbd eps N hT).
  Qed.
End Unbounded.
