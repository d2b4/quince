(** The extended, θ-centred and scaled forms of Dvoretzky's theorem in
    the almost-sure form of Derman and Sacks. The bounds [alphaₙ],
    [betaₙ] and [gammaₙ] may be random, with every hypothesis on them
    holding almost surely: off one null set the noise is eventually
    below the thresholds and the signed noise is summable
    ([MDP/DvoretzkyAS]), countably many hypotheses hold, and the
    recursion along the path ([Analysis/SignClamp]) gives [Xₙ → 0]. The
    θ-centred form applies this to [Xₙ - θ] and [Tₙ - θ]. The scaled
    form, with [|Tₙ| ≤ max (alphaₙ, (1 + betaₙ - gammaₙ) |Xₙ|)], rewrites
    the bound along each path by [Analysis/DivergentScale]. No
    measurability is asked of [alpha], [beta] and [gamma]. Examples:
    none; no definitions.

    Re-proved from FormalML QLearn/Dvoretzky
    ([Dvoretzky_DS_extended_almost], [Dvoretzky_DS_extended],
    [Dvoretzky_DS_theta], [Dvoretzky_DS_extended_theta_almost],
    [Dvoretzky_DS_extended_theta], [no_best_diverge_fun],
    [no_best_diverge_stochastic], [Dvoretzky_DS_scale_prop_stochastic];
    lines 1905-2295 and 2362-2533 read; Koundinya Vajjha, Avraham
    Shinnar, Barry Trager, Vasily Pestun, Nathan Fulton; IBM's FormalML
    project).
    Changes: one null set from [noise_pathwise] serves every form; the
    hypotheses on the random bounds as one almost-sure statement for
    each [n], intersected by [ae_countable]; the scaled form proved
    directly, its factor explicit along each path in place of a choice
    over the sample space; the θ-centred forms for [Xₙ - θ] through the
    extended form; the everywhere forms as corollaries.
    Against the sources: Theorem 5 of Vajjha, Trager, Shinnar and
    Pestun, arXiv:2202.05959v2, states the extended form with nonnegative
    bounds everywhere, weakened here to almost everywhere; Dvoretzky's
    Extension (1956, pp. 40-41) instead has bounds measurable in the
    history, some uniformly so. The scaled form's bound is his (5.1)
    (p. 46). The paper of Derman and Sacks (1959), whose proof upstream
    follows, was not read for this citation.

    Contents:
    1. Limits shifted by a constant
    2. Random bounds
    3. The scaled forms
    4. Centred at [θ]

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Dvoretzky
    (`Dvoretzky_DS_extended_almost` to `Dvoretzky_DS_extended_theta`,
    `no_best_diverge_fun`, `no_best_diverge_stochastic`,
    `Dvoretzky_DS_scale_prop_stochastic`, lines 1905-2295 and 2362-2533 read);
    commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 4167 upstream lines;
    reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Colimits.Quotient
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Abs Dist MinMax.
From Quince.Analysis Require Import Sequences Series ProductDivergent SeriesThresholds SignClamp
  DivergentScale.
From Quince.Measure Require Import SigmaAlgebra Borel MeasurableReal
  AlmostEverywhere AELimit LpIntegrable L2Inner L2Hilbert CondExpL2.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 DvoretzkyAS.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Limits shifted by a constant *)

Lemma Un_cv_minus_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (u : nat -> R) (theta : R) (h : Un_cv (fun n => u n - theta) 0)
  : Un_cv u theta.
Proof.
  intros eps he. pose proof (h eps he) as w. strip_truncations. destruct w as [N hN].
  apply tr. exists N. intros n hn. specialize (hN n hn). unfold Rdist in *.
  assert (e : u n - theta - 0 = u n - theta) by cring_paths. rewrite e in hN. exact hN.
Qed.

(** * 2. Random bounds *)

Section Extended.
  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context (Xs T Ys : nat -> X -> R) (hrec : forall n x, Xs (S n) x = T n x + Ys n x) (l : R).

  Local Notation thr := (threshold (fun n => l2_inner (pmeasure P) (Ys n) (Ys n)) l).

  Lemma thr_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hs : infinite_sum (fun n => l2_inner (pmeasure P) (Ys n) (Ys n)) l) : Un_cv thr 0.
  Proof.
    pose proof (fun n => l2_inner_self_nonneg (pmeasure P) (Ys n)) as q0.
    set (q := fun n => l2_inner (pmeasure P) (Ys n) (Ys n)) in *. exact (threshold_lim q q0 l hs).
  Qed.

  Theorem dvoretzky_extended_ae `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hY : forall n, IsLp (pmeasure P) 2 (Ys n)} (mX : IsAdapted F Xs) (mT : IsAdapted F T)
      (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                       (l2_class (pmeasure P) (Ys n)) = zero_l2 (pmeasure P))
      (hs : infinite_sum (fun n => l2_inner (pmeasure P) (Ys n) (Ys n)) l)
      (alpha beta gamma : nat -> X -> R)
    (ha0 : forall n, ae (pmeasure P) (fun x => 0 ≤ alpha n x))
    (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
    (hc0 : forall n, ae (pmeasure P) (fun x => 0 ≤ gamma n x))
    (hT : forall n, ae (pmeasure P)
            (fun x => Rabs (T n x) ≤ Rmax (alpha n x) ((1 + beta n x) * Rabs (Xs n x) - gamma n x)))
    (ha : ae (pmeasure P) (fun x => Un_cv (fun n => alpha n x) 0))
    (hb : ae (pmeasure P) (fun x => {lb : R & infinite_sum (fun n => beta n x) lb}))
    (hc : ae (pmeasure P) (fun x => cv_infty (sum_range (fun n => gamma n x))))
    : ae (pmeasure P) (fun x => Un_cv (fun n => Xs n x) 0).
  Proof.
    pose proof (noise_pathwise P F Xs T Ys mX mT hrec hce l hs) as np.
    pose proof (ae_and (pmeasure P) _ _
                  (ae_and (pmeasure P) _ _ (ae_countable (pmeasure P) _ ha0) (ae_countable (pmeasure P) _ hb0))
                  (ae_and (pmeasure P) _ _ (ae_countable (pmeasure P) _ hc0) (ae_countable (pmeasure P) _ hT)))
      as w1.
    pose proof (ae_and (pmeasure P) _ _ (ae_and (pmeasure P) _ _ ha hb) (ae_and (pmeasure P) _ _ hc np)) as w2.
    refine (ae_mono (pmeasure P) _ _ (fun x w => _) (ae_and (pmeasure P) _ _ w1 w2)).
    destruct w as [[[a0 b0] [c0 t0]] [[a1 [lb b1]] [c1 [hN [S hS]]]]].
    strip_truncations. destruct hN as [N hN].
    exact (dvoretzky_path (fun n => Xs n x) (fun n => T n x) (fun n => Ys n x) thr (fun n => alpha n x)
             (fun n => beta n x) (fun n => gamma n x) (threshold_pos _ l) a0 b0 c0 (fun n => hrec n x) N
             (fun n _ => t0 n) hN (thr_lim hs) a1 lb b1 c1 S hS).
  Qed.

  Corollary dvoretzky_extended `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hY : forall n, IsLp (pmeasure P) 2 (Ys n)} (mX : IsAdapted F Xs) (mT : IsAdapted F T)
      (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                       (l2_class (pmeasure P) (Ys n)) = zero_l2 (pmeasure P))
      (hs : infinite_sum (fun n => l2_inner (pmeasure P) (Ys n) (Ys n)) l)
      (alpha beta gamma : nat -> X -> R)
    (ha0 : forall n x, 0 ≤ alpha n x) (hb0 : forall n x, 0 ≤ beta n x)
    (hc0 : forall n x, 0 ≤ gamma n x)
    (hT : forall n x, Rabs (T n x) ≤ Rmax (alpha n x) ((1 + beta n x) * Rabs (Xs n x) - gamma n x))
    (ha : ae (pmeasure P) (fun x => Un_cv (fun n => alpha n x) 0))
    (hb : ae (pmeasure P) (fun x => {lb : R & infinite_sum (fun n => beta n x) lb}))
    (hc : ae (pmeasure P) (fun x => cv_infty (sum_range (fun n => gamma n x))))
    : ae (pmeasure P) (fun x => Un_cv (fun n => Xs n x) 0).
  Proof.
    exact (dvoretzky_extended_ae mX mT hce hs alpha beta gamma (fun n => ae_of_all _ _ (ha0 n))
             (fun n => ae_of_all _ _ (hb0 n)) (fun n => ae_of_all _ _ (hc0 n))
             (fun n => ae_of_all _ _ (hT n)) ha hb hc).
  Qed.

  (** * 3. The scaled forms *)

  (** With [|Tₙ| ≤ max (alphaₙ, (1 + betaₙ - gammaₙ) |Xₙ|)], scaled by [Analysis/DivergentScale]
      along each path. *)
  Theorem dvoretzky_scaled_ae `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hY : forall n, IsLp (pmeasure P) 2 (Ys n)} (mX : IsAdapted F Xs) (mT : IsAdapted F T)
      (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                       (l2_class (pmeasure P) (Ys n)) = zero_l2 (pmeasure P))
      (hs : infinite_sum (fun n => l2_inner (pmeasure P) (Ys n) (Ys n)) l)
      (alpha beta gamma : nat -> X -> R)
    (ha0 : forall n, ae (pmeasure P) (fun x => 0 ≤ alpha n x))
    (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
    (hc0 : forall n, ae (pmeasure P) (fun x => 0 ≤ gamma n x))
    (hT : forall n, ae (pmeasure P)
            (fun x => Rabs (T n x) ≤ Rmax (alpha n x) ((1 + beta n x - gamma n x) * Rabs (Xs n x))))
    (ha : ae (pmeasure P) (fun x => Un_cv (fun n => alpha n x) 0))
    (hb : ae (pmeasure P) (fun x => {lb : R & infinite_sum (fun n => beta n x) lb}))
    (hc : ae (pmeasure P) (fun x => cv_infty (sum_range (fun n => gamma n x))))
    : ae (pmeasure P) (fun x => Un_cv (fun n => Xs n x) 0).
  Proof.
    pose proof (ae_countable (pmeasure P) _ ha0) as a0. pose proof (ae_countable (pmeasure P) _ hb0) as b0.
    pose proof (ae_countable (pmeasure P) _ hc0) as c0.
    refine (dvoretzky_extended_ae mX mT hce hs
              (fun n x => scaled_alpha (fun k => alpha k x) (fun k => beta k x) (fun k => gamma k x) n)
              beta (fun n x => scaled_gamma (fun k => gamma k x) n) (fun n => _) hb0 (fun n => _) (fun n => _)
              _ hb _).
    - exact (ae_mono (pmeasure P) _ _ (fun x h => Rle_trans _ _ _ h (Rmax_l _ _)) (ha0 n)).
    - exact (ae_mono (pmeasure P) _ _ (fun x h => scaled_gamma_nonneg _ h n) c0).
    - refine (ae_mono (pmeasure P) _ _ (fun x w => _) (ae_and (pmeasure P) _ _ (ae_and (pmeasure P) _ _ b0 c0) (hT n))).
      destruct w as [[b1 c1] t1].
      exact (scaled_step _ _ _ b1 c1 n _ _ (Rabs_pos _) t1).
    - refine (ae_mono (pmeasure P) _ _ (fun x w => _)
                (ae_and (pmeasure P) _ _ (ae_and (pmeasure P) _ _ a0 (ae_and (pmeasure P) _ _ b0 c0))
                   (ae_and (pmeasure P) _ _ ha (ae_and (pmeasure P) _ _ hb hc)))).
      destruct w as [[a1 [b1 c1]] [a2 [[lb b2] c2]]].
      exact (scaled_alpha_lim _ _ _ a1 b1 c1 a2 lb b2 c2).
    - exact (ae_mono (pmeasure P) _ _ (fun x w => scaled_gamma_diverge _ (fst w) (snd w))
               (ae_and (pmeasure P) _ _ c0 hc)).
  Qed.
End Extended.

(** * 4. Centred at [θ] *)

Section Theta.
  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context (theta : R) (Xs T Ys : nat -> X -> R) (hrec : forall n x, Xs (S n) x = T n x + Ys n x) (l : R).

  Lemma adapted_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      (Z : nat -> X -> R) (mZ : IsAdapted F Z) : IsAdapted F (fun n x => Z n x - theta).
  Proof.
    intros n. exact (measurable_real_plus (H := F n) _ _ (IsMeasurableMap0 := mZ n)
                       (IsMeasurableMap1 := measurable_real_const (H := F n) (- theta))).
  Qed.

  Theorem dvoretzky_theta_ae `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hY : forall n, IsLp (pmeasure P) 2 (Ys n)} (mX : IsAdapted F Xs) (mT : IsAdapted F T)
      (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                       (l2_class (pmeasure P) (Ys n)) = zero_l2 (pmeasure P))
      (hs : infinite_sum (fun n => l2_inner (pmeasure P) (Ys n) (Ys n)) l)
      (alpha beta gamma : nat -> X -> R)
    (ha0 : forall n, ae (pmeasure P) (fun x => 0 ≤ alpha n x))
    (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
    (hc0 : forall n, ae (pmeasure P) (fun x => 0 ≤ gamma n x))
    (hT : forall n, ae (pmeasure P) (fun x => Rabs (T n x - theta)
            ≤ Rmax (alpha n x) ((1 + beta n x) * Rabs (Xs n x - theta) - gamma n x)))
    (ha : ae (pmeasure P) (fun x => Un_cv (fun n => alpha n x) 0))
    (hb : ae (pmeasure P) (fun x => {lb : R & infinite_sum (fun n => beta n x) lb}))
    (hc : ae (pmeasure P) (fun x => cv_infty (sum_range (fun n => gamma n x))))
    : ae (pmeasure P) (fun x => Un_cv (fun n => Xs n x) theta).
  Proof.
    refine (ae_mono (pmeasure P) _ _ (fun x h => Un_cv_minus_const _ theta h)
              (dvoretzky_extended_ae P F (fun n x => Xs n x - theta) (fun n x => T n x - theta) Ys
                 (fun n x => _) l (adapted_minus Xs mX) (adapted_minus T mT) hce hs alpha beta gamma
                 ha0 hb0 hc0 hT ha hb hc)).
    rewrite hrec. cring_paths.
  Qed.

  Corollary dvoretzky_theta `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hY : forall n, IsLp (pmeasure P) 2 (Ys n)} (mX : IsAdapted F Xs) (mT : IsAdapted F T)
      (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                       (l2_class (pmeasure P) (Ys n)) = zero_l2 (pmeasure P))
      (hs : infinite_sum (fun n => l2_inner (pmeasure P) (Ys n) (Ys n)) l)
      (alpha beta gamma : nat -> R)
    (ha0 : forall n, 0 ≤ alpha n) (hb0 : forall n, 0 ≤ beta n) (hc0 : forall n, 0 ≤ gamma n)
    (hT : forall n x, Rabs (T n x - theta)
            ≤ Rmax (alpha n) ((1 + beta n) * Rabs (Xs n x - theta) - gamma n))
    (ha : Un_cv alpha 0) (lb : R) (hb : infinite_sum beta lb) (hc : cv_infty (sum_range gamma))
    : ae (pmeasure P) (fun x => Un_cv (fun n => Xs n x) theta).
  Proof.
    exact (dvoretzky_theta_ae mX mT hce hs (fun n _ => alpha n) (fun n _ => beta n) (fun n _ => gamma n)
             (fun n => ae_of_all _ _ (fun _ => ha0 n)) (fun n => ae_of_all _ _ (fun _ => hb0 n))
             (fun n => ae_of_all _ _ (fun _ => hc0 n)) (fun n => ae_of_all _ _ (hT n))
             (ae_of_all _ _ (fun _ => ha)) (ae_of_all _ _ (fun _ => (lb; hb)))
             (ae_of_all _ _ (fun _ => hc))).
  Qed.
End Theta.
