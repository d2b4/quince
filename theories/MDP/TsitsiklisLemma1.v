(** The case of Tsitsiklis's lemma 1 (J. N. Tsitsiklis, "Asynchronous
    stochastic approximation and Q-learning", Machine Learning 16, 1994,
    p. 190) with the conditional second moments below one deterministic
    constant [c], the case its proof takes as well known; the lemma's
    adapted bound [B(t)], bounded almost surely, is
    [MDP/TsitsiklisTruncation]. The
    process [Wₙ₊₁ = (1 - αₙ) Wₙ + wₙ βₙ] is built from [W₀] measurable
    over [F₀], with [αₙ], [βₙ] adapted and [wₙ] measurable over [Fₙ₊₁];
    its adaptedness follows by induction, and Dvoretzky's theorem with
    step sizes ([MDP/DvoretzkyAlphaBeta], [DvoretzkyAlphaBetaBounds])
    gives [Wₙ → 0] almost surely when [Σ βₙ²] is bounded almost surely,
    or its tails from some [N] on are. With [βₙ = αₙ] the noise enters
    as [αₙ wₙ], the averaging recursion. Examples: none; no definitions.

    Re-proved from FormalML QLearn/Tsitsiklis
    ([lemma1_bounded_alpha_beta], [lemma1_bounded_alpha_beta_uniform];
    lines 1-161 read; the module names no author; IBM's FormalML
    project).
    Changes: the noise [wₙ βₙ] rather than [βₙ wₙ], as in
    [MDP/DvoretzkyAlphaBeta]; [wₙ] square integrable as a hypothesis;
    the bound on its conditional second moment as a conditional
    expectation of [wₙ²] below [c]; the unused hypothesis [Σ βₙ = ∞]
    dropped; the bounds on [Σ βₙ²] on its partial sums; the averaging
    form [βₙ = αₙ] added here for the bounded case, upstream only for
    random bounds ([lemma1_alpha_alpha]).
    Against the lemma, which has one step size [α(t)] and [Σ α(t)² ≤ C]:
    a separate step [βₙ] on the noise, [βₙ = αₙ] being its recursion,
    with [Σ βₙ²] bounded almost surely.

    Contents:
    1. Adaptedness of the recursion
    2. Tsitsiklis's lemma 1 with bounded conditional second moments

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Tsitsiklis
    (`lemma1_bounded_alpha_beta`, `lemma1_bounded_alpha_beta_uniform`, lines
    1-161 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 11973
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Colimits.Quotient
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum Projective.
From Quince.Reals Require Import Axioms.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries MeasurableReal AlmostEverywhere LpIntegrable
  L2Hilbert CondExpL2 CondExpPos.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 DvoretzkyAlphaBetaBounds.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Adaptedness of the recursion *)

Section Adapted.
  Context {X : Type} `{IsSigmaAlgebra X}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.

  (** [Vₙ₊₁ = (1 - aₙ) Vₙ + uₙ bₙ] is adapted when [V₀] is measurable over [F₀], [aₙ] and [bₙ]
      over [Fₙ], and [uₙ] over [Fₙ₊₁]. *)
  Lemma recursion_adapted `{lem : ExcludedMiddle} `{ua : Univalence}
      (V a b u : nat -> X -> R) (m0 : @IsMeasurableMap X R (F 0%nat) _ (V 0%nat))
    (ma : IsAdapted F a) (mb : IsAdapted F b) (mu : forall n, @IsMeasurableMap X R (F (S n)) _ (u n))
    (hrec : forall n x, V (S n) x = (1 - a n x) * V n x + u n x * b n x)
    : IsAdapted F V.
  Proof.
    intros n. induction n as [| n IH]; [exact m0 |].
    refine (transport (@IsMeasurableMap X R (F (S n)) _) (path_forall _ _ (fun x => (hrec n x)^)) _).
    pose proof (measurable_filtration_le F n (S n) (leq_succ_r (leq_refl n)) _ IH).
    pose proof (measurable_filtration_le F n (S n) (leq_succ_r (leq_refl n)) _ (ma n)).
    pose proof (measurable_filtration_le F n (S n) (leq_succ_r (leq_refl n)) _ (mb n)).
    pose proof (mu n).
    exact (measurable_real_plus (H := F (S n)) _ _
             (IsMeasurableMap0 := measurable_real_mult (H := F (S n)) _ _
                (IsMeasurableMap0 := measurable_real_plus (H := F (S n)) _ _
                   (IsMeasurableMap0 := measurable_real_const (H := F (S n)) 1)
                   (IsMeasurableMap1 := measurable_real_opp (H := F (S n)) _)))
             (IsMeasurableMap1 := measurable_real_mult (H := F (S n)) _ _)).
  Qed.
End Adapted.

(** * 2. Tsitsiklis's lemma 1 with bounded conditional second moments *)

Section Lemma1.
  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context (W w alpha beta : nat -> X -> R) (c : nonneg_real)
    (hrec : forall n x, W (S n) x = (1 - alpha n x) * W n x + w n x * beta n x).

  Local Notation mW m0 mw ma mb := (recursion_adapted F W alpha beta w m0 ma mb mw hrec).

  (** With [Σ βₙ²] bounded almost surely. *)
  Theorem tsitsiklis_lemma1 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{hw : forall n, IsLp (pmeasure P) 2 (w n)}
      (m0 : @IsMeasurableMap X R (F 0%nat) _ (W 0%nat))
      (mw : forall n, @IsMeasurableMap X R (F (S n)) _ (w n)) (ma : IsAdapted F alpha)
      (mb : IsAdapted F beta) (ha0 : forall n, ae (pmeasure P) (fun x => 0 ≤ alpha n x))
      (ha1 : forall n, ae (pmeasure P) (fun x => alpha n x ≤ 1))
      (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
      (hb1 : forall n, ae (pmeasure P) (fun x => beta n x ≤ 1))
      (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                       (l2_class (pmeasure P) (w n)) = zero_l2 (pmeasure P))
      (hv : forall n, {g : X -> ennreal
                     & prod (is_cond_exp_pos (pmeasure P) (F n) (fun x => of_real (w n x * w n x)) g)
                         (ae (pmeasure P) (fun x => g x ≤ inl c))})
      (ha : ae (pmeasure P) (fun x => cv_infty (sum_range (fun n => alpha n x)))) (A : R)
    (hA : ae (pmeasure P) (fun x => forall N, sum_range (fun n => beta n x * beta n x) N ≤ A))
    : ae (pmeasure P) (fun x => Un_cv (fun n => W n x) 0).
  Proof. exact (dvoretzky_alpha_beta P F W w alpha beta c hrec (mW m0 mw ma mb) ma mb ha0 ha1 hb0 hb1 hce hv ha A hA). Qed.

  (** With the tails of [Σ βₙ²] from [N] on bounded almost surely. *)
  Theorem tsitsiklis_lemma1_uniform `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{hw : forall n, IsLp (pmeasure P) 2 (w n)}
      (m0 : @IsMeasurableMap X R (F 0%nat) _ (W 0%nat))
      (mw : forall n, @IsMeasurableMap X R (F (S n)) _ (w n)) (ma : IsAdapted F alpha)
      (mb : IsAdapted F beta) (ha0 : forall n, ae (pmeasure P) (fun x => 0 ≤ alpha n x))
      (ha1 : forall n, ae (pmeasure P) (fun x => alpha n x ≤ 1))
      (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
      (hb1 : forall n, ae (pmeasure P) (fun x => beta n x ≤ 1))
      (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                       (l2_class (pmeasure P) (w n)) = zero_l2 (pmeasure P))
      (hv : forall n, {g : X -> ennreal
                     & prod (is_cond_exp_pos (pmeasure P) (F n) (fun x => of_real (w n x * w n x)) g)
                         (ae (pmeasure P) (fun x => g x ≤ inl c))})
      (ha : ae (pmeasure P) (fun x => cv_infty (sum_range (fun n => alpha n x))))
      (eps : R) (N : nat)
    (hT : ae (pmeasure P) (fun x => forall M, sum_range (fun k => beta (N + k)%nat x * beta (N + k)%nat x) M
                                              ≤ eps))
    : ae (pmeasure P) (fun x => Un_cv (fun n => W n x) 0).
  Proof.
    exact (dvoretzky_alpha_beta_uniform P F W w alpha beta c hrec (mW m0 mw ma mb) ma mb ha0 ha1 hb0 hb1 hce hv ha
             eps N hT).
  Qed.
End Lemma1.

(** The averaging recursion [Wₙ₊₁ = (1 - αₙ) Wₙ + wₙ αₙ]. *)
Theorem tsitsiklis_lemma1_averaging `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} {X : Type}
  `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
  (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}
  (W w alpha : nat -> X -> R) `{hw : forall n, IsLp (pmeasure P) 2 (w n)}
  (m0 : @IsMeasurableMap X R (F 0%nat) _ (W 0%nat)) (mw : forall n, @IsMeasurableMap X R (F (S n)) _ (w n))
  (ma : IsAdapted F alpha)
  (ha0 : forall n, ae (pmeasure P) (fun x => 0 ≤ alpha n x))
  (ha1 : forall n, ae (pmeasure P) (fun x => alpha n x ≤ 1))
  (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                     (l2_class (pmeasure P) (w n)) = zero_l2 (pmeasure P))
  (c : nonneg_real)
  (hv : forall n, {g : X -> ennreal
                   & prod (is_cond_exp_pos (pmeasure P) (F n) (fun x => of_real (w n x * w n x)) g)
                       (ae (pmeasure P) (fun x => g x ≤ inl c))})
  (ha : ae (pmeasure P) (fun x => cv_infty (sum_range (fun n => alpha n x))))
  (A : R) (hA : ae (pmeasure P) (fun x => forall N, sum_range (fun n => alpha n x * alpha n x) N ≤ A))
  (hrec : forall n x, W (S n) x = (1 - alpha n x) * W n x + w n x * alpha n x)
  : ae (pmeasure P) (fun x => Un_cv (fun n => W n x) 0).
Proof. exact (tsitsiklis_lemma1 P F W w alpha alpha c hrec m0 mw ma ma ha0 ha1 ha0 ha1 hce hv ha A hA). Qed.
