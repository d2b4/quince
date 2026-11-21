(** Dvoretzky's theorem with step sizes when the sums [Σ βₙ²] are
    bounded almost surely, or their tails from some [N] on are. In
    either case [Σ E βₙ²] converges and [MDP/DvoretzkyAlphaBeta]
    applies: with the clamp [b] of [βₙ] to [[0, 1]], equal to it almost
    surely, [Σ_{n<N} E βₙ² = E Σ_{n<N} bₙ²], at most the almost-sure
    bound; a tail bound [ε] from [N] on gives the bound [N + ε], as
    [βₙ² ≤ 1]. The two bounds are lemmas of their own, used again by
    [MDP/TsitsiklisTruncation]. Examples: none; no definitions.

    Re-proved from FormalML QLearn/Dvoretzky
    ([Dvoretzky_converge_W_alpha_beta_uniform],
    [Lim_seq_sum_nneg_bounded_ex_series],
    [Dvoretzky_converge_W_alpha_beta]; lines 3750-4167 read; Koundinya
    Vajjha, Avraham Shinnar, Barry Trager, Vasily Pestun, Nathan
    Fulton; IBM's FormalML project).
    Changes: the bounds on the partial sums of [Σ βₙ²] rather than on
    its limit, the uniform one on the tails from one [N]; the
    almost-sure bound derived from the uniform one rather than the
    converse; the unused hypotheses [Σ βₙ = ∞] and [Σ βₙ² < ∞] almost
    surely dropped; the convergence of [Σ E βₙ²] from bounded partial
    sums ([Probability/NullEvents]).

    Contents:
    1. The sums of the expectations
    2. Dvoretzky's theorem with bounded sums of squares

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Dvoretzky
    (`Dvoretzky_converge_W_alpha_beta_uniform`,
    `Lim_seq_sum_nneg_bounded_ex_series`, `Dvoretzky_converge_W_alpha_beta`,
    lines 3750-4167 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886;
    4167 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Colimits.Quotient
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum OrderedSquares
  Projective.
From Quince.Reals Require Import Axioms Derived Inequalities Abs MinMax Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra Borel ExtendedReal
  ExtendedSeries AlmostEverywhere Integrable IntegralScaling IntegralLinear
  IntegralAE IntegralAdditive AELimit LpIntegrable L2Hilbert CondExpL2
  CondExpPos.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration NullEvents
  NoiseMoment.
From Quince.MDP Require Import DvoretzkyL2 DvoretzkyAlphaBeta.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Bounds.
  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context (W w alpha beta : nat -> X -> R) (c : nonneg_real)
    (hrec : forall n x, W (S n) x = (1 - alpha n x) * W n x + w n x * beta n x).

  Local Notation clamp_ae h0 h1 := (clamp_ae P beta h0 h1).
  Local Notation measurable_clamp m := (measurable_clamp F beta m).

  (** * 1. The sums of the expectations *)

  Local Notation sq n x := (clamp 0 1 (beta n x) * clamp 0 1 (beta n x)).

  Local Instance integrable_clamp_square `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mb : IsAdapted F beta) (n : nat)
    : IsIntegrable (pmeasure P) (fun x => sq n x).
  Proof.
    pose proof (measurable_of_sub (F n) (filtration_sub n) _ (measurable_clamp mb n)).
    exact (integrable_square_bounded P _ (fun x => unit_clamp_abs _)).
  Qed.

  Lemma clamp_square_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mb : IsAdapted F beta)
      (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
      (hb1 : forall n, ae (pmeasure P) (fun x => beta n x ≤ 1)) (N : nat)
    : {i : IsIntegrable (pmeasure P) (fun x => sum_range (fun n => sq n x) N)
       & expectation P (fun x => sum_range (fun n => sq n x) N)
         = sum_range (fun n => expectation P (fun x => beta n x * beta n x)) N}.
  Proof.
    pose proof (integrable_clamp_square mb).
    induction N as [| N [i e]].
    - exists (integrable_zero (pmeasure P)). exact (expectation_const P 0).
    - exists (integrable_plus (pmeasure P) _ _).
      change (integral (pmeasure P) (fun x => sum_range (fun n => sq n x) N + sq N x)
              = sum_range (fun n => expectation P (fun x => beta n x * beta n x)) N
                + expectation P (fun x => beta N x * beta N x)).
      rewrite (integral_plus (pmeasure P) _ _). unfold expectation in e. rewrite e. apply ap.
      exact (integral_ae_eq (pmeasure P) _ _
               (ae_mono (pmeasure P) _ _ (fun x e => ap (fun t => t * t) e) (clamp_ae hb0 hb1 N))).
  Qed.

  Lemma expectation_square_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (n : nat)
    : 0 ≤ expectation P (fun x => beta n x * beta n x).
  Proof. exact (integral_nonneg (pmeasure P) _ (fun x => Rle_0_sqr _)). Qed.

  (** [Σ E βₙ²] converges when [Σ βₙ²] is bounded almost surely. *)
  Lemma square_sum_of_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (mb : IsAdapted F beta)
      (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
      (hb1 : forall n, ae (pmeasure P) (fun x => beta n x ≤ 1)) (A : R)
    (hA : ae (pmeasure P) (fun x => forall N, sum_range (fun n => beta n x * beta n x) N ≤ A))
    : {lb : R & infinite_sum (fun n => expectation P (fun x => beta n x * beta n x)) lb}.
  Proof.
    set (A' := Rmax A 0). pose proof (Rmax_r A 0 : 0 ≤ A') as hA'.
    assert (hb : forall N, sum_range (fun n => expectation P (fun x => beta n x * beta n x)) N ≤ A').
    { intros N. destruct (clamp_square_sum mb hb0 hb1 N) as [i e]. rewrite <- e.
      assert (h0 : forall x, 0 ≤ sum_range (fun n => sq n x) N)
        by exact (fun x => sum_range_nonneg _ N (fun n _ => Rle_0_sqr _)).
      unfold expectation. rewrite (integral_nonneg_eq _ _ h0).
      pose proof (@integrable_finite X _ (pmeasure P) _ _ _ (integrable_const P A')) as fin.
      rewrite (lintegral_ext _ _ (fun _ => of_real A') (fun x => ap of_real (Rabs_pos_eq _ hA'))) in fin.
      refine (Rle_trans _ _ _ (to_real_mono _ _ (lintegral_ae_le (pmeasure P) _ _ _) fin) _).
      - refine (ae_mono (pmeasure P) _ _ (fun x v => of_real_le _ _ _)
                  (ae_and (pmeasure P) _ _ hA (ae_countable (pmeasure P) _ (clamp_ae hb0 hb1)))).
        cbn in v. destruct v as [w1 w2].
        rewrite (path_forall _ _ (fun n => ap (fun t => t * t) (w2 n))).
        exact (Rle_trans _ _ _ (w1 N) (Rmax_l A 0)).
      - rewrite <- (integral_nonneg_eq (pmeasure P) (fun _ => A') (fun _ => hA')).
        exact (Rle_rewrite_l (expectation_const P A')^ (Rle_refl _)). }
    exact (summable_bounded _ expectation_square_nonneg A' hb).
  Qed.

  (** Tails of [Σ βₙ²] from [N] on below [ε] bound the whole sum by [N + ε]. *)
  Lemma square_bound_of_tail `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
      (hb1 : forall n, ae (pmeasure P) (fun x => beta n x ≤ 1)) (eps : R) (N : nat)
    (hT : ae (pmeasure P) (fun x => forall M, sum_range (fun k => beta (N + k)%nat x * beta (N + k)%nat x) M
                                              ≤ eps))
    : ae (pmeasure P) (fun x => forall K, sum_range (fun n => beta n x * beta n x) K
                                          ≤ sum_range (fun _ => 1) N + eps).
  Proof.
    refine (ae_mono (pmeasure P) _ _ (fun x v => _)
              (ae_and (pmeasure P) _ _ hT (ae_and (pmeasure P) _ _ (ae_countable (pmeasure P) _ hb0)
                                              (ae_countable (pmeasure P) _ hb1)))).
    cbn in v. destruct v as [t [b0 b1]]. intros K.
    set (g := fun n => beta n x * beta n x).
    assert (g0 : forall n, 0 ≤ g n) by exact (fun n => Rle_0_sqr _).
    assert (g1 : forall n, g n ≤ 1).
    { intros n. unfold g. pose proof (b0 n). pose proof (b1 n).
      refine (Rle_trans _ _ _ (mult_le_both _ _ _ _ (b0 n) (b0 n) (b1 n) (b1 n)) _).
      rewrite Rmult_1_l. exact (Rle_refl _). }
    pose proof (sum_range_add g K N) as e1. pose proof (sum_range_add g N K) as e2.
    rewrite (nat_add_comm K N) in e1.
    pose proof (sum_range_nonneg (fun i => g (K + i)%nat) N (fun i _ => g0 _)).
    pose proof (sum_range_le g (fun _ => 1) N (fun i _ => g1 i)).
    assert (tK : sum_range (fun i => g (N + i)%nat) K ≤ eps) by exact (t K).
    change (sum_range g K ≤ sum_range (fun _ => 1) N + eps).
    refine (Rle_trans _ (sum_range g N + sum_range (fun i => g (N + i)%nat) K) _ _ _).
    - rewrite <- e2, e1. linarith.
    - linarith.
  Qed.

  (** * 2. Dvoretzky's theorem with bounded sums of squares *)

  (** With [Σ βₙ²] bounded almost surely. *)
  Theorem dvoretzky_alpha_beta `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{hw : forall n, IsLp (pmeasure P) 2 (w n)}
      (mW : IsAdapted F W)
      (ma : IsAdapted F alpha)
      (mb : IsAdapted F beta)
      (ha0 : forall n, ae (pmeasure P) (fun x => 0 ≤ alpha n x))
      (ha1 : forall n, ae (pmeasure P) (fun x => alpha n x ≤ 1))
      (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
      (hb1 : forall n, ae (pmeasure P) (fun x => beta n x ≤ 1))
      (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                         (l2_class (pmeasure P) (w n)) = zero_l2 (pmeasure P))
      (hv : forall n, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F n) (fun x => of_real (w n x * w n x)) g)
                           (ae (pmeasure P) (fun x => g x ≤ inl c))})
      (ha : ae (pmeasure P) (fun x => cv_infty (sum_range (fun n => alpha n x))))
      (A : R)
    (hA : ae (pmeasure P) (fun x => forall N, sum_range (fun n => beta n x * beta n x) N ≤ A))
    : ae (pmeasure P) (fun x => Un_cv (fun n => W n x) 0).
  Proof.
    destruct (square_sum_of_bound mb hb0 hb1 A hA) as [lb hsb].
    exact (dvoretzky_alpha_beta_sum P F W w alpha beta c hrec mW ma mb ha0 ha1 hb0 hb1 hce hv ha lb hsb).
  Qed.

  (** With the tails of [Σ βₙ²] from [N] on bounded almost surely. *)
  Theorem dvoretzky_alpha_beta_uniform `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{hw : forall n, IsLp (pmeasure P) 2 (w n)}
      (mW : IsAdapted F W)
      (ma : IsAdapted F alpha)
      (mb : IsAdapted F beta)
      (ha0 : forall n, ae (pmeasure P) (fun x => 0 ≤ alpha n x))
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
    exact (dvoretzky_alpha_beta mW ma mb ha0 ha1 hb0 hb1 hce hv ha _
             (square_bound_of_tail hb0 hb1 eps N hT)).
  Qed.
End Bounds.
