(** Tsitsiklis's theorems 1 and 3 with step sizes at most 1 only from
    some index [N] on, and with the conditional second moments of the
    noise at most [A + B ‖xₜ‖²], as the theorem of Jaakkola, Jordan and
    Singh uses them. The process started at [N], over the filtration
    shifted by [N] ([MDP/TsitsiklisShift]), satisfies the hypotheses of
    [MDP/TsitsiklisCombined]: its first iterate is measurable over
    [F N] since the iterates are adapted ([MDP/TsitsiklisBeta]), its sums
    of squares are tails of the original ones, and [‖xₜ‖] is at most the
    running maximum of the norms from [N]. Its convergence is that of
    the original process.

    Re-proved from FormalML QLearn/Tsitsiklis ([Tsitsiklis_1_3_eventually],
    [Tsitsiklis_1_3_Jaakkola_alpha_beta_eventually_almost]; lines
    8536-8764 and 8828-9149 read; the module names no author; IBM's
    FormalML project).
    Changes: the index [N] given rather than merely existing; [β ≤ 1]
    from [β ≤ α], not a separate hypothesis; [α ≤ 1] from [N] on almost
    surely in both forms; [0 ≤ A, B] in place of [0 < A, B]; coordinates
    [Fin n]; the drift any sequence measurable over the next step.

    Contents:
    1. The form with fixed point 0
    2. The form with a fixed point

    Layer: MDP.
    Dependencies: TsitsiklisCombined, TsitsiklisShift, TsitsiklisBeta,
    TsitsiklisScale, TsitsiklisNorm, DvoretzkyL2; Probability
    Filtration, LebesgueExpectation, ProbabilityMeasure; Measure LpSums,
    CondExpPos, CondExpL2, L2Hilbert, LpSpace, LpIntegrable,
    AlmostEverywhere, MeasurableReal, Measure, ExtendedSeries,
    ExtendedReal, Borel, MeasurableMap, SigmaAlgebra; Analysis
    Sequences, ProductDivergent, InfiniteProduct; Numbers Linarith;
    Reals Axioms, Ring, Order, Inequalities, Abs; Hierarchy Operations,
    Notations, Orders, OrderedRing, RangeSum, OrderedSquares; HoTT
    Basics, Types, Truncations, ExcludedMiddle, Projective, Quotient,
    Spaces.Nat, Spaces.Finite.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Projective Colimits.Quotient
  Spaces.Nat.Core Spaces.Finite.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing RangeSum OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences ProductDivergent InfiniteProduct.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries Measure
  MeasurableReal AlmostEverywhere LpIntegrable LpSpace L2Hilbert CondExpL2 CondExpPos LpSums.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 TsitsiklisNorm TsitsiklisScale TsitsiklisBeta TsitsiklisShift
  TsitsiklisCombined.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** [‖x_{t+N}‖²] is at most the square of the running maximum of the norms from [N]. *)
Lemma sq_le_runmax_sq {X : Type} (n N : nat) (x : nat -> Fin n -> X -> R) (A B : R)
  (hB : 0 ≤ B) (t : nat) (z : X)
  : A + B * (vmax_abs n (fun j => x (t + N)%nat j z) * vmax_abs n (fun j => x (t + N)%nat j z))
    ≤ A + B * (runmax (fun s => vmax_abs n (fun j => x (s + N)%nat j z)) t
               * runmax (fun s => vmax_abs n (fun j => x (s + N)%nat j z)) t).
Proof.
  pose proof (vmax_abs_nonneg n (fun j => x (t + N)%nat j z)) as h0.
  pose proof (runmax_ge (fun s => vmax_abs n (fun j => x (s + N)%nat j z)) t) as h1. cbn beta in h1.
  pose proof (Rmult_le_compat_l _ _ _ hB (mult_le_both _ _ _ _ h0 h0 h1 h1)). linarith.
Qed.

(** The moment bound [A + B ‖xₜ‖²] at [t + N] gives the bound of [MDP/TsitsiklisCombined] for the
    process started at [N]. *)
Section MomentShift.
  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (F : nat -> (X -> HProp) -> Type).
  Context {n : nat} (x w : nat -> Fin n -> X -> R) (A B : R) (N : nat) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real
                              (A + B * (vmax_abs n (fun j => x t j z) * vmax_abs n (fun j => x t j z)))))}).

  Lemma moment_bound_shift (t : nat) (i : Fin n)
    : {g : X -> ennreal
       & prod (is_cond_exp_pos (pmeasure P) (F (t + N)%nat)
                 (fun z => of_real (w (t + N)%nat i z * w (t + N)%nat i z)) g)
           (ae (pmeasure P) (fun z => g z ≤ of_real
              (A + B * (runmax (fun s => vmax_abs n (fun j => x (s + N)%nat j z)) t
                        * runmax (fun s => vmax_abs n (fun j => x (s + N)%nat j z)) t))))}.
  Proof.
    destruct (hv (t + N)%nat i) as [g [hg hle]]. exists g. refine (hg, _).
    refine (ae_mono _ _ _ _ hle). intros z h.
    pose proof (sq_le_runmax_sq n N x A B hB t z) as l.
    pose proof (vmax_abs_nonneg n (fun j => x (t + N)%nat j z)) as h0.
    pose proof (Rmult_le_pos B _ hB (Rmult_le_pos _ _ h0 h0)).
    assert (hy : 0 ≤ A + B * (runmax (fun s => vmax_abs n (fun j => x (s + N)%nat j z)) t
                              * runmax (fun s => vmax_abs n (fun j => x (s + N)%nat j z)) t))
      by linarith.
    exact (transitivity h (of_real_mono _ _ hy l)).
  Qed.
End MomentShift.

(** The sums of squares from [N] on are at most the bound on all of them. *)
Lemma sum_sq_shift {X : Type} (a : X -> nat -> R) (C : R) (N : nat) (z : X)
  (h : forall M, sum_range (fun t => a z t * a z t) M ≤ C) (M : nat)
  : sum_range (fun t => a z (t + N)%nat * a z (t + N)%nat) M ≤ C.
Proof.
  exact (Rle_trans _ _ _ (sum_range_tail_le (fun k => a z k * a z k) (fun k => Rle_0_sqr _) N M)
           (h (N + M)%nat)).
Qed.

(** * 1. The form with fixed point 0 *)

Section Eventually.
  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context {n : nat} (x alpha beta w Fd : nat -> Fin n -> X -> R) (rho A B C : R) (N : nat)
    (hr0 : 0 ≤ rho) (hr1 : rho < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
    (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
    (ma : forall i, IsAdapted F (fun t => alpha t i))
    (mb : forall i, IsAdapted F (fun t => beta t i))
    (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
    (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
    (ha0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ alpha t i z))
    (ha1 : ae (pmeasure P) (fun z => forall t i, (N <= t)%nat -> alpha t i z ≤ 1))
    (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
    (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
    (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
    (hC : forall i, ae (pmeasure P) (fun z => forall M, sum_range (fun t => beta t i z * beta t i z) M ≤ C))
    (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
    (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real
                              (A + B * (vmax_abs n (fun j => x t j z) * vmax_abs n (fun j => x t j z)))))})
    (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ rho * vmax_abs n (fun j => x t j z)))
    (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z)).

  (** The iterates tend to 0 almost surely. *)
  Theorem tsitsiklis_1_3_eventually : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof.
    pose proof (x_adapted_beta F x alpha beta w Fd mx0 ma mb mF mw hrec) as mx.
    assert (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha (t + N)%nat i z)
                                                        * (alpha (t + N)%nat i z ≤ 1))).
    { refine (ae_mono _ _ _ _ (ae_and _ _ _ ha0 ha1)). intros z [h0 h1] t i.
      exact (h0 (t + N)%nat i, h1 (t + N)%nat i (leq_add_l N t)). }
    pose proof (tsitsiklis_1_3 P (fun t => F (t + N)%nat) (fun t => x (t + N)%nat) (fun t => alpha (t + N)%nat)
                  (fun t => beta (t + N)%nat) (fun t => w (t + N)%nat) (fun t => Fd (t + N)%nat) rho A B C
                  hr0 hr1 hA hB (hw := fun t => hw (t + N)%nat) (fun i => mx i N) (fun i t => ma i (t + N)%nat)
                  (fun i t => mb i (t + N)%nat) (fun t => mF (t + N)%nat) (fun t => mw (t + N)%nat) ha01
                  (ae_mono _ _ _ (fun z h t i => h (t + N)%nat i) hb0)
                  (ae_mono _ _ _ (fun z h t i => h (t + N)%nat i) hba)
                  (ae_mono _ _ _ (fun z h i => cv_infty_shift_r _ N (h i)) ha)
                  (fun i => ae_mono _ _ _ (sum_sq_shift (fun z t => beta t i z) C N) (hC i))
                  (fun t => hce (t + N)%nat) (moment_bound_shift P F x w A B N hA hB hv)
                  (ae_mono _ _ _ (fun z h t i => h (t + N)%nat i) hF) (fun t => hrec (t + N)%nat)) as h.
    refine (ae_mono _ _ _ _ h). intros z hz i. exact (Un_cv_unshift (fun t => x t i z) 0 N (hz i)).
  Qed.
End Eventually.

(** * 2. The form with a fixed point *)

Section FixedEventually.
  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context {n : nat} (x alpha w Fd : nat -> Fin n -> X -> R) (xs : Fin n -> R) (rho A B C : R) (N : nat)
    (hr0 : 0 ≤ rho) (hr1 : rho < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
    (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
    (ma : forall i, IsAdapted F (fun t => alpha t i))
    (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
    (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
    (ha0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ alpha t i z))
    (ha1 : ae (pmeasure P) (fun z => forall t i, (N <= t)%nat -> alpha t i z ≤ 1))
    (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
    (hC : forall i, ae (pmeasure P) (fun z => forall M, sum_range (fun t => alpha t i z * alpha t i z) M ≤ C))
    (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
    (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real
                              (A + B * (vmax_abs n (fun j => x t j z) * vmax_abs n (fun j => x t j z)))))})
    (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z - xs i)
                                                ≤ rho * vmax_abs n (fun j => x t j z - xs j)))
    (hrec : forall t i z, x (S t) i z = x t i z + alpha t i z * (Fd t i z - x t i z + w t i z)).

  (** [x_{t+1} = xₜ + αₜ (Fₜ - xₜ + wₜ)] tends to [x*] almost surely. *)
  Theorem tsitsiklis_1_3_fixed_eventually
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) (xs i)).
  Proof.
    assert (hrec_ab : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + alpha t i z * (Fd t i z + w t i z)).
    { intros t i z. rewrite hrec. ring_paths. }
    pose proof (x_adapted_beta F x alpha alpha w Fd mx0 ma ma mF mw hrec_ab) as mx.
    assert (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha (t + N)%nat i z)
                                                        * (alpha (t + N)%nat i z ≤ 1))).
    { refine (ae_mono _ _ _ _ (ae_and _ _ _ ha0 ha1)). intros z [h0 h1] t i.
      exact (h0 (t + N)%nat i, h1 (t + N)%nat i (leq_add_l N t)). }
    pose proof (tsitsiklis_1_3_fixed P (fun t => F (t + N)%nat) (fun t => x (t + N)%nat)
                  (fun t => alpha (t + N)%nat) (fun t => w (t + N)%nat) (fun t => Fd (t + N)%nat) xs rho A B C
                  hr0 hr1 hA hB (hw := fun t => hw (t + N)%nat) (fun i => mx i N) (fun i t => ma i (t + N)%nat)
                  (fun t => mF (t + N)%nat) (fun t => mw (t + N)%nat) ha01
                  (ae_mono _ _ _ (fun z h i => cv_infty_shift_r _ N (h i)) ha)
                  (fun i => ae_mono _ _ _ (sum_sq_shift (fun z t => alpha t i z) C N) (hC i))
                  (fun t => hce (t + N)%nat) (moment_bound_shift P F x w A B N hA hB hv)
                  (ae_mono _ _ _ (fun z h t i => h (t + N)%nat i) hF) (fun t => hrec (t + N)%nat)) as h.
    refine (ae_mono _ _ _ _ h). intros z hz i. exact (Un_cv_unshift (fun t => x t i z) (xs i) N (hz i)).
  Qed.
End FixedEventually.
