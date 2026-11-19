(** Series of square-integrable martingale differences. Let [Zₙ] be
    square integrable and measurable over [Fₙ₊₁] for a filtration [F],
    and orthogonal to every square-integrable function measurable over
    [Fₙ] (its [L²] conditional expectation given [Fₙ] is zero). If the
    partial sums of [Σ E Zₙ²] are bounded, then [Σ Zₙ] converges almost
    surely. The partial sums [Sₙ] are a martingale, since indicators of
    sets of [Fₙ] are square integrable; they are orthogonal increments,
    so [E Sₙ² = Σ_{k<n} E Zₖ²]; [|s| ≤ 1 + s²] bounds them in [L¹]; and
    the martingale convergence theorem applies. Example: the first
    partial sum.

    Original, the statement after Ash, *Probability and Measure
    Theory*, Theorem 6.2.1, as stated in FormalML QLearn/slln
    ([Ash_6_2_1_filter]; statement only), whose proof, through
    Kolmogorov's maximal inequality, is not followed; for Dvoretzky's
    theorem in the almost-sure form.

    Contents:
    1. The partial sums, a martingale bounded in [L²]
    2. Convergence

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets
 RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Analysis Require Import Sequences Series.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries Measure MeasurableReal
  Integral Integrable IntegralLinear IndicatorReal AlmostEverywhere LpIntegrable L2Inner.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral LpRandom
  Filtration Martingale MartingaleConvergence.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The partial sums, a martingale bounded in [L²] *)

Section SquareMartingale.

  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) (F : nat -> (X -> HProp) -> Type)
    `{!IsFiltration F} (Z : nat -> X -> R).

  (** The partial sums [Sₙ = Σ_{k<n} Zₖ]. *)
  Definition psum (n : nat) (x : X) : R := sum_range (fun k => Z k x) n.

  Example psum_one (x : X) : psum 1 x = 0 + Z 0%nat x := idpath.

  Global Instance islp_psum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{hZ : forall n, IsLp (pmeasure P) 2 (Z n)}
      (n : nat) : IsLp (pmeasure P) 2 (psum n).
  Proof.
    induction n as [| n IH].
    - exact (islp_zero (pmeasure P) 2).
    - exact (islp_plus (pmeasure P) 2 ltac:(linarith) (psum n) (Z n)).
  Qed.

  Lemma measurable_psum `{lem : ExcludedMiddle} `{ua : Univalence}
      (mZ : forall n, @IsMeasurableMap X R (F (S n)) _ (Z n))
      (n : nat) : @IsMeasurableMap X R (F n) _ (psum n).
  Proof.
    induction n as [| n IH].
    - exact (measurable_real_const (H := F 0%nat) 0).
    - exact (measurable_real_plus (H := F (S n)) (psum n) (Z n)
               (IsMeasurableMap0 := measurable_filtration_le F n (S n) (leq_succ_r (leq_refl n)) _ IH)
               (IsMeasurableMap1 := mZ n)).
  Qed.

  Lemma psum_inner_step `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{hZ : forall n, IsLp (pmeasure P) 2 (Z n)}
      (mZ : forall n, @IsMeasurableMap X R (F (S n)) _ (Z n))
      (horth : forall n (g : X -> R), IsLp (pmeasure P) 2 g -> @IsMeasurableMap X R (F n) _ g
             -> l2_inner (pmeasure P) (Z n) g = 0)
      (n : nat)
    : l2_inner (pmeasure P) (psum (S n)) (psum (S n))
      = l2_inner (pmeasure P) (psum n) (psum n) + l2_inner (pmeasure P) (Z n) (Z n).
  Proof.
    pose proof (horth n (psum n) _ (measurable_psum mZ n)) as e0. clear horth mZ.
    assert (e : l2_inner (pmeasure P) (psum (S n)) (psum (S n))
                = l2_inner (pmeasure P) (psum n) (psum n)
                  + 2 * l2_inner (pmeasure P) (Z n) (psum n) + l2_inner (pmeasure P) (Z n) (Z n)).
    { unfold l2_inner.
      rewrite <- (integral_scal (pmeasure P) 2 (fun w => Z n w * psum n w)).
      rewrite <- (integral_plus (pmeasure P) (fun w => psum n w * psum n w)
                    (fun w => 2 * (Z n w * psum n w))).
      rewrite <- (integral_plus (pmeasure P) (fun w => psum n w * psum n w + 2 * (Z n w * psum n w))
                    (fun w => Z n w * Z n w)).
      apply ap, path_forall. intros w. change (psum (S n) w) with (psum n w + Z n w). cring_paths. }
    refine (e @ _). rewrite e0. cring_paths.
  Qed.

  Theorem psum_inner `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{hZ : forall n, IsLp (pmeasure P) 2 (Z n)}
      (mZ : forall n, @IsMeasurableMap X R (F (S n)) _ (Z n))
      (horth : forall n (g : X -> R), IsLp (pmeasure P) 2 g -> @IsMeasurableMap X R (F n) _ g
             -> l2_inner (pmeasure P) (Z n) g = 0)
      (n : nat)
    : l2_inner (pmeasure P) (psum n) (psum n) = sum_range (fun k => l2_inner (pmeasure P) (Z k) (Z k)) n.
  Proof.
    induction n as [| n IH].
    - unfold l2_inner. refine (_ @ integral_zero (pmeasure P)). apply ap, path_forall. intros x.
      change ((0 : R) * 0 = 0). cring_paths.
    - refine (psum_inner_step mZ horth n @ _). rewrite IH. reflexivity.
  Qed.

  Global Instance ismartingale_psum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{hZ : forall n, IsLp (pmeasure P) 2 (Z n)}
      (mZ : forall n, @IsMeasurableMap X R (F (S n)) _ (Z n))
      (horth : forall n (g : X -> R), IsLp (pmeasure P) 2 g -> @IsMeasurableMap X R (F n) _ g
             -> l2_inner (pmeasure P) (Z n) g = 0)
      : IsMartingale (pmeasure P) F psum.
  Proof.
    constructor.
    - constructor; [exact (measurable_psum mZ) |]. intros n.
      exact (integrable_of_islp P 2 ltac:(linarith) (psum n)).
    - intros n A a. pose proof (filtration_sub n A a) as mA.
      pose proof (islp_rind (pmeasure P) A mA (of_real_ne_infty (P A))) as lA.
      pose proof (horth n (rind A) lA (measurable_rind (H := F n) A a)) as e0. clear horth mZ.
      unfold sint. unfold l2_inner in e0.
      refine (_ @ ap (fun t => integral (pmeasure P) (fun x => psum n x * rind A x) + t) e0 @ _).
      + refine (_ @ integral_plus (pmeasure P) (fun x => psum n x * rind A x)
                      (fun x => Z n x * rind A x)).
        apply ap, path_forall. intros x. change (psum (S n) x) with (psum n x + Z n x). cring_paths.
      + cring_paths.
  Qed.

  Context (L : R).

  Lemma psum_abs_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{hZ : forall n, IsLp (pmeasure P) 2 (Z n)}
      (mZ : forall n, @IsMeasurableMap X R (F (S n)) _ (Z n))
      (horth : forall n (g : X -> R), IsLp (pmeasure P) 2 g -> @IsMeasurableMap X R (F n) _ g
             -> l2_inner (pmeasure P) (Z n) g = 0)
      (hL : forall N, sum_range (fun n => l2_inner (pmeasure P) (Z n) (Z n)) N ≤ L)
      (n : nat) : integral (pmeasure P) (fun x => Rabs (psum n x)) ≤ 1 + L.
  Proof.
    pose proof (psum_inner mZ horth n) as e. pose proof (hL n) as b. clear horth mZ.
    pose proof (integrable_of_islp P 2 ltac:(linarith) (psum n)).
    refine (Rle_trans _ _ _ (integral_mono (pmeasure P) _ (fun x => 1 + psum n x * psum n x)
                               (fun x => abs_le_one_plus_square (psum n x))) _).
    rewrite (integral_plus (pmeasure P) (fun _ => 1) (fun x => psum n x * psum n x)).
    change (expectation P (fun _ => 1) + l2_inner (pmeasure P) (psum n) (psum n) ≤ 1 + L).
    rewrite (expectation_const P), e. linarith.
  Qed.

  (** * 2. Convergence *)

  Theorem square_martingale_series `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} `{hZ : forall n, IsLp (pmeasure P) 2 (Z n)}
      (mZ : forall n, @IsMeasurableMap X R (F (S n)) _ (Z n))
      (horth : forall n (g : X -> R), IsLp (pmeasure P) 2 g -> @IsMeasurableMap X R (F n) _ g
             -> l2_inner (pmeasure P) (Z n) g = 0)
      (hL : forall N, sum_range (fun n => l2_inner (pmeasure P) (Z n) (Z n)) N ≤ L)
    : {S : X -> R & ae (pmeasure P) (fun x => infinite_sum (fun n => Z n x) (S x))}.
  Proof.
    pose proof (ismartingale_psum mZ horth).
    destruct (martingale_convergence (pmeasure P) (fun U => of_real_ne_infty (P U)) F psum (1 + L)
                (psum_abs_bound mZ horth hL)) as [S [_ a]].
    exists S. exact (ae_mono (pmeasure P) _ _ (fun x h => Un_cv_shift_S _ _ h) a).
  Qed.
End SquareMartingale.
