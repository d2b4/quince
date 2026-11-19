(** The strong law of large numbers for independent identically
    distributed random variables with a finite fourth moment. Identical
    distribution is read as equal laws. A finite fourth moment makes the
    squares integrable, as [y² ≤ 1 + y⁴], and integrability passes
    between [f₀] and [fₖ] through the law; the means and the variances
    are equal, being expectations against the law. The variances are
    then bounded by that of [f₀], the centred sum [Sₙ] is
    [f₀ + ... + fₙ₋₁ - n E f₀], and StrongLaw gives the convergence of
    the averages [(f₀ + ... + fₙ) / (n + 1)] to [E f₀] off a null set.
    Pairwise independence suffices.

    Original; Durrett, *Probability: Theory and Examples*, section 2.3
    (Theorem 2.3.5), for the statement.

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series LimitAlgebra.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear AlmostEverywhere.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence
  LebesgueExpectation MarkovIntegral VarianceSum StrongLawBounds StrongLaw NullEvents.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section IdenticallyDistributed.

  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) (f : nat -> X -> R).

  Lemma integrable_square_of_fourth `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R) `{!IsMeasurableMap g}
    (h4 : IsIntegrable (pmeasure P) (fun x => g x * g x * (g x * g x)))
    : IsIntegrable (pmeasure P) (fun x => g x * g x).
  Proof.
    refine (integrable_dominated (pmeasure P) (fun x => g x * g x)
              (fun x => 1 + g x * g x * (g x * g x)) _).
    intro x. exact (Rle_trans _ _ _ (abs_le_one_plus_square (g x * g x)) (Rle_abs _)).
  Qed.

  Lemma integrable_square_iid `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hlaw : forall k, law P (f k) = law P (f 0))
    (h4 : IsIntegrable (pmeasure P) (fun x => f 0%nat x * f 0%nat x * (f 0%nat x * f 0%nat x)))
    (k : nat)
    : IsIntegrable (pmeasure P) (fun x => f k x * f k x).
  Proof.
    pose proof (@measurable_real_mult _ _ R _ _ idmap idmap _ _) as msq.
    pose proof (integrable_square_of_fourth (f 0%nat) (IsMeasurableMap0 := hm 0%nat) h4) as i0.
    pose proof (@integrable_law _ _ _ _ _ P _ (f 0%nat) (hm 0%nat) (fun y => y * y) msq i0) as l0.
    rewrite <- (hlaw k) in l0.
    exact (@integrable_of_law _ _ _ _ _ P _ (f k) (hm k) (fun y => y * y) l0).
  Qed.

  Lemma mean_iid `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hlaw : forall k, law P (f k) = law P (f 0)) (k : nat)
    : expectation P (f k) = expectation P (f 0%nat).
  Proof.
    refine (@expectation_by_law _ _ _ _ _ P _ (f k) (hm k) @ _
            @ (@expectation_by_law _ _ _ _ _ P _ (f 0%nat) (hm 0%nat))^).
    exact (ap (fun Q => expectation Q idmap) (hlaw k)).
  Qed.

  Lemma variance_iid `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hlaw : forall k, law P (f k) = law P (f 0)) (k : nat)
    : variance P (f k) = variance P (f 0%nat).
  Proof.
    unfold variance. rewrite (mean_iid hm hlaw k). set (mu := expectation P (f 0%nat)).
    pose proof (@measurable_real_plus _ _ R _ _ idmap (fun _ => - mu) _ _) as m1.
    pose proof (@measurable_real_mult _ _ R _ _ (fun y => y + - mu) (fun y => y + - mu) m1 m1)
      as mg.
    set (g := fun y => (y + - mu) * (y + - mu)) in mg. change (IsMeasurableMap g) in mg.
    refine ((@expectation_law _ _ _ _ _ P _ (f k) (hm k) g mg)^ @ _
            @ @expectation_law _ _ _ _ _ P _ (f 0%nat) (hm 0%nat) g mg).
    exact (ap (fun Q => expectation Q g) (hlaw k)).
  Qed.

  Lemma partial_iid `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hlaw : forall k, law P (f k) = law P (f 0)) (n : nat) (x : X)
    : partial P f n x = sum_range (fun k => f k x) n - INR n * expectation P (f 0%nat).
  Proof.
    induction n as [| n IH].
    - change (@paths R 0 (0 - 0 * expectation P (f 0%nat))). cring_paths.
    - change (partial P f n x + centered P f n x
              = sum_range (fun k => f k x) n + f n x - (1 + INR n) * expectation P (f 0%nat)).
      rewrite IH. unfold centered. rewrite (mean_iid hm hlaw n). cring_paths.
  Qed.

  (** The strong law for independent identically distributed random
      variables with a finite fourth moment: off a null set, the averages
      [(f₀ + ... + fₙ) / (n + 1)] converge to the common mean. *)
  Theorem strong_law_iid `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
    (hlaw : forall k, law P (f k) = law P (f 0))
    (h4 : IsIntegrable (pmeasure P) (fun x => f 0%nat x * f 0%nat x * (f 0%nat x * f 0%nat x)))
    : ae (pmeasure P) (fun x => Un_cv (fun n => sum_range (fun k => f k x) (S n) * / INR (S n))
                                  (expectation P (f 0%nat))).
  Proof.
    pose proof (integrable_square_iid hm hlaw h4) as hs.
    assert (hB : forall k, variance P (f k) ≤ variance P (f 0%nat)).
    { intro k. rewrite (variance_iid hm hlaw k). exact (Rle_refl _). }
    refine (ae_mono _ _ _ _ (strong_law_almost_surely P f hm hs hind _ hB)). intros x cv.
    refine (Un_cv_ext _ _ _ _ (transport (Un_cv _) (Rplus_0_l _)
                                 (CV_plus _ _ _ _ cv (Un_cv_const _)))).
    intro n. cbv beta. rewrite (partial_iid hm hlaw (S n) x).
    pose proof (INR_S_pos n) as pa.
    generalize dependent (INR n.+1). generalize (sum_range (fun k => f k x) n.+1).
    generalize (expectation P (f 0%nat)). intros u s a pa.
    cfield_paths. exact (Rlt_neq _ pa).
  Qed.

End IdenticallyDistributed.
