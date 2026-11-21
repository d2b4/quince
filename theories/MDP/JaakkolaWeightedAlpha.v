(** The theorem of Jaakkola, Jordan and Singh in a weighted maximum
    norm with [α = β]: the update [xₜ₊₁(i) = (1 - αₜ(i)) xₜ(i) +
    αₜ(i) (Fₜ(i) + wₜ(i))], step sizes and sampling weights equal. It is
    [MDP/JaakkolaWeighted] with [β := α], whose hypotheses [0 ≤ β] and
    [β ≤ α] then hold outright.

    Re-proved from FormalML (QLearn/jaakkola_vector,
    [Jaakkola_alpha_unbounded_N], [Jaakkola_alpha_unbounded_uniformly_N],
    lines 5807-5921 read; the module names no author; IBM's FormalML
    project).
    Changes: weighted, where upstream's [α = β] forms use the plain
    maximum norm (unit weights recover them); [0 ≤ αₜ ≤ 1] only from
    some [N] on, or from uniformly converging sums of squares; [Σ αₜ²]
    given as tails, as in [MDP/JaakkolaEventually].
    Against Theorem 1 of the paper (Jaakkola, Jordan and Singh, Neural
    Computation 6(6), 1994; pp. 6 and 15 of the authors' copy) with
    [βₙ = αₙ]: [αₜ ≤ 1] and the tails of [Σ αₜ²] at most [ε] from a
    given [N], or the sums converging uniformly, in place of
    [Σ αₙ² < ∞] w.p.1; the noise square integrable.

    Contents:
    1. The form with [α = β]

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/jaakkola_vector
    (`Jaakkola_alpha_unbounded_N`, `Jaakkola_alpha_unbounded_uniformly_N`,
    lines 5807-5921 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886;
    7583 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Abs.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries AlmostEverywhere LpIntegrable L2Hilbert
  CondExpL2 CondExpPos UniformAE.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 JaakkolaWeighted.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The form with [α = β] *)

Section AlphaEqualsBeta.
  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context {n : nat} (W : Fin n -> R) (hW : forall i, 0 < W i) (x alpha w Fd : nat -> Fin n -> X -> R)
    (g A : R) (hg0 : 0 < g) (hg1 : g < 1) (hA : 0 ≤ A)
    (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + alpha t i z * (Fd t i z + w t i z)).

  Local Notation hab := (ae_of_all (pmeasure P) _ (fun z t i => Rle_refl (alpha t i z))).

  Theorem jaakkola_weighted_alpha_eventually `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {h : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) h)
                           (ae (pmeasure P) (fun z => h z ≤ of_real
                              (A * ((1 + wmax_abs n W (fun j => x t j z))
                                    * (1 + wmax_abs n W (fun j => x t j z))))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (W i * Fd t i z) ≤ g * wmax_abs n W (fun j => x t j z)))
      (N : nat) (eps : R)
    (ha1 : ae (pmeasure P) (fun z => forall t i, (N <= t)%nat -> alpha t i z ≤ 1))
    (hT : forall i, ae (pmeasure P) (fun z => forall M, sum_range (fun k => alpha (k + N)%nat i z
                                                                       * alpha (k + N)%nat i z) M ≤ eps))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof.
    exact (jaakkola_weighted_eventually P F W hW x alpha alpha w Fd g A hg0 hg1 hA hrec mx0 ma ma mF mw ha0 ha0
             hab ha hce hv hF N eps ha1 hT).
  Qed.

  Theorem jaakkola_weighted_alpha_uniformly `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
      (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
      (ma : forall i, IsAdapted F (fun t => alpha t i))
      (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
      (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
      (ha0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ alpha t i z))
      (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
      (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
      (hv : forall t i, {h : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) h)
                           (ae (pmeasure P) (fun z => h z ≤ of_real
                              (A * ((1 + wmax_abs n W (fun j => x t j z))
                                    * (1 + wmax_abs n W (fun j => x t j z))))))})
      (hF : ae (pmeasure P) (fun z => forall t i, Rabs (W i * Fd t i z) ≤ g * wmax_abs n W (fun j => x t j z)))
      (La : Fin n -> X -> R)
    (hLa : forall i, uniform_ae_cv (pmeasure P) (fun m z => sum_range (fun k => alpha k i z * alpha k i z) m) (La i))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof.
    exact (jaakkola_weighted_uniformly P F W hW x alpha alpha w Fd g A hg0 hg1 hA hrec mx0 ma ma mF mw ha0 ha0
             hab ha hce hv hF La La hLa hLa).
  Qed.
End AlphaEqualsBeta.
