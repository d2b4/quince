(** Stokes's theorem on any box. For [g] on [R^(k+1)] whose partial [h] along
    place [i] is continuous,
    [∫_{[a,b]} h = ∫_{[a',b']} (g ∘ face(i, bᵢ) - g ∘ face(i, aᵢ))]
    ([integral_box_partial]), with [[a', b']] the box without side [i]. For a
    [k]-form [w] on [R^(k+1)] whose partials are continuous,
    [∫_{[a,b]} d w = Σᵢ (-1)^i ∫_{[a',b']} (w ∘ face(i, bᵢ) - w ∘ face(i, aᵢ))]
    on [e without i] ([stokes_box]). [Differential/StokesBox] is the unit cube,
    with the same proof.

    Original. Sjamaar, *Manifolds and Differential Forms*, revised edition (2017),
    Theorem 5.11, p. 70, for the unit cube, whose proof integrates [∂gᵢ/∂tᵢ] in
    [tᵢ] first.

    Contents:
    1. The partial along one place
    2. Stokes's theorem on a box
    3. Examples

    Layer: Differential.
    Dependencies: VecInsert, ExtDerivExpand, ExtDeriv, FormPartials, Forms, StokesBox;
    Tensor IteratedPartialsOpen, WedgeOne; Measure BoxContinuous, LebesgueVecInvariant,
    LebesgueVec, VecGrid, VecSigma, IndicatorReal, IntegralLinear, Integrable, Integral,
    Measure, MeasurableReal, Borel, MeasurableMap, SigmaAlgebra; Topology SupContinuous,
    CompactBox, RealMetric, Space; Analysis FTC, PartialIncrement, ContinuityVec,
    FrechetDerivative, OpenVec, Derivatives, Continuity, FunctionLimits; LinearAlgebra
    DotProduct; Algebra FreeModule, Module; Combinatorics ListSum, FiniteSumRing; Reals
    Axioms, Derived, Ring, Order, Inequalities, Abs, Dist, Pow; Hierarchy List, FinSets,
    FinNat, Operations, Notations, Projective; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets FinNat Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist Pow.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import FunctionLimits Continuity Derivatives OpenVec FrechetDerivative
  ContinuityVec PartialIncrement FTC.
From Quince.Topology Require Import Space RealMetric CompactBox SupContinuous.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Measure Integrable Integral
  IntegralLinear IndicatorReal VecSigma VecGrid LebesgueVec LebesgueVecInvariant BoxContinuous.
From Quince.Tensor Require Import IteratedPartialsOpen WedgeOne.
From Quince.Differential Require Import Forms FormPartials ExtDeriv ExtDerivExpand VecInsert StokesBox.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance open_R.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance BoxContinuous.open_vec.

Section Box.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** * 1. The partial along one place *)

  Lemma rind_box_permute (n : nat) (e : Fin n <~> Fin n) (a b x : Fin n -> R)
    : rind (vec_box a b) (fun i => x (e i))
      = rind (vec_box (fun l => a (e^-1 l)) (fun l => b (e^-1 l))) x.
  Proof.
    destruct (LEM (vec_box (fun l => a (e^-1 l)) (fun l => b (e^-1 l)) x) _) as [p | p].
    - rewrite (rind_in _ _ p). apply rind_in. intro i.
      exact (transport (fun l => (a l ≤ x (e i)) * (x (e i) ≤ b l)) (eissect e i) (p (e i))).
    - rewrite (rind_out _ _ p). apply rind_out. intro q. apply p. intro j.
      exact (transport (fun l => (a (e^-1 j) ≤ x l) * (x l ≤ b (e^-1 j))) (eisretr e j) (q (e^-1 j))).
  Qed.

  (** Place [i] is brought last by the permutation invariance of [lebesgue_vec]
      and integrated first. *)
  Theorem integral_box_partial (k : nat) (i : Fin k.+1) (a b : Fin k.+1 -> R) (hab : forall j, a j ≤ b j)
    (g h : (Fin k.+1 -> R) -> R) `{!IsContinuous h} (hg : forall y, rpartial g y i (h y))
    : integral (lebesgue_vec k.+1) (fun x => rind (vec_box a b) x * h x)
      = integral (lebesgue_vec k)
          (fun t => rind (vec_box (fun q => a (fskip k i q)) (fun q => b (fskip k i q))) t
                    * (g (vec_insert k i (b i) t) - g (vec_insert k i (a i) t))).
  Proof.
    pose (e := fpick_equiv k i).
    pose proof (continuous_vec_permute e).
    pose proof (continuous_compose (fun x : Fin k.+1 -> R => fun j => x (e j)) h) as ch.
    pose proof (measurable_vec_continuous k.+1 h).
    pose proof (measurable_rind (vec_box a b) (measurable_vec_box k.+1 _ _)).
    refine ((integral_lebesgue_vec_permute k.+1 e _)^ @ _).
    refine (ap (integral (lebesgue_vec k.+1))
              (path_forall _ _ (fun x => ap (fun r => r * _) (rind_box_permute k.+1 e a b x)))
            @ _).
    refine (integral_box_continuous_S k (fun x => h (fun j => x (e j))) (IsContinuous0 := ch)
              (fun l => a (e^-1 l)) (fun l => b (e^-1 l)) (fun l => hab _) @ _).
    apply (ap (integral (lebesgue_vec k))). apply path_forall. intro t. apply ap.
    refine (FTC_Riemann (fun s => g (vec_insert k i s t)) _ _ _ _ _).
    intros s _ _. apply derivable_pt_lim_unshift.
    exact (transport (fun F => derivable_pt_lim F 0 (h (vec_insert k i s t)))
             (path_forall _ _ (fun u => ap g (vec_insert_shift k i s u t)))
             (hg (vec_insert k i s t))).
  Qed.

  Lemma integrable_box_scal (n : nat) (a b : Fin n -> R) (hab : forall j, a j ≤ b j) (c : R)
    (f : (Fin n -> R) -> R) `{!IsContinuous f}
    : IsIntegrable (lebesgue_vec n) (fun x => c * (rind (vec_box a b) x * f x)).
  Proof.
    pose proof (ismeasure_lebesgue_vec n).
    apply integrable_scal; [exact _ |].
    exact (integrable_box_continuous n f _ _ hab).
  Qed.

  (** * 2. Stokes's theorem on a box *)

  Theorem stokes_box {k : nat} (w : form k.+1 k) (P : list (Fin k.+1) -> form k.+1 k)
    (hw : IsFormOn (fun _ => Build_HProp Unit) w)
    (hP : IsFormPartialsOn (fun _ => Build_HProp Unit) 1 w P)
    (a b : Fin k.+1 -> R) (hab : forall j, a j ≤ b j)
    : integral (lebesgue_vec k.+1)
        (fun x => rind (vec_box a b) x
                  * ext_deriv (fun j => P (j :: nil)) x (fun i => fbasis k.+1 i))
      = sum_fin k.+1 (fun i => pow (- 1) (fin_to_nat i)
          * integral (lebesgue_vec k)
              (fun t => rind (vec_box (fun q => a (fskip k i q)) (fun q => b (fskip k i q))) t
                 * (w (vec_insert k i (b i) t) (fun l => fbasis k.+1 (fskip k i l))
                    - w (vec_insert k i (a i) t) (fun l => fbasis k.+1 (fskip k i l))))).
  Proof.
    pose proof (ismeasure_lebesgue_vec k.+1).
    pose (v := fun (i : Fin k.+1) (l : Fin k) => fbasis k.+1 (fskip k i l)).
    assert (hD : forall j, IsFormOn (fun _ => Build_HProp Unit) (P (j :: nil))).
    { intro j. exact (isformon_partials _ isopenvec_full 1 w P hw hP (j :: nil) (leq_refl 1)). }
    assert (cD : forall i, IsContinuous (fun y => P (i :: nil) y (v i))).
    { intro i. apply iscontinuous_of_continuous_at_vec. intro y.
      exact (continuous_at_vec_coord _ y i (snd (hP (v i)) nil (leq_refl 1) y tt)). }
    transitivity (integral (lebesgue_vec k.+1)
                    (fun x => sum_fin k.+1 (fun i => pow (- 1) (fin_to_nat i)
                       * (rind (vec_box a b) x * P (i :: nil) x (v i))))).
    { apply ap, path_forall. intro x. rewrite (ext_deriv_basis _ _ hD x tt).
      rewrite sum_fin_mult_l. apply sum_fin_ext. intro i. unfold v. ring_paths. }
    rewrite (integral_sum_fin _ k.+1 _ (fun i => integrable_box_scal k.+1 a b hab _ _)).
    apply sum_fin_ext. intro i.
    pose proof (measurable_vec_continuous k.+1 (fun y => P (i :: nil) y (v i))).
    pose proof (measurable_rind (vec_box a b) (measurable_vec_box k.+1 _ _)).
    rewrite integral_scal; [| exact _ | exact _]. apply ap.
    refine (integral_box_partial k i a b hab (fun y => w y (v i)) _ _).
    intro y.
    refine (transport (fun G => rpartial G y i _) (path_forall _ _ (fun z => _))
              (snd (fst (hP (v i))) nil (leq_refl 1) y tt i)).
    exact (fst (fst (hP (v i))) z tt).
  Qed.

End Box.

(** * 3. Examples *)

Example unit_cube_is_box `{Funext} (n : nat)
  : unit_cube n = vec_box (fun _ => 0) (fun _ => 1)
  := idpath.
