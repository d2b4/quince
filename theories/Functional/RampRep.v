(** Finite measures on the reals given through ramps. A finite measure
    [mu] with full mass on [[0, 1]] represents a functional [L] on ramps
    ([IsRampRep mu L]) when [mu ⊤ = L 1] and, for [0 ≤ t < b ≤ 1],
    [F t ≤ L (ramp t b) ≤ F b], where [F] is the distribution function
    of [mu]. A probability measure with full mass on [[0, 1]] represents
    [f ↦ E[f ∘ clamp 0 1]] ([isramprep_probability]), so [rm_measure L]
    represents [L] ([isramprep_rm_measure]); the relation is closed
    under sums and nonnegative multiples ([isramprep_plus],
    [isramprep_scal]); and two finite measures representing functionals
    that agree on the functions continuous on [[0, 1]] agree on every
    Borel set ([ramprep_unique]). So an identity between nonnegative
    combinations of represented functionals passes to the measures, with
    no integral against a sum of measures: the step by which van Neerven
    makes [(x, y) ↦ P_{x,y}] sesquilinear.

    Original. The uniqueness is that of the Riesz–Markov theorem as van
    Neerven, Functional Analysis (arXiv 2112.11166v8), proof of Theorem
    9.16, p. 317, uses it for the measures [P_{x,y}] of (9.3), read for
    this file; here for finite positive measures with full mass on
    [[0, 1]], proved through ramps and distribution functions.

    Contents:
    1. Representation on ramps
    2. Sums, multiples and the zero measure
    3. Uniqueness
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import ExtremeValue.
From Quince.Analysis Require Import LimitOrder.
From Quince.Measure Require Import SigmaAlgebra.
From Quince.Measure Require Import FiniteMeasure.
From Quince.Measure Require Import MeasureMonotone.
From Quince.Measure Require Import MeasureUnique.
From Quince.Measure Require Import Borel.
From Quince.Probability Require Import ProbabilityMeasure.
From Quince.Probability Require Import LebesgueExpectation.
From Quince.Probability Require Import DistributionFunction.
From Quince.Probability Require Import DistributionUnique.
From Quince.Probability Require Import Ramp.
From Quince.Functional Require Import PositiveFunctional.
From Quince.Functional Require Import RieszMarkov.
From Quince.Functional Require Import RieszMarkovUnique.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Representation on ramps *)

Class IsRampRep `{lem : ExcludedMiddle} `{ua : Univalence}
    (mu : (R -> HProp) -> R) (L : (R -> R) -> R) := {
  ramprep_finite :: IsFiniteMeasure mu ;
  ramprep_below : forall t, t < 0 -> distribution_function mu t = 0 ;
  ramprep_one : distribution_function mu 1 = mu ⊤ ;
  ramprep_top : mu ⊤ = L (fun _ => 1) ;
  ramprep_squeeze : forall t b, 0 ≤ t -> t < b -> b ≤ 1 ->
    (distribution_function mu t ≤ L (ramp t b)) * (L (ramp t b) ≤ distribution_function mu b) }.

Arguments ramprep_below {lem ua} mu L {_} t _.
Arguments ramprep_one {lem ua} mu L {_}.
Arguments ramprep_top {lem ua} mu L {_}.
Arguments ramprep_squeeze {lem ua} mu L {_} t b _ _ _.

Section Represent.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  (** A probability measure with full mass on [[0, 1]] represents
      [f ↦ E[f ∘ clamp 0 1]]. *)
  Lemma isramprep_probability (P : (R -> HProp) -> R) `{!IsProbabilityMeasure P}
      (P0 : forall t, t < 0 -> distribution_function P t = 0)
      (P1 : distribution_function P 1 = 1)
    : IsRampRep P (fun f => expectation P (fun x => f (clamp 0 1 x))).
  Proof.
    snapply Build_IsRampRep.
    - exact _.
    - exact P0.
    - exact (P1 @ probability_top^).
    - exact (probability_top @ (expectation_const P 1)^).
    - intros t b t0 tb b1. exact (ramp_clamp_between P t b t0 tb b1).
  Qed.

  (** Representing a functional depends only on its values on the
      functions continuous on [[0, 1]]. *)
  Lemma isramprep_ext (mu : (R -> HProp) -> R) (L M : (R -> R) -> R) `{!IsRampRep mu L}
      (h : forall f, continuous_on f 0 1 -> L f = M f)
    : IsRampRep mu M.
  Proof.
    snapply Build_IsRampRep.
    - exact _.
    - exact (ramprep_below mu L).
    - exact (ramprep_one mu L).
    - exact (ramprep_top mu L @ h _ (continuous_on_const 1 0 1)).
    - intros t b t0 tb b1. rewrite <- (h _ (continuous_on_ramp t b)).
      exact (ramprep_squeeze mu L t b t0 tb b1).
  Qed.

  Context `{HasTrChoice 0 nat}.

  (** [rm_measure L] represents [L]. *)
  Lemma isramprep_rm_measure (L : (R -> R) -> R) `{!IsUnitPositive L}
    : IsRampRep (rm_measure L) L.
  Proof.
    pose proof (isramprep_probability (rm_measure L)
                  (fun t ht => rm_measure_distribution L t @ rm_dist_below L t ht)
                  (rm_measure_distribution L 1 @ rm_dist_above L 1 (Rle_refl _))).
    exact (isramprep_ext _ _ L (fun f hf => (riesz_markov_unit L f hf)^)).
  Qed.

End Represent.

(** * 2. Sums, multiples and the zero measure *)

Section Closure.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Lemma isramprep_zero : IsRampRep (fun _ => 0) (fun _ => 0).
  Proof.
    snapply Build_IsRampRep.
    - exact isfinitemeasure_zero.
    - intros t _. reflexivity.
    - reflexivity.
    - reflexivity.
    - intros t b _ _ _. exact (Rle_refl 0, Rle_refl 0).
  Qed.

  Lemma isramprep_plus (mu nu : (R -> HProp) -> R) (L M : (R -> R) -> R)
      `{!IsRampRep mu L} `{!IsRampRep nu M}
    : IsRampRep (fun U => mu U + nu U) (fun f => L f + M f).
  Proof.
    snapply Build_IsRampRep.
    - exact (isfinitemeasure_plus mu nu).
    - intros t ht. exact (ap011 plus (ramprep_below mu L t ht) (ramprep_below nu M t ht) @ Rplus_0_l 0).
    - exact (ap011 plus (ramprep_one mu L) (ramprep_one nu M)).
    - exact (ap011 plus (ramprep_top mu L) (ramprep_top nu M)).
    - intros t b t0 tb b1.
      destruct (ramprep_squeeze mu L t b t0 tb b1) as [l1 r1].
      destruct (ramprep_squeeze nu M t b t0 tb b1) as [l2 r2].
      unfold distribution_function in *. split; linarith.
  Qed.

  Lemma isramprep_scal (c : R) (c0 : 0 ≤ c) (mu : (R -> HProp) -> R) (L : (R -> R) -> R)
      `{!IsRampRep mu L}
    : IsRampRep (fun U => c * mu U) (fun f => c * L f).
  Proof.
    snapply Build_IsRampRep.
    - exact (isfinitemeasure_scal c c0 mu).
    - intros t ht. refine (ap (mult c) (ramprep_below mu L t ht) @ _). cring_paths.
    - exact (ap (mult c) (ramprep_one mu L)).
    - exact (ap (mult c) (ramprep_top mu L)).
    - intros t b t0 tb b1.
      destruct (ramprep_squeeze mu L t b t0 tb b1) as [l r].
      exact (Rmult_le_compat_l c _ _ c0 l, Rmult_le_compat_l c _ _ c0 r).
  Qed.

End Closure.

(** * 3. Uniqueness *)

Section Unique.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context (mu nu : (R -> HProp) -> R) (L M : (R -> R) -> R)
    `{!IsRampRep mu L} `{!IsRampRep nu M}
    (h : forall f, continuous_on f 0 1 -> L f = M f).

  Lemma ramprep_le_top (U : R -> HProp) (mU : measurable_R U) : mu U ≤ mu ⊤.
  Proof. exact (measure_mono mu U ⊤ mU measurable_top (fun _ _ => tt)). Qed.

  Lemma ramprep_dist_le (t : R) (t0 : 0 ≤ t) (t1 : t < 1)
    : distribution_function mu t ≤ distribution_function nu t.
  Proof.
    refine (Un_cv_ge_const _ _ _ (distribution_right_continuous nu t) _). intros n.
    pose proof (Rinv_pos _ (INR_S_pos n)) as hn.
    set (b := Rmin (t + / INR (S n)) ((t + 1) / 2)).
    assert (tb : t < b) by (refine (Rmin_case (fun y => t < y) _ _ _ _); cbn; linarith).
    assert (b1 : b ≤ 1) by (refine (Rle_trans _ _ _ (Rmin_r _ _) _); linarith).
    refine (Rle_trans _ _ _ (fst (ramprep_squeeze mu L t b t0 tb b1)) _).
    rewrite (h (ramp t b) (continuous_on_ramp t b)).
    refine (Rle_trans _ _ _ (snd (ramprep_squeeze nu M t b t0 tb b1)) _).
    exact (distribution_mono nu _ _ (Rmin_l _ _)).
  Qed.

End Unique.

(** Two finite measures representing functionals that agree on the
    functions continuous on [[0, 1]] agree on every Borel set. *)
Theorem ramprep_unique `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (mu nu : (R -> HProp) -> R) (L M : (R -> R) -> R)
    `{!IsRampRep mu L} `{!IsRampRep nu M}
    (h : forall f, continuous_on f 0 1 -> L f = M f)
    (U : R -> HProp) (mU : measurable_R U)
  : mu U = nu U.
Proof.
  assert (top : mu ⊤ = nu ⊤).
  { exact (ramprep_top mu L @ h _ (continuous_on_const 1 0 1) @ (ramprep_top nu M)^). }
  assert (above : forall S K `{!IsRampRep S K} t, 1 ≤ t -> distribution_function S t = S ⊤).
  { intros S K ? t ht. apply Rle_antisym.
    - exact (ramprep_le_top S K _ (borel_ray_le t)).
    - rewrite <- (ramprep_one S K). exact (distribution_mono S _ _ ht). }
  refine (measure_unique_choice mu nu is_ray borel_is_ray _ top U (generated_ray_borel U mU)).
  intros V [t p]. rewrite p. change (distribution_function mu t = distribution_function nu t).
  destruct (Rle_lt_dec 0 t) as [t0 | t0].
  - destruct (Rle_lt_dec 1 t) as [t1 | t1].
    + exact (above mu L _ t t1 @ top @ (above nu M _ t t1)^).
    + apply Rle_antisym.
      * exact (ramprep_dist_le mu nu L M h t t0 t1).
      * exact (ramprep_dist_le nu mu M L (fun f hf => (h f hf)^) t t0 t1).
  - exact (ramprep_below mu L t t0 @ (ramprep_below nu M t t0)^).
Qed.

(** * 4. Examples *)

(** The zero measure represents the zero functional, and is the only
    finite measure that does. *)
Example ramprep_zero_unique `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (mu : (R -> HProp) -> R) `{!IsRampRep mu (fun _ => 0)}
    (U : R -> HProp) (mU : measurable_R U)
  : mu U = 0
  := ramprep_unique mu (fun _ => 0) (fun _ => 0) (fun _ => 0)
       (IsRampRep1 := isramprep_zero) (fun _ _ => idpath) U mU.
