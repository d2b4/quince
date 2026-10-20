(** A function of a point of a finite type is a finite sum of point
    indicators: for [e : X ≃ Fin m],
    [f(y) = Σⱼ f(e⁻¹ j) 1{y = e⁻¹ j}]. Taking expectations under a
    distribution [p] gives [E_p f = Σⱼ f(e⁻¹ j) P_p(e⁻¹ j)]. The
    indicator of the level set [{h = x}] of a map into [X] is the point
    indicator at [h z], and an expectation under [p] of measurable maps
    is measurable. These turn the sampled target of Q-learning into a
    sum of independent indicators with known factors.

    Original.

    Contents:
    1. A function of a finitely valued point as a sum
    2. Measurability
    3. Examples

    Layer: MDP.
    Dependencies: PmfExpectation, Pmf; Probability FiniteSpace; Measure
    IndicatorReal, MeasurableReal, Borel, MeasurableMap, SigmaAlgebra;
    Combinatorics ListSum, FiniteSum; Reals Axioms, Ring; Hierarchy
    Operations, Notations; HoTT Basics, Types, ExcludedMiddle,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Finite.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal IndicatorReal.
From Quince.Probability Require Import FiniteSpace.
From Quince.MDP Require Import Pmf PmfExpectation.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. A function of a finitely valued point as a sum *)

(** [1] at [x], [0] elsewhere. *)
Definition point_ind {X : Type} `{DecidablePaths X} (y x : X) : R := if dec (y = x) then 1 else 0.

Section Select.

  Context {X : Type} `{DecidablePaths X} {m : nat} (e : X <~> Fin m).

  Lemma select_sum (f : X -> R) (y : X) : f y = sum_fin m (fun j => f (e^-1 j) * point_ind y (e^-1 j)).
  Proof.
    symmetry. refine (sum_fin_single m _ (e y) _ @ _).
    - intros k nk. unfold point_ind. destruct (dec (y = e^-1 k)) as [p | np].
      + destruct (nk ((ap e p @ eisretr e k)^)).
      + ring_paths.
    - unfold point_ind. rewrite (eissect e y). destruct (dec (y = y)) as [p | np].
      + ring_paths.
      + destruct (np idpath).
  Qed.

  Lemma pmf_expect_sum_fin (p : Pmf X) (n : nat) (u : Fin n -> X -> R)
    : pmf_expect p (fun y => sum_fin n (fun j => u j y)) = sum_fin n (fun j => pmf_expect p (u j)).
  Proof.
    induction n as [| n IH].
    - exact (pmf_expect_zero p).
    - cbn. rewrite (pmf_expect_plus p), (IH (fun j => u (inl j))). reflexivity.
  Qed.

  Lemma pmf_expect_select (p : Pmf X) (f : X -> R)
    : pmf_expect p f = sum_fin m (fun j => f (e^-1 j) * pmf_expect p (fun y => point_ind y (e^-1 j))).
  Proof.
    rewrite (pmf_expect_ext p f _ (select_sum f)), (pmf_expect_sum_fin p m).
    apply sum_fin_ext. intros j. exact (pmf_expect_scal p _ _).
  Qed.

End Select.

(** * 2. Measurability *)

Section Measurable.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} {Ω : Type} `{IsSigmaAlgebra Ω}.

  Lemma measurable_pmf_expect (p : Pmf X) (g : X -> Ω -> R) (mg : forall x, IsMeasurableMap (g x))
    : IsMeasurableMap (fun z => pmf_expect p (fun x => g x z)).
  Proof.
    unfold pmf_expect. induction (pmf_outcomes p) as [| y l IH].
    - exact (measurable_real_const 0).
    - change (IsMeasurableMap (fun z => g (snd y) z * fst y + outcome_expect l (fun x => g x z))). exact _.
  Qed.

  Lemma rind_point `{DecidablePaths X} (h : Ω -> X) (x : X) (z : Ω)
    : rind (fun z => Build_HProp (h z = x)) z = point_ind (h z) x.
  Proof.
    unfold point_ind. destruct (dec (h z = x)) as [p | np].
    - exact (rind_in _ z p).
    - exact (rind_out _ z np).
  Qed.

End Measurable.

(** * 3. Examples *)

Example point_ind_same : point_ind true true = 1 := idpath.

Example point_ind_other : point_ind true false = 0 := idpath.

