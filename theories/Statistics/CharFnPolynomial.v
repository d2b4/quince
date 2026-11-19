(** Equal characteristic functions give equal expectations of every
    polynomial in [cos (ω x + β)] ([char_fn_eq_polyfun_cos]), the first
    step of Lévy's uniqueness theorem by trigonometric approximation.

    A polynomial in [cos y] is a cosine sum [Σ a cos (k y)]
    ([polyfun_cosine_sum], in Analysis/CosineSum). The expectation of
    [cos (k (ω x + β))] is [cos (k β) Re φ(k ω) - sin (k β) Im φ(k ω)]
    by the addition formula ([expectation_cos_affine]), so the
    expectation of a cosine sum in [ω x + β] is a sum of values of [φ]
    ([expectation_cosine_sum]), and two laws with the same [φ] give it the
    same value.

    Original. The uniqueness theorem it begins is stated in Avigad,
    Hölzl and Serafin, "A formally verified proof of the central limit
    theorem", arXiv 1405.7012v3, section 4.3, pp. 29–30
    ([Levy_uniqueness]), who prove it by the inversion formula; the
    route through trigonometric approximation is this library's.

    Contents:
    1. Expectations of cosine sums
    2. Equal characteristic functions
    3. Examples

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Complex TrigSeries TrigIdentities TrigDerivative
  TrigBounds PolyFun CosineSum.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal MeasurableTrig
  Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation.
From Quince.Statistics Require Import CharacteristicFunction.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Expectations of cosine sums *)

Section Expectations.


  (** [E cos (k (ω x + β))], read off [φ(k ω)]. *)
  Definition char_cos `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : (R -> HProp) -> R) (k w b : R) : R
    := cos (k * b) * Re (char_fn Q (k * w)) - sin (k * b) * Im (char_fn Q (k * w)).

  Fixpoint char_cosine_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : (R -> HProp) -> R) (l : list (R * R)) (w b : R) : R
    := match l with
       | nil => 0
       | (a, k) :: l' => a * char_cos Q k w b + char_cosine_sum Q l' w b
       end.

  Lemma measurable_cos_affine `{lem : ExcludedMiddle} `{ua : Univalence} (k w b : R)
    : IsMeasurableMap (fun x : R => cos (k * (w * x + b))).
  Proof.
    refine (borel_continuous_R _ (IsContinuous0 := iscontinuous_of_pt _ _)).
    intro x. refine (continuity_pt_comp (fun x => k * (w * x + b)) cos x _ (continuity_pt_cos _)).
    refine (continuity_pt_mult (fun _ => k) _ x (continuity_pt_const k x) _).
    refine (continuity_pt_plus _ (fun _ => b) x _ (continuity_pt_const b x)).
    exact (continuity_pt_mult (fun _ => w) idmap x (continuity_pt_const w x)
             (continuity_pt_id x)).
  Qed.

  Lemma expectation_cos_affine `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : (R -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q} (k w b : R)
    : expectation Q (fun x => cos (k * (w * x + b))) = char_cos Q k w b.
  Proof.
    assert (e : (fun x => cos (k * (w * x + b)))
                = (fun x => cos (k * b) * cos ((k * w) * x)
                            + - (sin (k * b) * sin ((k * w) * x)))).
    { apply path_forall; intro x.
      assert (z : k * (w * x + b) = (k * w) * x + k * b) by cring_paths.
      rewrite z, (snd (sin_cos_plus _ _)). cring_paths. }
    rewrite e.
    pose proof (measurable_cos_scale (k * w)). pose proof (measurable_sin_scale (k * w)).
    pose proof (integrable_scal_bounded Q (cos (k * b)) (fun x => cos ((k * w) * x))
                  (fun x => cos_abs_le _)) as i1.
    pose proof (integrable_scal_bounded Q (sin (k * b)) (fun x => sin ((k * w) * x))
                  (fun x => sin_abs_le _)) as i2.
    pose proof (integrable_opp (pmeasure Q) (fun x => sin (k * b) * sin ((k * w) * x))) as i3.
    rewrite (expectation_plus Q _ _ (IsIntegrable0 := i1) (IsIntegrable1 := i3)),
      expectation_opp, !expectation_scal.
    1: reflexivity. all: exact _.
  Qed.

  Lemma integrable_cosine_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : (R -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q}
      (l : list (R * R)) (w b : R)
    : IsIntegrable (pmeasure Q) (fun x => cosine_sum l (w * x + b)).
  Proof.
    induction l as [|[a k] l IH]; cbn.
    - exact (integrable_const Q 0).
    - pose proof (integrable_scal_bounded Q a (fun x => cos (k * (w * x + b)))
                    (IsMeasurableMap0 := measurable_cos_affine k w b) (fun x => cos_abs_le _)).
      exact (integrable_plus (pmeasure Q) (fun x => a * cos (k * (w * x + b)))
               (fun x => cosine_sum l (w * x + b))).
  Qed.

  Lemma expectation_cosine_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : (R -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q}
      (l : list (R * R)) (w b : R)
    : expectation Q (fun x => cosine_sum l (w * x + b)) = char_cosine_sum Q l w b.
  Proof.
    induction l as [|[a k] l IH]; cbn.
    - exact (expectation_const Q 0).
    - pose proof (integrable_scal_bounded Q a (fun x => cos (k * (w * x + b)))
                    (IsMeasurableMap0 := measurable_cos_affine k w b) (fun x => cos_abs_le _)).
      pose proof (integrable_cosine_sum Q l w b).
      rewrite (expectation_plus Q (fun x => a * cos (k * (w * x + b)))
                 (fun x => cosine_sum l (w * x + b))),
        (expectation_scal Q a _ (IsMeasurableMap0 := measurable_cos_affine k w b)),
        (expectation_cos_affine Q), IH.
      1: reflexivity. all: exact _.
  Qed.

End Expectations.

(** * 2. Equal characteristic functions *)

Section Equal.

  Lemma char_cosine_sum_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q1 Q2 : (R -> HProp) -> R) (hphi : forall t, char_fn Q1 t = char_fn Q2 t)
      (l : list (R * R)) (w b : R)
    : char_cosine_sum Q1 l w b = char_cosine_sum Q2 l w b.
  Proof.
    induction l as [|[a k] l IH]; cbn.
    - reflexivity.
    - unfold char_cos. rewrite hphi, IH. reflexivity.
  Qed.

  (** Two laws with the same characteristic function give every
      polynomial in [cos (ω x + β)] the same expectation. *)
  Theorem char_fn_eq_polyfun_cos `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q1 Q2 : (R -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q1}
      `{IsProbabilityMeasure1 : !IsProbabilityMeasure Q2}
      (hphi : forall t, char_fn Q1 t = char_fn Q2 t) (q : R -> R) (hq : IsPolyFun q) (w b : R)
    : expectation Q1 (fun x => q (cos (w * x + b)))
      = expectation Q2 (fun x => q (cos (w * x + b))).
  Proof.
    destruct (polyfun_cosine_sum q hq) as [l e].
    assert (ef : (fun x => q (cos (w * x + b))) = (fun x => cosine_sum l (w * x + b)))
      by (apply path_forall; intro x; exact (e _)).
    rewrite ef, !expectation_cosine_sum. 1: exact (char_cosine_sum_eq Q1 Q2 hphi l w b). all: exact _.
  Qed.

End Equal.

(** * 3. Examples *)

Section ExamplesE.

  Context (Q : (R -> HProp) -> R).

  Example char_cos_at `{lem : ExcludedMiddle} `{ua : Univalence} (k w b : R)
    : char_cos Q k w b
      = cos (k * b) * expectation Q (fun x => cos ((k * w) * x))
        - sin (k * b) * expectation Q (fun x => sin ((k * w) * x))
    := idpath.

  Example char_cosine_sum_one `{lem : ExcludedMiddle} `{ua : Univalence} (a k w b : R)
    : char_cosine_sum Q ((a, k) :: nil) w b = a * char_cos Q k w b + 0
    := idpath.

End ExamplesE.
