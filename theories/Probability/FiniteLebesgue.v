(** A finite probability space as a probability measure, and the
    agreement of the two expectations. Sums over a finite type of finite
    measures are finite measures, by induction along an enumeration, and
    sums of integrable functions are integrable with the sum of the
    integrals, by Measure/IntegralLinear's sums over [Fin n] along an
    enumeration; the statements over a finite type hold at any
    enumeration, and are propositions, so the merely given one serves.
    The mass function of a finite probability space gives the measure
    [fin_prob] on the discrete σ-algebra, the weighted sum of the Dirac
    measures at the outcomes; its value on an event is the event's
    probability. Every function on the outcomes is the sum of its values
    times the indicators of the outcomes, so its expectation as a
    Lebesgue integral is the finite-space expectation [expect].

    Original; Durrett, *Probability: Theory and Examples*, section 1.6
    (expectation on a discrete space), for the statement.

    Contents:
    1. Finite sums of measures and of integrals
    2. A finite probability space as a probability measure
    3. The two expectations agree

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations
  HPropLattice CRingTactic.
From Quince.Reals Require Import Axioms Derived Abs.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel FiniteMeasure ExtendedReal
  ExtendedSeries Measure MeasurableReal Integrable IntegralLinear IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure FiniteSpace Expectation
  LebesgueExpectation.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Finite sums of measures and of integrals *)

Definition issig_isfinitemeasure `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Measurable X} (mu : (X -> HProp) -> R)
  : _ <~> IsFiniteMeasure mu := ltac:(issig).

Global Instance ishprop_isfinitemeasure `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} `{Measurable X}
  (mu : (X -> HProp) -> R)
  : IsHProp (IsFiniteMeasure mu)
  := istrunc_equiv_istrunc _ (issig_isfinitemeasure mu).

Section FiniteSums.

  Context {X : Type} `{IsSigmaAlgebra X}.

  Lemma isfinitemeasure_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (m : Fin n -> (X -> HProp) -> R)
    (hm : forall k, IsFiniteMeasure (m k))
    : IsFiniteMeasure (fun U => sum_fin n (fun k => m k U)).
  Proof.
    induction n as [| n IH].
    - exact isfinitemeasure_zero.
    - pose proof (IH (fun k => m (inl k)) (fun k => hm (inl k))). pose proof (hm (inr tt)).
      exact (isfinitemeasure_plus _ _).
  Qed.

  Lemma isfinitemeasure_fsum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{Funext} {I : Type} `{Finite I} (m : I -> (X -> HProp) -> R)
    (hm : forall i, IsFiniteMeasure (m i))
    : IsFiniteMeasure (fun U => fsum (fun i => m i U)).
  Proof.
    pose proof (merely_equiv_fin I) as e. strip_truncations.
    refine (transport (fun mu => IsFiniteMeasure mu)
              (path_forall _ _ (fun U => (fsum_enum _ e (fun i => m i U))^)) _).
    exact (isfinitemeasure_sum_fin _ (fun k => m (e^-1 k)) (fun k => hm _)).
  Qed.

  Context (mu : (X -> HProp) -> ennreal).

  Lemma integrable_fsum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {I : Type} `{Finite I} (h : I -> X -> R)
    (hi : forall i, IsIntegrable mu (h i))
    : IsIntegrable mu (fun x => fsum (fun i => h i x)).
  Proof.
    pose proof (merely_equiv_fin I) as e.
    split.
    - intros V mV. revert e. apply Trunc_rec. intros e.
      rewrite (path_forall _ _ (fun x => fsum_enum _ e (fun i => h i x))).
      pose proof (integrable_sum_fin mu _ (fun k => h (e^-1 k)) (fun k => hi _)) as hs.
      exact (measurable_preimage (f := fun x => sum_fin _ (fun k => h (e^-1 k) x)) V mV).
    - revert e. apply Trunc_rec. intros e.
      pose proof (integrable_sum_fin mu _ (fun k => h (e^-1 k)) (fun k => hi _)) as hs.
      rewrite (path_forall (fun x => of_real (Rabs (fsum (fun i => h i x)))) _
                 (fun x => ap (fun t => of_real (Rabs t)) (fsum_enum _ e (fun i => h i x)))).
      unfold sum_along. exact (integrable_finite _).
  Qed.

  Theorem integral_fsum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {I : Type} `{Finite I} (h : I -> X -> R)
    (hi : forall i, IsIntegrable mu (h i))
    : integral mu (fun x => fsum (fun i => h i x)) = fsum (fun i => integral mu (h i)).
  Proof.
    pose proof (merely_equiv_fin I) as e. strip_truncations.
    rewrite (fsum_enum _ e (fun i => integral mu (h i))).
    refine (ap (integral mu) (path_forall _ _ (fun x => fsum_enum _ e (fun i => h i x))) @ _).
    exact (integral_sum_fin mu _ (fun k => h (e^-1 k)) (fun k => hi _)).
  Qed.

End FiniteSums.

(** * 2. A finite probability space as a probability measure *)

Section FiniteSpace.

  #[local] Instance measurable_outcome `{ua : Univalence}
      (S : FinProbSpace) : Measurable (fp_outcome S)
    := measurable_discrete (fp_outcome S).
  #[local] Instance issigmaalgebra_outcome `{ua : Univalence}
      (S : FinProbSpace) : IsSigmaAlgebra (fp_outcome S)
    := issigmaalgebra_discrete (fp_outcome S).
  #[local] Instance measurable_outcome_map `{lem : ExcludedMiddle} `{ua : Univalence}
      (S : FinProbSpace) (f : fp_outcome S -> R) : IsMeasurableMap f
    := measurable_from_discrete (fp_outcome S) f.

  Definition fin_prob `{lem : ExcludedMiddle} `{ua : Univalence}
      (S : FinProbSpace) (U : fp_outcome S -> HProp) : R
    := fsum (fun w => fp_mass S w * dirac w U).

  Example fin_prob_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (S : FinProbSpace) (U : fp_outcome S -> HProp)
    : fin_prob S U = fsum (fun w => fp_mass S w * dirac w U) := idpath.

  Global Instance isprobabilitymeasure_fin_prob `{lem : ExcludedMiddle} `{ua : Univalence}
      (S : FinProbSpace) : IsProbabilityMeasure (fin_prob S).
  Proof.
    snapply Build_IsProbabilityMeasure.
    - refine (isfinitemeasure_fsum (fun w U => fp_mass S w * dirac w U) (fun w => _)).
      exact (isfinitemeasure_scal _ (fp_mass_nonneg S w) (dirac w)).
    - refine (_ @ fp_mass_sum S). apply fsum_ext. intros w.
      rewrite (dirac_in w ⊤ tt). cring_paths.
  Qed.

  (** On an event, [fin_prob] is the event's probability. *)
  Theorem fin_prob_event `{lem : ExcludedMiddle} `{ua : Univalence} (S : FinProbSpace) (E : event S)
    : fin_prob S (fun w => Build_HProp (E w = true)) = prob S E.
  Proof.
    apply fsum_ext. intros w.
    pose (b := E w). assert (p : E w = b) by reflexivity. clearbody b. destruct b.
    - rewrite (dirac_in w _ p), p. cring_paths.
    - rewrite (dirac_out w _ (fun q => false_ne_true (p^ @ q))), p. cring_paths.
  Qed.

  (** * 3. The two expectations agree *)

  Definition single `{ua : Univalence} (S : FinProbSpace) (w : fp_outcome S) : fp_outcome S -> HProp
    := fun x => Build_HProp (x = w).

  Example single_at `{ua : Univalence}
      (S : FinProbSpace) (w x : fp_outcome S) : single S w x = Build_HProp (x = w) := idpath.

  Lemma fin_prob_single `{lem : ExcludedMiddle} `{ua : Univalence}
      (S : FinProbSpace) (w : fp_outcome S) : fin_prob S (single S w) = fp_mass S w.
  Proof.
    unfold fin_prob. rewrite (fsum_single _ w).
    - rewrite (dirac_in w (single S w) idpath). cring_paths.
    - intros x nx. rewrite (dirac_out x (single S w) nx). cring_paths.
  Qed.

  Lemma sum_single `{lem : ExcludedMiddle} `{ua : Univalence}
      (S : FinProbSpace) (f : fp_outcome S -> R) (x : fp_outcome S)
    : f x = fsum (fun w => f w * rind (single S w) x).
  Proof.
    symmetry. rewrite (fsum_single _ x).
    - rewrite (rind_in (single S x) x idpath). cring_paths.
    - intros w nw. rewrite (rind_out (single S w) x (fun p => nw p^)). cring_paths.
  Qed.

  Lemma integrable_single_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      (S : FinProbSpace) (f : fp_outcome S -> R) (w : fp_outcome S)
    : IsIntegrable (pmeasure (fin_prob S)) (fun x => f w * rind (single S w) x).
  Proof.
    pose proof (integrable_prind (fin_prob S) (single S w) tt). exact (integrable_scal _ _ _).
  Qed.

  Global Instance integrable_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      (S : FinProbSpace) (f : fp_outcome S -> R) : IsIntegrable (pmeasure (fin_prob S)) f.
  Proof.
    refine (transport (IsIntegrable (pmeasure (fin_prob S)))
              (path_forall _ _ (fun x => (sum_single S f x)^)) _).
    exact (integrable_fsum _ (fun w x => f w * rind (single S w) x)
             (integrable_single_scal S f)).
  Qed.

  Theorem expectation_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      (S : FinProbSpace) (f : fp_outcome S -> R) : expectation (fin_prob S) f = expect S f.
  Proof.
    refine (ap (expectation (fin_prob S)) (path_forall f _ (sum_single S f)) @ _).
    refine (integral_fsum (pmeasure (fin_prob S)) (fun w x => f w * rind (single S w) x)
              (integrable_single_scal S f) @ _).
    apply fsum_ext. intros w.
    refine (expectation_scal (fin_prob S) (f w) (rind (single S w)) @ _).
    rewrite (expectation_rind (fin_prob S) (single S w) tt), (fin_prob_single S). reflexivity.
  Qed.

End FiniteSpace.
