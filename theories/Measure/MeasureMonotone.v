(** Finite additivity and monotonicity of finite measures, and the
    inclusion-exclusion law for two subsets. A finite measure is a
    measure valued in [[0, ∞]] through [of_real] (Measure), and
    [of_real] reflects the order and equality of non-negative reals, so
    finite additivity, monotonicity and subadditivity on binary unions
    are those of measures valued in [[0, ∞]], and so, under Univalence
    and [ExcludedMiddle], is the split of a measurable subset [V] along
    any measurable [U] into [V ⊓ U] and the difference
    [V ⊓ complement U]. From the split, the measure of a difference is
    the difference of the measures, and [mu (U ⊔ V) + mu (U ⊓ V)] is
    [mu U + mu V].

    Original; Folland, *Real Analysis*, section 1.3 and theorem 1.8 (a)
    to (c), for the statements.

    Contents:
    1. Finite additivity
    2. Splitting along a measurable subset
    3. Monotonicity and differences
    4. Unions and intersections

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Lattice HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra FiniteMeasure ExtendedSeries
  Measure.

Local Open Scope hierarchy_scope.

Section Monotone.

  (** * 1. Finite additivity *)

  Theorem measure_join `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> R)
      `{IsFiniteMeasure0 : !IsFiniteMeasure mu} (U V : X -> HProp) (mU : is_measurable U)
    (mV : is_measurable V) (d : forall x, U x -> V x -> Empty)
    : mu (U ⊔ V) = mu U + mu V.
  Proof.
    refine (of_real_inj _ _ (measure_nonneg _ (measurable_join _ _ mU mV))
              (Rplus_le_0_compat _ _ (measure_nonneg _ mU) (measure_nonneg _ mV)) _).
    refine (emeasure_join (fun W => of_real (mu W)) U V mU mV d @ _).
    exact (of_real_plus _ _ (measure_nonneg _ mU) (measure_nonneg _ mV))^.
  Qed.


  (** * 2. Splitting along a measurable subset *)

  Lemma measure_split `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> R)
      `{IsFiniteMeasure0 : !IsFiniteMeasure mu}
      (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    : mu V = mu (V ⊓ U) + mu (V ⊓ complement U).
  Proof.
    pose proof (measurable_meet _ _ mV mU) as m1. pose proof (measurable_diff _ _ mV mU) as m2.
    refine (of_real_inj _ _ (measure_nonneg _ mV)
              (Rplus_le_0_compat _ _ (measure_nonneg _ m1) (measure_nonneg _ m2)) _).
    refine (emeasure_split (fun W => of_real (mu W)) V U mV mU @ _).
    exact (of_real_plus _ _ (measure_nonneg _ m1) (measure_nonneg _ m2))^.
  Qed.

  (** * 3. Monotonicity and differences *)

  Lemma measure_diff `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> R)
      `{IsFiniteMeasure0 : !IsFiniteMeasure mu}
      (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    (p : subset U V)
    : mu V = mu U + mu (V ⊓ complement U).
  Proof.
    refine (measure_split mu U V mU mV @ ap (fun w => w + _) _).
    apply (measure_ext mu).
    - intros x [_ u]. exact u.
    - intros x u. exact (p x u, u).
  Qed.

  Lemma measure_diff_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> R)
      `{IsFiniteMeasure0 : !IsFiniteMeasure mu}
      (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    (p : subset U V)
    : mu (V ⊓ complement U) = mu V - mu U.
  Proof. rewrite (measure_diff mu U V mU mV p). cring_paths. Qed.

  Theorem measure_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> R)
      `{IsFiniteMeasure0 : !IsFiniteMeasure mu}
      (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    (p : subset U V)
    : mu U ≤ mu V.
  Proof.
    exact (of_real_le_reflect _ _ (measure_nonneg _ mU) (measure_nonneg _ mV)
             (emeasure_mono (fun W => of_real (mu W)) U V mU mV p)).
  Qed.

  Corollary measure_le_top `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> R)
      `{IsFiniteMeasure0 : !IsFiniteMeasure mu}
      (U : X -> HProp) (mU : is_measurable U) : mu U ≤ mu ⊤.
  Proof. exact (measure_mono mu U ⊤ mU measurable_top (fun _ _ => tt)). Qed.

  (** * 4. Unions and intersections *)

  Theorem measure_join_meet `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> R)
      `{IsFiniteMeasure0 : !IsFiniteMeasure mu}
      (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    : mu (U ⊔ V) + mu (U ⊓ V) = mu U + mu V.
  Proof.
    assert (j : mu (U ⊔ V) = mu U + mu (V ⊓ complement U)).
    { refine (measure_ext mu _ _ _ _ @ (measure_join mu) U _ mU (measurable_diff _ _ mV mU) _).
      - intros x w. strip_truncations. destruct w as [u|v].
        + exact (tr (inl u)).
        + destruct (LEM (U x) _) as [u|nu].
          * exact (tr (inl u)).
          * exact (tr (inr (v, nu))).
      - intros x w. strip_truncations. destruct w as [u|[v _]].
        + exact (tr (inl u)).
        + exact (tr (inr v)).
      - intros x u [_ nu]. exact (nu u). }
    assert (m : mu (U ⊓ V) = mu (V ⊓ U)).
    { exact (ap mu (meet_comm U V)). }
    rewrite j, m, (measure_split mu U V mU mV). cring_paths.
  Qed.

  Corollary measure_join_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> R)
      `{IsFiniteMeasure0 : !IsFiniteMeasure mu}
      (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    : mu (U ⊔ V) ≤ mu U + mu V.
  Proof.
    refine (of_real_le_reflect _ _ (measure_nonneg _ (measurable_join _ _ mU mV))
              (Rplus_le_0_compat _ _ (measure_nonneg _ mU) (measure_nonneg _ mV)) _).
    rewrite (of_real_plus _ _ (measure_nonneg _ mU) (measure_nonneg _ mV)).
    exact (emeasure_join_le (fun W => of_real (mu W)) U V mU mV).
  Qed.

End Monotone.
