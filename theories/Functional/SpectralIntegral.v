(** The continuous calculus of a self-adjoint operator as an integral
    against its spectral measures. For [T] self-adjoint with
    [0 ≤ T ≤ I] on a real Hilbert space and [f] continuous on
    [[0, 1]], [⟨f(T) v, v⟩ = ∫ f ∘ clamp dq_v] for the measure
    [q_v = spec_mass v] ([spec_mass_integral]), from the Riesz–Markov
    representation and the scaling of the integral in the measure.
    With [spec_integral f x y], the polarised integral
    [(∫ f ∘ clamp dq_{x+y} − ∫ f ∘ clamp dq_{x−y}) / 4], this is
    [⟨f(T) x, y⟩ = spec_integral f x y] ([cfc_spec_integral]), and for
    [f(λ) = λ], [⟨T x, y⟩ = ∫ λ dP_{x,y}] ([spec_integral_id]). The
    measures have full mass on [[0, 1]], where [f ∘ clamp 0 1 = f], so
    the clamp only makes the integrand defined and bounded off it.

    Original. This is the existence half of van Neerven, Functional
    Analysis (arXiv 2112.11166v8), Theorem 9.16 (p. 316), [T = ∫ λ dP],
    and (9.4) (p. 318) for continuous [f], both read for this file. The
    differences: a real Hilbert space, [0 ≤ T ≤ I] and the Borel sets
    of [R] in place of a normal [T] and those of [σ(T)]; the integral
    against [P_{x,y}] is written through the two positive measures
    [q_{x±y}], since there are no signed measures here; the identity is
    stated weakly, for each pair [x], [y], and for continuous [f] only,
    not for bounded Borel [f]. The uniqueness of the projection-valued
    measure (Proposition 9.14) is not proved here.

    Contents:
    1. The diagonal
    2. The integral against [P_{x,y}]
    3. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Hilbert.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import ExtremeValue.
From Quince.Analysis Require Import SubstitutionOn.
From Quince.Measure Require Import ExtendedReal.
From Quince.Measure Require Import ExtendedSeries.
From Quince.Measure Require Import ExtendedArith.
From Quince.Measure Require Import MeasurableReal.
From Quince.Measure Require Import Integrable.
From Quince.Measure Require Import Borel.
From Quince.Probability Require Import ProbabilityMeasure.
From Quince.Probability Require Import LebesgueExpectation.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import PositiveOperator.
From Quince.Functional Require Import ContinuousCalculus.
From Quince.Functional Require Import ContinuousCalculusMult.
From Quince.Functional Require Import PositiveFunctional.
From Quince.Functional Require Import RieszMarkov.
From Quince.Functional Require Import SpectralMeasure.
From Quince.Functional Require Import SpectralMass.
From Quince.Functional Require Import SpectralMult.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Spectral.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip (fun w => w - T w)).

  Context `{HasTrChoice 0 nat}.

  Local Notation fT := (cfc ip T sT h0 h1).
  Local Notation Q := (spec_fun ip T sT h0 h1).
  Local Notation mass := (spec_mass ip T sT h0 h1).

  (** * 1. The diagonal *)

  (** [⟨f(T) v, v⟩ = ∫ f ∘ clamp dq_v]: for [v ≠ 0], [q_v] is [‖v‖²]
      times the Riesz–Markov measure of [f ↦ ⟨f(T) v, v⟩ / ‖v‖²]; for
      [v = 0] both sides are [0], the zero measure written as [0] times
      a Dirac measure. *)
  Theorem spec_mass_integral (v : V) (f : R -> R) (hf : continuous_on f 0 1)
    : ip (fT f hf v) v = integral (fun U => of_real (mass v U)) (fun z => f (clamp 0 1 z)).
  Proof.
    pose proof (iscontinuous_of_pt _ (continuity_pt_clamped f 0 1 ltac:(linarith) hf)) as cg.
    pose proof (borel_continuous_R (fun z => f (clamp 0 1 z))) as mg.
    rewrite <- (spec_fun_eq ip T sT h0 h1 v f hf).
    unfold spec_mass. destruct (LEM (ip v v = 0) _) as [z | n].
    - pose (c := (0; Rle_refl 0) : nonneg_real).
      assert (p : (fun _ : R -> HProp => of_real 0) = (fun U => inl c * of_real (dirac (0 : R) U))).
      { apply path_forall. intros U. rewrite <- (of_real_scale c). apply ap. cbn. cring_paths. }
      rewrite p, (integral_measure_scale (fun U => of_real (dirac (0 : R) U)) c) by exact mg.
      rewrite (spec_fun_eq ip T sT h0 h1 v f hf), (inner_self_zero ip v z), (inner_zero_r ip).
      cbn. cring_paths.
    - pose (c := (ip v v; inner_self_nonneg ip v) : nonneg_real).
      pose (i := isunitpositive_spec_scaled ip T sT h0 h1 v n).
      assert (p : (fun U => of_real (ip v v * rm_measure (fun g => / ip v v * Q v g) U))
                  = (fun U => inl c * of_real (rm_measure (fun g => / ip v v * Q v g) U))).
      { apply path_forall. intros U. exact (of_real_scale c _). }
      rewrite p, (integral_measure_scale (fun U => of_real (rm_measure (fun g => / ip v v * Q v g) U)) c)
        by exact mg.
      change (Q v f = ip v v * expectation (rm_measure (fun g => / ip v v * Q v g))
                                 (fun z => f (clamp 0 1 z))).
      rewrite <- (riesz_markov_unit _ f hf). cfield_paths. exact n.
  Qed.

  (** * 2. The integral against [P_{x,y}] *)

  (** [∫ f dP_{x,y} = (∫ f dq_{x+y} − ∫ f dq_{x−y}) / 4], for [f]
      read through [clamp 0 1]. *)
  Definition spec_integral (f : R -> R) (x y : V) : R
    := (integral (fun U => of_real (mass (x + y) U)) (fun z => f (clamp 0 1 z))
        - integral (fun U => of_real (mass (x - y) U)) (fun z => f (clamp 0 1 z))) / 4.

  (** [⟨f(T) x, y⟩ = ∫ f dP_{x,y}] for [f] continuous on [[0, 1]]. *)
  Theorem cfc_spec_integral (f : R -> R) (hf : continuous_on f 0 1) (x y : V)
    : ip (fT f hf x) y = spec_integral f x y.
  Proof.
    rewrite (cfc_polar ip T sT h0 h1 f hf x y), !(spec_fun_eq ip T sT h0 h1 _ f hf).
    unfold spec_integral. rewrite !(spec_mass_integral _ f hf). reflexivity.
  Qed.

  (** [T = ∫ λ dP]: [⟨T x, y⟩ = ∫ λ dP_{x,y}(λ)]. *)
  Corollary spec_integral_id (x y : V) : ip (T x) y = spec_integral (fun z => z) x y.
  Proof.
    pose proof (fun z (_ : 0 ≤ z) (_ : z ≤ 1) => continuity_pt_id z) as hid.
    rewrite <- (cfc_id ip T sT h0 h1 hid x). exact (cfc_spec_integral _ hid x y).
  Qed.

End Spectral.

(** * 3. Examples *)

Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip (fun w => w - T w)).

  (** The constant [1] integrates to [⟨x, y⟩]. *)
  Example spec_integral_one (x y : V) : spec_integral ip T sT h0 h1 (fun _ => 1) x y = ip x y.
  Proof.
    rewrite <- (cfc_spec_integral ip T sT h0 h1 _ (continuous_on_const 1 0 1)).
    rewrite (cfc_const ip T sT h0 h1), (inner_scalar_l ip). cring_paths.
  Qed.

  (** [⟨T v, v⟩ = ∫ λ dq_v(λ)]. *)
  Example spec_mass_mean (v : V)
    : ip (T v) v = integral (fun U => of_real (spec_mass ip T sT h0 h1 v U)) (fun z => clamp 0 1 z).
  Proof.
    pose proof (fun z (_ : 0 ≤ z) (_ : z ≤ 1) => continuity_pt_id z) as hid.
    rewrite <- (cfc_id ip T sT h0 h1 hid v). exact (spec_mass_integral ip T sT h0 h1 v _ hid).
  Qed.

End Examples.
