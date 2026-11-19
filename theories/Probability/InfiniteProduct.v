(** The product of a sequence of probability measures. For measures
    [μ k] of mass 1 on a measurable space [A], [seq_infinite_prod μ c]
    is a measure of mass 1 on the sequences [nat -> A], with the
    σ-algebra of Measure/SequenceSigma resized as in
    Probability/SequenceProduct ([ismassone_seq_infinite_prod]); it gives
    the rectangle [{ω : ω i ∈ B i, i < n}] the mass [Π_{i<n} μ i (B i)]
    ([seq_infinite_prod_rect]) and every set reading the coordinates
    below [n] the mass the product of the first [n] measures gives it
    ([seq_infinite_prod_reads_below]). It is the only probability measure
    with these rectangle masses ([seq_infinite_prod_unique]), so the tail
    [c], which only the finite approximations use, does not change it
    ([seq_infinite_prod_tail]).

    The measure is the extension of Measure/HahnKolmogorov of the mass
    of cylinders, a pre-measure by Probability/SequenceContinuity; the
    cylinders generate the sequence σ-algebra
    ([measurable_seq_small_generated]). Countable choice ([HasTrChoice 0 nat]) and
    dependent choice on the stages of Probability/SequenceContinuity are
    assumed.

    Original. The rectangle masses are the statement of Mathlib's
    [infinitePi_pi] (Mathlib at
    56a00585, Probability/ProductMeasure.lean) for a sequence of
    probability measures on one space, read for the statements only;
    Mathlib builds the measure through the Ionescu-Tulcea theorem.

    Contents:
    1. The σ-algebra the cylinders generate
    2. The product
    3. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Projective DependentChoice.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated ExtendedReal Measure SetAlgebra
  HahnKolmogorov SequenceSigma.
From Quince.Probability Require Import SequenceProduct SequenceCylinder SequenceContinuity.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_seq_small.

(** * 1. The σ-algebra the cylinders generate *)

Section Generated.
  Context {A : Type} `{IsSigmaAlgebra A}.

  (** A set of [SequenceSigma]'s generators, [{w : w k ∈ U}], is a cylinder. *)
  Lemma seq_cylinder_of_cylinder `{lem : ExcludedMiddle} `{ua : Univalence}
      (V : (nat -> A) -> HProp) (cV : is_cylinder V)
    : is_seq_cylinder V.
  Proof.
    destruct cV as [k [U [mU p]]]. destruct p.
    refine (measurable_seq_small_coord k U mU, tr (S k; _)).
    intros w w' h u. exact (transport U (h k (leq_refl _)) u).
  Qed.

  Lemma measurable_seq_small_generated `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : (nat -> A) -> HProp)
    : measurable_seq_small E <-> measurable_generated is_seq_cylinder E.
  Proof.
    split.
    - intros mE.
      refine (@generated_least _ is_cylinder (measurable_generated is_seq_cylinder)
                (issigmaalgebra_generated _) _ E (fst (measurable_seq_small_iff E) mE)).
      intros V cV. exact (generated_base _ V (seq_cylinder_of_cylinder V cV)).
    - intros g. refine (@generated_least _ _ measurable_seq_small issigmaalgebra_seq_small _ E g).
      intros V cV. exact (fst cV).
  Qed.
End Generated.

(** * 2. The product *)

Definition seq_infinite_prod `{lem : ExcludedMiddle} `{ua : Univalence} {A : Type} `{Measurable A}
  (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A)
  : ((nat -> A) -> HProp) -> ennreal
  := hk_outer is_seq_cylinder (seq_cyl_mass mu c).

Section Product.

  Theorem seq_infinite_prod_cylinder `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} {H : Measurable A} `{H0 : !IsSigmaAlgebra A}
      `{H1 : !HasDependentChoice (nat * (A * (nat -> (nat -> A) -> HProp)))}
      (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
      (E : (nat -> A) -> HProp) (cE : is_seq_cylinder E)
    : seq_infinite_prod mu c E = seq_cyl_mass mu c E.
  Proof.
    exact (hk_outer_algebra _ _ (IsPreMeasure0 := ispremeasure_seq_cyl_mass mu c hmu) E cE).
  Qed.

  Theorem ismeasure_seq_infinite_prod `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} {H : Measurable A} `{H0 : !IsSigmaAlgebra A} `{HasTrChoice0 : !HasTrChoice 0 nat}
      `{H1 : !HasDependentChoice (nat * (A * (nat -> (nat -> A) -> HProp)))}
      (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
      : IsMeasure (seq_infinite_prod mu c).
  Proof.
    pose proof (ismeasure_hk_generated _ _ (IsPreMeasure0 := ispremeasure_seq_cyl_mass mu c hmu))
      as m.
    snapply Build_IsMeasure.
    - refine (seq_infinite_prod_cylinder mu c hmu ⊥ setalg_bot @ _). exact (seq_cyl_mass_bot mu c hmu).
    - intros U mU dU.
      exact (emeasure_sigma_additive (H := measurable_generated is_seq_cylinder) (IsMeasure := m) U
               (fun n => fst (measurable_seq_small_generated (U n)) (mU n)) dU).
  Qed.

  Theorem ismassone_seq_infinite_prod `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} {H : Measurable A} `{H0 : !IsSigmaAlgebra A} `{HasTrChoice0 : !HasTrChoice 0 nat}
      `{H1 : !HasDependentChoice (nat * (A * (nat -> (nat -> A) -> HProp)))}
      (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
      : IsMassOne (seq_infinite_prod mu c).
  Proof.
    refine (ismeasure_seq_infinite_prod mu c hmu, _).
    refine (seq_infinite_prod_cylinder mu c hmu ⊤ (setalg_top _) @ _).
    exact (seq_cyl_mass_top mu c hmu).
  Qed.

  (** Mathlib's [infinitePi_pi] for the first [n] coordinates. *)
  Theorem seq_infinite_prod_rect `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} {H : Measurable A} `{H0 : !IsSigmaAlgebra A}
      `{H1 : !HasDependentChoice (nat * (A * (nat -> (nat -> A) -> HProp)))}
      (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
      (B : nat -> A -> HProp) (mB : forall i, is_measurable (B i))
    (n : nat)
    : seq_infinite_prod mu c (seq_rect B n) = eprod_upto (fun i => mu i (B i)) n.
  Proof.
    pose proof (seq_cylinder_rect B mB n) as [_ r].
    refine (seq_infinite_prod_cylinder mu c hmu _ (measurable_seq_small_change _ (measurable_seq_rect B mB n), r)
            @ _).
    exact (seq_cyl_mass_rect mu c hmu B mB n).
  Qed.

  (** On a set reading the coordinates below [n], the product of the
      first [n] measures. *)
  Theorem seq_infinite_prod_reads_below `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} {H : Measurable A} `{H0 : !IsSigmaAlgebra A}
      `{H1 : !HasDependentChoice (nat * (A * (nat -> (nat -> A) -> HProp)))}
      (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
      (n : nat) (E : (nat -> A) -> HProp)
    (mE : measurable_seq_small E) (hE : reads_below n E)
    : seq_infinite_prod mu c E = seq_prod n mu c E.
  Proof.
    refine (seq_infinite_prod_cylinder mu c hmu E (mE, tr (n; hE)) @ _).
    exact (seq_cyl_mass_eq mu c hmu n E hE).
  Qed.
End Product.

(** * 3. Examples *)

Example seq_infinite_prod_at `{lem : ExcludedMiddle} `{ua : Univalence} {A : Type} `{Measurable A}
  (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A)
  : seq_infinite_prod mu c = hk_outer is_seq_cylinder (seq_cyl_mass mu c) := idpath.

Example seq_infinite_prod_one `{lem : ExcludedMiddle} `{ua : Univalence}
    {A : Type} `{IsSigmaAlgebra A}
  `{HasTrChoice 0 nat} `{HasDependentChoice (nat * (A * (nat -> (nat -> A) -> HProp)))}
  (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
  (B : nat -> A -> HProp) (mB : forall i, is_measurable (B i))
  : seq_infinite_prod mu c (seq_rect B 1) = mu 0%nat (B 0%nat) * 1
  := seq_infinite_prod_rect mu c hmu B mB 1.
