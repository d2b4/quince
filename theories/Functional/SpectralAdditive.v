(** The spectral operators of a self-adjoint operator on the empty set,
    the whole line and countable disjoint unions. For [T] self-adjoint
    with [0 ≤ T ≤ I] on a real Hilbert space, the forms [spec_form U]
    and operators [P(U) = spec_op U] of the Borel sets [U] satisfy
    [P(⊥) = 0] ([spec_op_bot]) and [P(⊤) = I] ([spec_op_top]), the
    latter from [spec_form ⊤ x y = ⟨x, y⟩] ([spec_form_top]), which is
    polarisation of the inner product since [q_v(⊤) = ‖v‖²]. For
    disjoint Borel sets [U n], the series [Σ ⟨P(U n) x, y⟩] converges
    to [⟨P(⋃ U n) x, y⟩] ([spec_op_sigma_additive]), as the difference
    of two finite measures; and [U ↦ spec_form U v v] is a finite
    measure ([isfinitemeasure_spec_form_diag]).

    Original. This is the step of van Neerven, Functional Analysis
    (arXiv 2112.11166v8), proof of Theorem 9.16, p. 319, read for this
    file: [P_{σ(T)} = I], and for every [x] the map
    [B ↦ (P_B x | x) = P_x(B)] is a finite measure on the Borel sets.
    The differences: a real Hilbert space, [0 ≤ T ≤ I] and the Borel
    sets of [R] in place of a normal [T] and those of [σ(T)], so the
    whole space is [⊤ : R -> HProp] (the measures have full mass on
    [[0, 1]]); [P(⊥) = 0] and the countable additivity of
    [B ↦ ⟨P_B x, y⟩] for [x ≠ y] are stated besides, the latter for
    each pair of vectors and not in the operator norm. That each
    [P(U)] is a projection is not proved here.

    Contents:
    1. The empty set and the whole line
    2. Countable additivity
    3. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Hilbert.
From Quince.Topology Require Import Parallelogram.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import LimitAlgebra.
From Quince.Measure Require Import SigmaAlgebra.
From Quince.Measure Require Import FiniteMeasure.
From Quince.Measure Require Import Borel.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import PositiveOperator.
From Quince.Functional Require Import RampRep.
From Quince.Functional Require Import SpectralMass.
From Quince.Functional Require Import SpectralForm.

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

  Local Notation mass := (spec_mass ip T sT h0 h1).
  Local Notation form := (spec_form ip T sT h0 h1).
  Local Notation P := (spec_op ip T sT h0 h1).

  (** Two vectors with the same inner products are equal. *)
  Local Lemma vec_eq_of_inner (a b : V) (h : forall y, ip a y = ip b y) : a = b.
  Proof.
    apply (group_eq_of_op_inv (op := plus)). apply (inner_self_zero ip).
    rewrite (inner_plus_l ip), (inner_neg_l ip), (h (a - b)). cring_paths.
  Qed.

  (** * 1. The empty set and the whole line *)

  Lemma spec_form_bot (x y : V) : form ⊥ x y = 0.
  Proof.
    unfold spec_form. rewrite !measure_bot. cfield_paths.
    intros e. pose proof (Rle_of_eq _ _ e). linarith.
  Qed.

  (** Polarisation: [(‖x + y‖² − ‖x − y‖²) / 4 = ⟨x, y⟩]. *)
  Theorem spec_form_top (x y : V) : form ⊤ x y = ip x y.
  Proof.
    unfold spec_form. rewrite !(spec_mass_top ip T sT h0 h1). inner_expand ip.
    rewrite (inner_sym ip y x). cfield_paths.
    intros e. pose proof (Rle_of_eq _ _ e). linarith.
  Qed.

  Theorem spec_op_bot (x : V) : P ⊥ (measurable_bot (X := R)) x = 0.
  Proof.
    apply vec_eq_of_inner. intros y. rewrite spec_op_spec, spec_form_bot.
    exact (inner_zero_l ip y)^.
  Qed.

  Theorem spec_op_top (x : V) : P ⊤ (measurable_top (X := R)) x = x.
  Proof. apply vec_eq_of_inner. intros y. rewrite spec_op_spec. exact (spec_form_top x y). Qed.

  (** * 2. Countable additivity *)

  Theorem spec_form_sigma_additive (U : nat -> R -> HProp) (mU : forall n, measurable_R (U n))
      (dU : Disjoint U) (x y : V)
    : Un_cv (sum_f_R0 (fun n => form (U n) x y)) (form (sup U) x y).
  Proof.
    pose proof (measure_sigma_additive (mu := mass (x + y)) U mU dU) as a.
    pose proof (measure_sigma_additive (mu := mass (x - y)) U mU dU) as b.
    pose proof (CV_scal (/ 4) _ _ (CV_minus _ _ _ _ a b)) as c.
    assert (e : form (sup U) x y = / 4 * (mass (x + y) (sup U) - mass (x - y) (sup U)))
      by (unfold spec_form; cring_paths).
    rewrite e. refine (Un_cv_ext _ _ _ (fun N => _) c). cbn beta.
    rewrite <- minus_sum, <- sum_f_R0_scal. apply sum_eq. intros i _.
    unfold spec_form. cring_paths.
  Qed.

  (** [B ↦ ⟨P(B) x, y⟩] is countably additive on disjoint Borel sets. *)
  Theorem spec_op_sigma_additive (U : nat -> R -> HProp) (mU : forall n, measurable_R (U n))
      (dU : Disjoint U) (x y : V)
    : Un_cv (sum_f_R0 (fun n => ip (P (U n) (mU n) x) y))
        (ip (P (sup U) (measurable_sup U mU) x) y).
  Proof.
    rewrite spec_op_spec.
    exact (Un_cv_ext _ _ _ (fun N => sum_eq _ _ N (fun i _ => (spec_op_spec ip T sT h0 h1 (U i) (mU i) x y)^))
             (spec_form_sigma_additive U mU dU x y)).
  Qed.

  (** On the diagonal, [B ↦ ⟨P(B) v, v⟩] is a finite measure. *)
  #[export] Instance isfinitemeasure_spec_form_diag (v : V)
    : IsFiniteMeasure (fun U => form U v v).
  Proof.
    split.
    - intros U mU. rewrite (spec_form_diag ip T sT h0 h1 U mU).
      exact (spec_mass_nonneg ip T sT h0 h1 v U mU).
    - exact (spec_form_bot v v).
    - exact (fun U mU dU => spec_form_sigma_additive U mU dU v v).
  Qed.

End Spectral.

(** * 3. Examples *)

Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip (fun w => w - T w)).

  (** The diagonal measure has total mass [‖v‖²]. *)
  Example spec_form_top_diag (v : V) : spec_form ip T sT h0 h1 ⊤ v v = ip v v.
  Proof. exact (spec_form_top ip T sT h0 h1 v v). Qed.

  (** [P(⊥) + P(⊤) = I]: the two sets are disjoint and cover the line. *)
  Example spec_op_bot_top (x : V)
    : spec_op ip T sT h0 h1 ⊥ (measurable_bot (X := R)) x
      + spec_op ip T sT h0 h1 ⊤ (measurable_top (X := R)) x = x.
  Proof.
    rewrite (spec_op_bot ip T sT h0 h1), (spec_op_top ip T sT h0 h1).
    exact (monoid_unit_l x).
  Qed.

End Examples.
