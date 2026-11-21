(** The spectral forms of a self-adjoint operator. For [T] self-adjoint
    with [0 ≤ T ≤ I] on a real Hilbert space and a Borel set [U],
    polarisation of the measures [q_v = spec_mass v] gives
    [spec_form U x y = (q_{x+y}(U) − q_{x−y}(U)) / 4]. The identities
    between nonnegative combinations of the [q_v] that bilinearity
    needs hold for the functionals [f ↦ ⟨f(T) v, v⟩], and so for the
    measures: [spec_form U] is a symmetric bilinear form
    ([isbilinear_spec_form], [spec_form_sym]) with [spec_form U v v =
    q_v(U)] ([spec_form_diag]), and [|spec_form U x y| ≤ ‖x‖ ‖y‖]
    ([isboundedform_spec_form]), from [0 ≤ q_v(U) ≤ ‖v‖²], the
    parallelogram law and [isboundedform_half]. The operator
    of the bounded form ([form_op]) is [spec_op U]: linear, self-adjoint,
    positive, with [‖spec_op U x‖ ≤ ‖x‖] and [⟨spec_op U x, y⟩ =
    spec_form U x y].

    Original. This is the first step of van Neerven, Functional
    Analysis (arXiv 2112.11166v8), proof of Theorem 9.16, pp. 317–318,
    read for this file: the measures [P_{x,y}] of (9.3), sesquilinear by
    the uniqueness in the Riesz representation theorem, with
    [‖P_{x,y}‖ ≤ ‖x‖ ‖y‖], and the operator of (9.4) for [f = 1_U]
    through Proposition 9.17. The differences: a real Hilbert space,
    [0 ≤ T ≤ I] and the calculus on [[0, 1]] in place of a normal [T]
    and [C(σ(T))]; [P_{x,y}] as a difference of two positive measures
    by polarisation, since Quince has no signed measures; and only the
    value [P_{x,y}(U)] on each Borel set, not the integral of a bounded
    Borel function. That [spec_op] is a projection-valued measure is
    not proved here.

    Contents:
    1. The form
    2. The bound
    3. The operator
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Algebra Require Import Bilinear.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Hilbert.
From Quince.Topology Require Import Parallelogram.
From Quince.Topology Require Import BilinearForm.
From Quince.Topology Require Import LaxMilgram.
From Quince.Measure Require Import SigmaAlgebra.
From Quince.Measure Require Import Borel.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import PositiveOperator.
From Quince.Functional Require Import ContinuousCalculus.
From Quince.Functional Require Import SpectralMeasure.
From Quince.Functional Require Import SpectralMass.
From Quince.Functional Require Import BoundedForm.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Spectral.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip (fun w => w - T w)).

  Local Notation nrm := (inner_norm ip).
  Local Notation fT := (cfc ip T sT h0 h1).
  Local Notation Q := (spec_fun ip T sT h0 h1).

  Context `{HasTrChoice 0 nat}.

  Local Notation mass := (spec_mass ip T sT h0 h1).

  (** * 1. The form *)

  Definition spec_form (U : R -> HProp) (x y : V) : R
    := (mass (x + y) U - mass (x - y) U) / 4.

  Context (U : R -> HProp) (mU : measurable_R U).

  Local Notation q v := (mass v U).

  Theorem spec_form_sym (x y : V) : spec_form U x y = spec_form U y x.
  Proof.
    unfold spec_form.
    rewrite (ap (fun w => q w) (abgroup_comm x y)).
    rewrite ((spec_mass_ext ip T sT h0 h1) (y - x) (x - y) (fun f hf => (spec_fun_swap ip T sT h0 h1) f hf x y) U mU).
    reflexivity.
  Qed.

  Lemma spec_form_plus_l (x x' y : V) : spec_form U (x + x') y = spec_form U x y + spec_form U x' y.
  Proof.
    pose proof ((spec_mass_combo3 ip T sT h0 h1) _ _ _ _ _ _ (fun f hf => (spec_fun_additive ip T sT h0 h1) f hf x x' y) U mU).
    unfold spec_form. linarith.
  Qed.

  Lemma spec_form_scalar_l (c : R) (x y : V) : spec_form U (scalar c x) y = c * spec_form U x y.
  Proof.
    assert (e : q (scalar c x + y) + c * q (x - y) = q (scalar c x - y) + c * q (x + y)).
    { destruct (Rle_lt_dec 0 c) as [c0 | c0].
      - exact ((spec_mass_combo ip T sT h0 h1) c c0 _ _ _ _ (fun f hf => (spec_fun_homogeneous ip T sT h0 h1) f hf c x y) U mU).
      - assert (c1 : 0 ≤ - c) by linarith.
        refine (_ ((spec_mass_combo ip T sT h0 h1) (- c) c1 (scalar c x - y) (x - y) (scalar c x + y) (x + y)
                     _ U mU)).
        + intros e. linarith.
        + intros f hf. pose proof ((spec_fun_homogeneous ip T sT h0 h1) f hf c x y). linarith. }
    unfold spec_form. linarith.
  Qed.

  Lemma isbilinear_spec_form : IsBilinear (R := R) (spec_form U).
  Proof.
    split.
    - exact spec_form_plus_l.
    - exact spec_form_scalar_l.
    - intros u v w. rewrite (spec_form_sym u (v + w)), (spec_form_sym u v), (spec_form_sym u w).
      exact (spec_form_plus_l v w u).
    - intros r u w. rewrite (spec_form_sym u (scalar r w)), (spec_form_sym u w).
      exact (spec_form_scalar_l r w u).
  Qed.

  (** On the diagonal the form is the measure of the vector. *)
  Theorem spec_form_diag (v : V) : spec_form U v v = q v.
  Proof.
    pose proof ((spec_mass_combo ip T sT h0 h1) 4 ltac:(linarith) (v + v) 0 0 v
                  (fun f hf => (spec_fun_double ip T sT h0 h1) f hf v) U mU).
    pose proof ((spec_mass_null ip T sT h0 h1) 0 (fun f hf => (spec_fun_zero ip T sT h0 h1) f hf) U mU).
    assert (z : q (v - v) = 0).
    { refine ((spec_mass_null ip T sT h0 h1) (v - v) _ U mU). intros f hf.
      rewrite ((spec_fun_plus ip T sT h0 h1) f hf), ((spec_fun_neg ip T sT h0 h1) f hf), ((spec_fun_cross_neg ip T sT h0 h1) f hf),
        ((spec_fun_cross_diag ip T sT h0 h1) f hf).
      cring_paths. }
    unfold spec_form. linarith.
  Qed.

  (** * 2. The bound *)

  Lemma spec_form_half (x y : V) : Rabs (spec_form U x y) ≤ (ip x x + ip y y) / 2.
  Proof.
    pose proof (parallelogram ip x y).
    pose proof ((spec_mass_nonneg ip T sT h0 h1) (x + y) U mU). pose proof ((spec_mass_nonneg ip T sT h0 h1) (x - y) U mU).
    pose proof ((spec_mass_le ip T sT h0 h1) (x + y) U mU). pose proof ((spec_mass_le ip T sT h0 h1) (x - y) U mU).
    unfold spec_form. apply Rabs_le; linarith.
  Qed.

  Lemma isboundedform_spec_form : IsBoundedForm ip (spec_form U) 1.
  Proof.
    pose proof isbilinear_spec_form. exact (isboundedform_half ip (spec_form U) spec_form_half).
  Qed.

  (** * 3. The operator *)

  (** The operator of the form: van Neerven's [P_U = 1_U(T)], (9.4). *)
  Definition spec_op : V -> V
    := let i := isbilinear_spec_form in form_op ip (spec_form U) 1 isboundedform_spec_form.

  Theorem spec_op_spec (x y : V) : ip (spec_op x) y = spec_form U x y.
  Proof.
    pose proof isbilinear_spec_form. exact (form_op_spec ip (spec_form U) 1 _ x y)^.
  Qed.

  Theorem spec_op_diag (v : V) : ip (spec_op v) v = q v.
  Proof. rewrite spec_op_spec. exact (spec_form_diag v). Qed.

  Lemma ismodulehom_spec_op : IsModuleHom (R := R) spec_op.
  Proof.
    pose proof isbilinear_spec_form. exact (ismodulehom_form_op ip (spec_form U) 1 _).
  Qed.

  Theorem spec_op_norm_le (x : V) : nrm (spec_op x) ≤ nrm x.
  Proof.
    pose proof isbilinear_spec_form.
    refine (Rle_rewrite_r (_ : 1 * nrm x = _) (form_op_norm_le ip (spec_form U) 1 _ x)).
    cring_paths.
  Qed.

  Lemma selfadjoint_spec_op : IsSelfAdjoint ip spec_op.
  Proof.
    pose proof isbilinear_spec_form.
    exact (selfadjoint_form_op ip (spec_form U) 1 _ spec_form_sym).
  Qed.

  Lemma positiveop_spec_op : IsPositiveOp ip spec_op.
  Proof.
    pose proof isbilinear_spec_form. refine (positiveop_form_op ip (spec_form U) 1 _ _).
    intros v. rewrite spec_form_diag. exact ((spec_mass_nonneg ip T sT h0 h1) v U mU).
  Qed.

End Spectral.

(** * 4. Examples *)


Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip (fun w => w - T w)).

  (** The form vanishes against [0]. *)
  Example spec_form_zero_r (U : R -> HProp) (mU : measurable_R U) (x : V)
    : spec_form ip T sT h0 h1 U x 0 = 0.
  Proof.
    pose proof (isbilinear_spec_form ip T sT h0 h1 U mU). exact (bilinear_zero_r _ x).
  Qed.

  (** On the whole line, [⟨P(⊤) v, v⟩ = ‖v‖²]. *)
  Example spec_op_top_diag (v : V)
    : ip (spec_op ip T sT h0 h1 ⊤ (measurable_top (X := R)) v) v = ip v v.
  Proof. rewrite spec_op_diag. exact ((spec_mass_top ip T sT h0 h1) v). Qed.

End Examples.
