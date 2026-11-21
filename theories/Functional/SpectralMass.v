(** The measure of a vector under a self-adjoint operator. For [T]
    self-adjoint with [0 ≤ T ≤ I] on a real Hilbert space and the
    continuous functional calculus [f(T)], [⟨f(T) v, v⟩] is a quadratic
    form in [v]: [Q(u + w) = Q u + Q w + 2 ⟨f(T) u, w⟩]
    ([spec_fun_plus]), so the identities behind polarisation hold
    ([spec_fun_additive], [spec_fun_homogeneous], [spec_fun_double],
    [spec_fun_swap]). Each vector [v] has a finite measure
    [spec_mass v] with full mass on [[0, 1]] representing
    [f ↦ ⟨f(T) v, v⟩] on ramps ([isramprep_spec_mass]): the zero
    measure when [‖v‖ = 0], else [‖v‖²] times the Riesz–Markov measure
    of [f ↦ ⟨f(T) v, v⟩ / ‖v‖²]. An identity between nonnegative
    combinations of the functionals passes to the measures on Borel
    sets through [ramprep_unique] ([spec_mass_ext], [spec_mass_null],
    [spec_mass_combo], [spec_mass_combo3]);
    [0 ≤ spec_mass v U ≤ ‖v‖²], and for a unit vector [spec_mass v] is
    [spectral_measure v] ([spec_mass_unit]).

    Original. This is the measure [P_x = P_{x,x}] of van Neerven,
    Functional Analysis (arXiv 2112.11166v8), proof of Theorem 9.16,
    (9.3) with [x = y] and the paragraph after it, p. 317, read for
    this file, for a vector of any length, with these differences: a
    real Hilbert space, [0 ≤ T ≤ I] and the calculus on [[0, 1]] in
    place of a normal [T] and [C(σ(T))].

    Contents:
    1. The quadratic form of [f(T)]
    2. The measure of a vector
    3. Examples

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
From Quince.Reals Require Import Ring.
From Quince.Reals Require Import Inequalities.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Hilbert.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import ExtremeValue.
From Quince.Measure Require Import FiniteMeasure.
From Quince.Measure Require Import Borel.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import PositiveOperator.
From Quince.Functional Require Import ContinuousCalculus.
From Quince.Functional Require Import ContinuousCalculusMult.
From Quince.Functional Require Import PositiveFunctional.
From Quince.Functional Require Import SpectralMeasure.
From Quince.Functional Require Import RampRep.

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

  (** * 1. The quadratic form of [f(T)] *)

  Section Quadratic.

    Context (f : R -> R) (hf : continuous_on f 0 1).

    Let A := fT f hf.

    #[local] Instance ismodulehom_A : IsModuleHom (R := R) A
      := ismodulehom_cfc ip T sT h0 h1 f hf.

    Let Qe (v : V) : Q v f = ip (A v) v := spec_fun_eq ip T sT h0 h1 v f hf.

    Lemma spec_fun_plus (u w : V) : Q (u + w) f = Q u f + Q w f + 2 * ip (A u) w.
    Proof.
      rewrite !Qe, (modulehom_plus A), (inner_plus_l ip), !(inner_plus_r ip).
      rewrite (cfc_selfadjoint ip T sT h0 h1 f hf w u), (inner_sym ip w (A u)).
      unfold A. cring_paths.
    Qed.

    Lemma spec_fun_neg (u : V) : Q (- u) f = Q u f.
    Proof.
      rewrite !Qe, (modulehom_neg A), (inner_neg_l ip), (inner_neg_r ip). cring_paths.
    Qed.

    Lemma spec_fun_cross_neg (u w : V) : ip (A u) (- w) = - ip (A u) w.
    Proof. exact (inner_neg_r ip _ _). Qed.

    Lemma spec_fun_cross_scalar (c : R) (u w : V) : ip (A (scalar c u)) w = c * ip (A u) w.
    Proof. rewrite (modulehom_scalar A), (inner_scalar_l ip). reflexivity. Qed.

    Lemma spec_fun_cross_plus (u u' w : V) : ip (A (u + u')) w = ip (A u) w + ip (A u') w.
    Proof. rewrite (modulehom_plus A). exact (inner_plus_l ip _ _ _). Qed.

    Lemma spec_fun_cross_diag (u : V) : ip (A u) u = Q u f.
    Proof. exact (Qe u)^. Qed.

    Lemma spec_fun_zero : Q 0 f = 0.
    Proof. rewrite Qe. exact (inner_zero_r ip _). Qed.

    (** The identities behind additivity and homogeneity of the form. *)
    Lemma spec_fun_additive (x x' y : V)
      : Q (x + x' + y) f + Q (x - y) f + Q (x' - y) f
        = Q (x + x' - y) f + Q (x + y) f + Q (x' + y) f.
    Proof.
      rewrite !spec_fun_plus, !spec_fun_neg, !spec_fun_cross_neg, !spec_fun_cross_plus.
      cring_paths.
    Qed.

    Lemma spec_fun_homogeneous (c : R) (x y : V)
      : Q (scalar c x + y) f + c * Q (x - y) f = Q (scalar c x - y) f + c * Q (x + y) f.
    Proof.
      rewrite !spec_fun_plus, !spec_fun_neg, !spec_fun_cross_neg, !spec_fun_cross_scalar.
      cring_paths.
    Qed.

    Lemma spec_fun_double (v : V) : Q (v + v) f + 4 * Q 0 f = Q 0 f + 4 * Q v f.
    Proof. rewrite spec_fun_plus, spec_fun_cross_diag, spec_fun_zero. cring_paths. Qed.

    Lemma spec_fun_swap (x y : V) : Q (y - x) f = Q (x - y) f.
    Proof.
      rewrite !spec_fun_plus, !spec_fun_neg, !spec_fun_cross_neg.
      rewrite (cfc_selfadjoint ip T sT h0 h1 f hf y x), (inner_sym ip y (A x)).
      unfold A. cring_paths.
    Qed.

  End Quadratic.

  Lemma spec_fun_one (v : V) : Q v (fun _ => 1) = ip v v.
  Proof.
    rewrite (spec_fun_eq ip T sT h0 h1 v _ (continuous_on_const 1 0 1)).
    exact (ap (fun w => ip w v) (cfc_one ip T sT h0 h1 _ v)).
  Qed.

  (** * 2. The measure of a vector *)

  Lemma isunitpositive_spec_scaled (v : V) (n : ip v v <> 0)
    : IsUnitPositive (fun f => / ip v v * Q v f).
  Proof.
    assert (p : 0 < / ip v v).
    { destruct (Rle_lt_dec (ip v v) 0) as [l | l];
        [contradiction (n (Rle_antisym _ _ l (inner_self_nonneg ip v))) | exact (Rinv_pos _ l)]. }
    split.
    - intros f g hf hg.
      assert (hfg : continuous_on (fun x => f x + g x) 0 1).
      { intros x a b. exact (continuity_pt_plus _ _ x (hf x a b) (hg x a b)). }
      rewrite (spec_fun_eq ip T sT h0 h1 v _ hfg), (spec_fun_eq ip T sT h0 h1 v f hf),
        (spec_fun_eq ip T sT h0 h1 v g hg), (cfc_plus ip T sT h0 h1 f g hf hg hfg v),
        (inner_plus_l ip).
      cring_paths.
    - intros c f hf.
      assert (hcf : continuous_on (fun x => c * f x) 0 1).
      { intros x a b. exact (continuity_pt_mult _ _ x (continuity_pt_const c x) (hf x a b)). }
      rewrite (spec_fun_eq ip T sT h0 h1 v _ hcf), (spec_fun_eq ip T sT h0 h1 v f hf),
        (cfc_scal ip T sT h0 h1 c f hf hcf v), (inner_scalar_l ip).
      cring_paths.
    - intros f hf hpos. rewrite (spec_fun_eq ip T sT h0 h1 v f hf).
      exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ p) (cfc_nonneg ip T sT h0 h1 f hf hpos v)).
    - rewrite spec_fun_one. exact (Rinv_l_left _ n).
  Qed.

  Context `{HasTrChoice 0 nat}.

  (** The zero measure when [v = 0], else [‖v‖²] times the Riesz–Markov
      measure of [f ↦ ⟨f(T) v, v⟩ / ‖v‖²]. *)
  Definition spec_mass (v : V) : (R -> HProp) -> R
    := match LEM (ip v v = 0) _ with
       | inl _ => fun _ => 0
       | inr n => let i := isunitpositive_spec_scaled v n in
                  fun U => ip v v * rm_measure (fun f => / ip v v * Q v f) U
       end.

  #[export] Instance isramprep_spec_mass (v : V) : IsRampRep (spec_mass v) (Q v).
  Proof.
    unfold spec_mass. destruct (LEM (ip v v = 0) _) as [z | n].
    - refine (isramprep_ext _ (fun _ => 0) _ (IsRampRep0 := isramprep_zero) _).
      intros f hf. rewrite (inner_self_zero ip v z). exact (spec_fun_zero f hf)^.
    - pose (i := isunitpositive_spec_scaled v n).
      pose proof (isramprep_scal (ip v v) (inner_self_nonneg ip v) _ _
                    (IsRampRep0 := isramprep_rm_measure (fun f => / ip v v * Q v f))).
      refine (isramprep_ext _ _ _ _). intros f _. cbn.
      refine (_ @ ap (fun t => t * Q v f) (Rinv_l_left _ n) @ _); cring_paths.
  Qed.

  Lemma spec_mass_ext (a b : V) (h : forall f, continuous_on f 0 1 -> Q a f = Q b f)
      (U : R -> HProp) (mU : measurable_R U)
    : spec_mass a U = spec_mass b U.
  Proof. exact (ramprep_unique (spec_mass a) (spec_mass b) (Q a) (Q b) h U mU). Qed.

  Lemma spec_mass_null (a : V) (h : forall f, continuous_on f 0 1 -> Q a f = 0)
      (U : R -> HProp) (mU : measurable_R U)
    : spec_mass a U = 0.
  Proof.
    pose proof (isramprep_ext (spec_mass a) (Q a) (fun _ => 0) h).
    exact (ramprep_zero_unique (spec_mass a) U mU).
  Qed.

  Lemma spec_mass_combo (k : R) (k0 : 0 ≤ k) (a b c d : V)
      (h : forall f, continuous_on f 0 1 -> Q a f + k * Q b f = Q c f + k * Q d f)
      (U : R -> HProp) (mU : measurable_R U)
    : spec_mass a U + k * spec_mass b U = spec_mass c U + k * spec_mass d U.
  Proof.
    pose proof (isramprep_scal k k0 (spec_mass b) (Q b)).
    pose proof (isramprep_scal k k0 (spec_mass d) (Q d)).
    pose proof (isramprep_plus (spec_mass a) (fun U => k * spec_mass b U) (Q a) (fun f => k * Q b f)).
    pose proof (isramprep_plus (spec_mass c) (fun U => k * spec_mass d U) (Q c) (fun f => k * Q d f)).
    exact (ramprep_unique _ _ _ _ h U mU).
  Qed.

  Lemma spec_mass_combo3 (a b c d e g : V)
      (h : forall f, continuous_on f 0 1 -> Q a f + Q b f + Q c f = Q d f + Q e f + Q g f)
      (U : R -> HProp) (mU : measurable_R U)
    : spec_mass a U + spec_mass b U + spec_mass c U
      = spec_mass d U + spec_mass e U + spec_mass g U.
  Proof.
    pose proof (isramprep_plus (spec_mass a) (spec_mass b) (Q a) (Q b)).
    pose proof (isramprep_plus (spec_mass d) (spec_mass e) (Q d) (Q e)).
    pose proof (isramprep_plus (fun U => spec_mass a U + spec_mass b U) (spec_mass c)
                  (fun f => Q a f + Q b f) (Q c)).
    pose proof (isramprep_plus (fun U => spec_mass d U + spec_mass e U) (spec_mass g)
                  (fun f => Q d f + Q e f) (Q g)).
    exact (ramprep_unique _ _ _ _ h U mU).
  Qed.

  Lemma spec_mass_nonneg (v : V) (U : R -> HProp) (mU : measurable_R U) : 0 ≤ spec_mass v U.
  Proof. exact (measure_nonneg U mU). Qed.

  Lemma spec_mass_le (v : V) (U : R -> HProp) (mU : measurable_R U) : spec_mass v U ≤ ip v v.
  Proof.
    rewrite <- spec_fun_one, <- (ramprep_top (spec_mass v) (Q v)).
    exact (ramprep_le_top (spec_mass v) (Q v) U mU).
  Qed.

End Spectral.

(** For a unit vector, [spec_mass v] is the spectral measure of
    [Functional/SpectralMeasure]. *)
Corollary spec_mass_unit `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) `{!IsHilbert V ip}
    (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip (fun w => w - T w))
    (v : V) (hv : ip v v = 1) (U : R -> HProp) (mU : measurable_R U)
  : spec_mass ip T sT h0 h1 v U = spectral_measure ip T sT h0 h1 v hv U.
Proof.
  pose (i := isunitpositive_spec_fun ip T sT h0 h1 v hv).
  pose proof (isramprep_rm_measure (spec_fun ip T sT h0 h1 v)).
  exact (ramprep_unique _ _ _ _ (fun _ _ => idpath) U mU).
Qed.

(** * 3. Examples *)


Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip (fun w => w - T w)).

  (** The measure of [v] has total mass [‖v‖²]. *)
  Example spec_mass_top (v : V) : spec_mass ip T sT h0 h1 v ⊤ = ip v v.
  Proof.
    exact (ramprep_top (spec_mass ip T sT h0 h1 v) _ @ spec_fun_one ip T sT h0 h1 v).
  Qed.

End Examples.
