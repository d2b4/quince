(** The projection-valued measure of [0 ≤ T ≤ I] is unique. For [T]
    self-adjoint with [0 ≤ T ≤ I] on a real Hilbert space, the spectral
    operators [P(U) = spec_op U] form a projection-valued measure
    ([isprojmeasure_spec_pm], through the total family [spec_pm]) with
    full mass on [[0, 1]] and [⟨T v, v⟩ = ∫ λ dP_v]. Any other
    projection-valued measure [E] with these properties is [P]
    ([spec_op_unique]): [T] commutes with each [E(B)], so [E(B)]
    commutes with every polynomial in [T] and, by the uniform
    approximation of the continuous calculus, with every [f(T)]
    ([cfc_commute_op]), and so with [P((−∞, t])], the weak limit of
    ramps of [T] ([spec_op_ray_commute]); the two measures are then
    compared ray by ray. Two projection-valued measures with
    full mass on [[0, 1]] and the same [∫ λ dP] are equal
    ([projmeasure_unique]).

    Original. This is van Neerven, Functional Analysis (arXiv
    2112.11166v8), Proposition 9.14 (p. 315), read for this file, with
    the differences: a real Hilbert space and [K = [0, 1]], measures on
    the Borel sets of [R] with full mass on [[0, 1]] in place of
    measures on [K], and [∫ λ dP = T] stated weakly, as
    [⟨T v, v⟩ = ∫ λ dP_v] for each [v], with a self-adjoint [T] given.
    The route differs: van Neerven compares the two bounded Borel calculi
    on polynomials and closes with the Stone–Weierstrass and Riesz
    uniqueness theorems; there is no Borel calculus here, and the proof
    goes through commuting projections and disjoint spectral subspaces.

    Contents:
    1. Operators commuting with [T]
    2. The spectral operators as a projection-valued measure
    3. Uniqueness
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Truncations.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import Hilbert.
From Quince.Topology Require Import LinearFunctional.
From Quince.Analysis Require Import Sqrt.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import ExtremeValue.
From Quince.Analysis Require Import PolyFun.
From Quince.Probability Require Import Bernstein.
From Quince.Measure Require Import ExtendedSeries.
From Quince.Measure Require Import SigmaAlgebra.
From Quince.Measure Require Import Measure.
From Quince.Measure Require Import FiniteMeasure.
From Quince.Measure Require Import Integrable.
From Quince.Measure Require Import MeasureAgree.
From Quince.Measure Require Import Borel.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import PositiveOperator.
From Quince.Functional Require Import PolyOperator.
From Quince.Functional Require Import ContinuousCalculus.
From Quince.Functional Require Import ContinuousCalculusMult.
From Quince.Functional Require Import SpectralMass.
From Quince.Functional Require Import SpectralForm.
From Quince.Functional Require Import SpectralAdditive.
From Quince.Functional Require Import SpectralMult.
From Quince.Functional Require Import SpectralIntegral.
From Quince.Functional Require Import ProjMeasure.
From Quince.Functional Require Import ProjMeasureUnique.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Spectral.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip (fun w => w - T w)).

  Local Notation fT := (cfc ip T sT h0 h1).
  Local Notation nrm := (inner_norm ip).
  Local Notation dist := (inner_dist ip).

  (** * 1. Operators commuting with [T] *)

  Context (F : V -> V) `{!IsModuleHom (R := R) F} (hF : forall v, F (T v) = T (F v))
    (nF : forall v, ip (F v) (F v) ≤ ip v v).

  Lemma poly_op_commute_op {p : R -> R} (hp : IsPolyFun p) (v : V)
    : F (poly_op hp T v) = poly_op hp T (F v).
  Proof.
    induction hp as [c | | f g hf IHf hg IHg | f g hf IHf hg IHg] in v |- *; cbn [poly_op].
    - exact (modulehom_scalar (R := R) F c v).
    - exact (hF v).
    - rewrite (modulehom_plus (R := R) F), IHf, IHg. reflexivity.
    - rewrite IHf, IHg. reflexivity.
  Qed.

  Lemma inner_norm_le_of_sq (v : V) : nrm (F v) ≤ nrm v.
  Proof. exact (sqrt_le_mono _ _ (inner_self_nonneg ip _) (nF v)). Qed.

  (** [F f(T) = f(T) F]: [F] commutes with the Bernstein polynomials
      of [T], which approximate [f(T)] uniformly. *)
  Theorem cfc_commute_op (f : R -> R) (hc : continuous_on f 0 1) (v : V)
    : F (fT f hc v) = fT f hc (F v).
  Proof.
    pose proof (inner_norm_nonneg ip v) as n0. pose proof (inner_norm_le_of_sq v) as nv.
    apply (dist_eq (d := dist)). apply Rle_antisym; [| exact (inner_norm_nonneg ip _)].
    apply (le_of_eps_mult _ (2 * nrm v)); [linarith |]. intros eps he.
    pose proof (bernstein_close f hc eps he) as a. strip_truncations.
    destruct a as [n a]. apply tr.
    pose (hp := bernstein_polyfun f (S n)).
    pose proof (cfc_approx ip T sT h0 h1 f hc hp eps a v) as q1.
    pose proof (cfc_approx ip T sT h0 h1 f hc hp eps a (F v)) as q2.
    assert (q3 : dist (F (fT f hc v)) (F (poly_op hp T v)) ≤ dist (fT f hc v) (poly_op hp T v)).
    { change (nrm (F (fT f hc v) - F (poly_op hp T v)) ≤ nrm (fT f hc v - poly_op hp T v)).
      rewrite <- (modulehom_minus (R := R) F). exact (inner_norm_le_of_sq _). }
    rewrite (poly_op_commute_op hp v) in q3.
    rewrite (dist_sym (fT f hc (F v))) in q2.
    pose proof (dist_tri (F (fT f hc v)) (poly_op hp T (F v)) (fT f hc (F v))) as t.
    pose proof (Rmult_le_compat_l eps _ _ (Rlt_le_incl _ _ he) nv) as m.
    assert (z : eps * (2 * nrm v) = eps * nrm v + eps * nrm v) by cring_paths.
    rewrite z. linarith.
  Qed.

  Context `{HasTrChoice 0 nat}.

  Local Notation P := (spec_op ip T sT h0 h1).
  Local Notation form := (spec_form ip T sT h0 h1).

  (** A self-adjoint [F] commuting with [T] commutes with
      [P((−∞, t])], [0 ≤ t < 1]: both sides are weak limits of the
      ramps of [T]. *)
  Theorem spec_op_ray_commute (sF : IsSelfAdjoint ip F) (t : R) (t0 : 0 ≤ t) (t1 : t < 1) (x : V)
    : F (P (ray_le t) (borel_ray_le t) x) = P (ray_le t) (borel_ray_le t) (F x).
  Proof.
    apply (inner_ext ip). intros y.
    rewrite sF, !(spec_op_spec ip T sT h0 h1).
    refine (UL_sequence _ _ _ (cfc_ray_ramp ip T sT h0 h1 t 1 t0 t1 (Rle_refl 1) x (F y)) _).
    refine (Un_cv_ext _ _ _ _ (cfc_ray_ramp ip T sT h0 h1 t 1 t0 t1 (Rle_refl 1) (F x) y)).
    intros n. cbn beta. rewrite <- (cfc_commute_op _ _ x), <- sF. reflexivity.
  Qed.

End Spectral.

Section Measure.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip (fun w => w - T w)).

  Context `{HasTrChoice 0 nat}.

  Local Notation P := (spec_op ip T sT h0 h1).
  Local Notation mass := (spec_mass ip T sT h0 h1).

  (** * 2. The spectral operators as a projection-valued measure *)

  (** [P(U)] on the Borel sets, the identity elsewhere. *)
  Definition spec_pm (U : R -> HProp) (v : V) : V
    := match LEM (measurable_R U) _ with
       | inl mU => P U mU v
       | inr _ => v
       end.

  Lemma spec_pm_eq (U : R -> HProp) (mU : measurable_R U) (v : V) : spec_pm U v = P U mU v.
  Proof.
    unfold spec_pm. destruct (LEM (measurable_R U) _) as [m | n].
    - exact (ap (fun k => P U k v) (path_ishprop m mU)).
    - destruct (n mU).
  Qed.

  Lemma spec_pm_fun (U : R -> HProp) (mU : measurable_R U) : spec_pm U = P U mU.
  Proof. apply path_forall. exact (spec_pm_eq U mU). Qed.

  #[export] Instance isprojmeasure_spec_pm : IsProjMeasure ip spec_pm.
  Proof.
    snapply Build_IsProjMeasure.
    - intros U mU. rewrite (spec_pm_fun U mU). exact (ismodulehom_spec_op ip T sT h0 h1 U mU).
    - intros U mU. rewrite (spec_pm_fun U mU). exact (selfadjoint_spec_op ip T sT h0 h1 U mU).
    - intros U mU x. rewrite (spec_pm_fun U mU). exact (spec_op_idem ip T sT h0 h1 U mU x).
    - intros x. rewrite (spec_pm_eq ⊤ (measurable_top (X := R))). exact (spec_op_top ip T sT h0 h1 x).
    - intros v. snapply Build_IsFiniteMeasure.
      + intros U mU. cbn beta. rewrite (spec_pm_eq U mU), (spec_op_diag ip T sT h0 h1 U mU).
        exact (spec_mass_nonneg ip T sT h0 h1 v U mU).
      + cbn beta. rewrite (spec_pm_eq ⊥ (measurable_bot (X := R))), (spec_op_bot ip T sT h0 h1 v).
        exact (inner_zero_l ip v).
      + intros U mU dU. cbn beta.
        assert (e : (fun n => ip (spec_pm (U n) v) v) = (fun n => ip (P (U n) (mU n) v) v)).
        { apply path_forall. intros n. rewrite (spec_pm_eq (U n) (mU n)). reflexivity. }
        rewrite e, (spec_pm_eq (sup U) (measurable_sup U mU)).
        exact (spec_op_sigma_additive ip T sT h0 h1 U mU dU v v).
  Qed.

  (** [⟨T v, v⟩ = ∫ λ dP_v]. *)
  Lemma spec_pm_integral (v : V)
    : ip (T v) v = integral (fun U => of_real (ip (spec_pm U v) v)) (fun z => clamp 0 1 z).
  Proof.
    pose proof (fun z (_ : 0 ≤ z) (_ : z ≤ 1) => continuity_pt_id z) as hid.
    rewrite <- (cfc_id ip T sT h0 h1 hid v), (spec_mass_integral ip T sT h0 h1 v _ hid).
    apply integral_agree. intros U mU.
    rewrite (spec_pm_eq U mU), (spec_op_diag ip T sT h0 h1 U mU). reflexivity.
  Qed.

  Lemma spec_pm_below (s : R) (s0 : s < 0) (v : V) : spec_pm (ray_le s) v = 0.
  Proof.
    rewrite (spec_pm_eq _ (borel_ray_le s)). apply (inner_ext ip). intros y.
    rewrite (spec_op_spec ip T sT h0 h1), (spec_form_ray_below ip T sT h0 h1 s s0), (inner_zero_l ip).
    reflexivity.
  Qed.

  Lemma spec_pm_above (v : V) : spec_pm (ray_le 1) v = v.
  Proof. rewrite (spec_pm_eq _ (borel_ray_le 1)). exact (spec_op_ray_above ip T sT h0 h1 1 (Rle_refl 1) v). Qed.

  (** * 3. Uniqueness *)

  (** A projection-valued measure with full mass on [[0, 1]] and
      [⟨T v, v⟩ = ∫ λ dE_v] is [P]. *)
  Theorem spec_op_unique (E : (R -> HProp) -> V -> V) `{!IsProjMeasure ip E}
      (hE : forall v, ip (T v) v = integral (fun U => of_real (ip (E U v) v)) (fun z => clamp 0 1 z))
      (lo : forall s, s < 0 -> forall v, E (ray_le s) v = 0) (hi : forall v, E (ray_le 1) v = v)
      (U : R -> HProp) (mU : measurable_R U) (x : V)
    : E U x = P U mU x.
  Proof.
    rewrite <- (spec_pm_eq U mU).
    refine (projmeasure_unique_comm ip T sT E spec_pm hE spec_pm_integral lo spec_pm_below hi spec_pm_above
              _ U mU x).
    intros s t s0 s1 t0 t1 y. pose proof (borel_ray_le s) as ms.
    pose proof (projmeasure_hom ip E _ ms).
    rewrite !(spec_pm_eq _ (borel_ray_le t)).
    refine (spec_op_ray_commute ip T sT h0 h1 (E (ray_le s)) _ _ (projmeasure_selfadjoint ip E _ ms) t t0 t1 y).
    - intros v. exact (projmeasure_commute_T ip T sT E hE _ ms v)^.
    - intros v. rewrite (projmeasure_sq ip E _ ms v). exact (projmeasure_le ip E _ ms v).
  Qed.

End Measure.

(** Two projection-valued measures with full mass on [[0, 1]] and the
    same [∫ λ dP = T], [T] self-adjoint, are equal on the Borel sets:
    van Neerven's Proposition 9.14 for [K = [0, 1]]. *)
Theorem projmeasure_unique `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) `{!IsHilbert V ip}
    (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (E1 E2 : (R -> HProp) -> V -> V) `{!IsProjMeasure ip E1} `{!IsProjMeasure ip E2}
    (h1 : forall v, ip (T v) v = integral (fun U => of_real (ip (E1 U v) v)) (fun z => clamp 0 1 z))
    (h2 : forall v, ip (T v) v = integral (fun U => of_real (ip (E2 U v) v)) (fun z => clamp 0 1 z))
    (lo1 : forall s, s < 0 -> forall v, E1 (ray_le s) v = 0)
    (lo2 : forall s, s < 0 -> forall v, E2 (ray_le s) v = 0)
    (hi1 : forall v, E1 (ray_le 1) v = v) (hi2 : forall v, E2 (ray_le 1) v = v)
    (U : R -> HProp) (mU : measurable_R U) (x : V)
  : E1 U x = E2 U x.
Proof.
  assert (p0 : IsPositiveOp ip T).
  { intros v. rewrite h1. exact (integral_nonneg _ _ (fun z => clamp_lo 0 1 z)). }
  assert (p1 : IsPositiveOp ip (fun w => w - T w)).
  { intros v. cbn beta. rewrite (inner_plus_l ip), (inner_neg_l ip).
    pose proof (projmeasure_range_le ip T E1 h1 1 ltac:(linarith) v (hi1 v)) as b.
    assert (e : 1 * ip v v = ip v v) by cring_paths. rewrite e in b. linarith. }
  rewrite (spec_op_unique ip T sT p0 p1 E1 h1 lo1 hi1 U mU x).
  exact (spec_op_unique ip T sT p0 p1 E2 h2 lo2 hi2 U mU x)^.
Qed.

(** * 4. Examples *)

Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip (fun w => w - T w)).

  (** [spec_pm] takes the empty set to [0] and the whole line to [I]. *)
  Example spec_pm_bot (v : V) : spec_pm ip T sT h0 h1 ⊥ v = 0.
  Proof. exact (projmeasure_bot ip (spec_pm ip T sT h0 h1) v). Qed.

  Example spec_pm_top (v : V) : spec_pm ip T sT h0 h1 ⊤ v = v.
  Proof. exact (projmeasure_top ip (spec_pm ip T sT h0 h1) v). Qed.

  (** [spec_op_unique] applied to [spec_pm] itself. *)
  Example spec_op_unique_self (U : R -> HProp) (mU : measurable_R U) (x : V)
    : spec_pm ip T sT h0 h1 U x = spec_op ip T sT h0 h1 U mU x.
  Proof.
    exact (spec_op_unique ip T sT h0 h1 (spec_pm ip T sT h0 h1) (spec_pm_integral ip T sT h0 h1)
             (spec_pm_below ip T sT h0 h1) (spec_pm_above ip T sT h0 h1) U mU x).
  Qed.

End Examples.
