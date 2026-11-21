(** The spectral measure of a vector. For [T] self-adjoint with
    [0 ≤ T ≤ I] on a real Hilbert space and the continuous functional
    calculus [cfc], [f(T)] depends on [f] only ([cfc_path]), and
    [f ≥ 0] on [[0, 1]] gives [⟨f(T) v, v⟩ ≥ 0] ([cfc_nonneg]): with
    [|f| ≤ B] on [[0, 1]] and [m = B / 2], [|f − m| ≤ m] there, so
    [⟨f(T) v, v⟩ = ⟨(f − m)(T) v, v⟩ + m ‖v‖² ≥ − m ‖v‖² + m ‖v‖²].
    So for a unit vector [v], [f ↦ ⟨f(T) v, v⟩] is a positive unital
    functional ([spec_fun], [isunitpositive_spec_fun]), and the
    Riesz–Markov theorem on [[0, 1]] gives a probability measure
    [spectral_measure v] with [⟨f(T) v, v⟩ = E[f ∘ clamp 0 1]]
    ([spectral_measure_represents]).

    Original. This is the measure [P_x] of van Neerven, Functional
    Analysis (arXiv 2112.11166v8), proof of Theorem 9.16, (9.3) with
    [x = y] and the paragraph after it, pp. 317–318, read for this file,
    with these differences: a real Hilbert space, [0 ≤ T ≤ I] and the
    calculus on [[0, 1]] in place of a normal [T] and [C(σ(T))], a unit
    vector, so that the measure is a probability, and positivity of
    [f(T)] proved here from the sup bound rather than cited. The
    projection-valued measure of Theorem 9.16 is not built.

    Contents:
    1. [f(T)] depends on [f] only
    2. Positivity
    3. The functional
    4. The measure
    5. Examples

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
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Hilbert.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import PolyFun.
From Quince.Analysis Require Import ExtremeValue.
From Quince.Measure Require Import Borel.
From Quince.Probability Require Import LebesgueExpectation.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import PositiveOperator.
From Quince.Functional Require Import ContinuousCalculus.
From Quince.Functional Require Import ContinuousCalculusMult.
From Quince.Functional Require Import PositiveFunctional.
From Quince.Functional Require Import RieszMarkov.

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

  (** * 1. [f(T)] depends on [f] only *)

  Lemma cfc_path (f g : R -> R) (p : f = g) (hf : continuous_on f 0 1)
      (hg : continuous_on g 0 1) (v : V)
    : fT f hf v = fT g hg v.
  Proof. destruct p. exact (ap (fun h => fT f h v) (path_ishprop hf hg)). Qed.

  Lemma cfc_const (c : R) (hc : continuous_on (fun _ => c) 0 1) (v : V)
    : fT (fun _ => c) hc v = scalar c v.
  Proof. exact (cfc_poly ip T sT h0 h1 (polyfun_const c) hc v). Qed.

  (** * 2. Positivity *)

  Theorem cfc_nonneg (f : R -> R) (hf : continuous_on f 0 1)
      (hpos : forall x, 0 ≤ x -> x ≤ 1 -> 0 ≤ f x) (v : V)
    : 0 ≤ ip (fT f hf v) v.
  Proof.
    pose proof (continuous_on_Rabs_bound f 0 1 ltac:(linarith) hf) as hB.
    strip_truncations. destruct hB as [B hB].
    set (m := B / 2).
    pose proof (continuous_on_minus f (fun _ => m) 0 1 hf (continuous_on_const m 0 1)) as hg.
    assert (hsum : continuous_on (fun x => (f x - m) + m) 0 1).
    { intros x p q. exact (continuity_pt_plus _ _ x (hg x p q) (continuity_pt_const m x)). }
    assert (e : fT f hf v = fT (fun x => f x - m) hg v + scalar m v).
    { rewrite <- (cfc_const m (continuous_on_const m 0 1) v).
      rewrite <- (cfc_plus ip T sT h0 h1 _ _ hg (continuous_on_const m 0 1) hsum v).
      apply cfc_path. apply path_forall. intros x. cring_paths. }
    assert (hb : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x - m) ≤ m).
    { intros x p q. pose proof (hB x p q). pose proof (hpos x p q). pose proof (Rle_abs (f x)).
      apply Rabs_le; unfold m; linarith. }
    pose proof (cfc_bound ip T sT h0 h1 _ hg m hb v) as nb.
    rewrite e, (inner_plus_l ip), (inner_scalar_l ip).
    pose proof (inner_abs_le_norm ip (fT (fun x => f x - m) hg v) v) as cs.
    pose proof (Rle_abs (- ip (fT (fun x => f x - m) hg v) v)) as a1. rewrite Rabs_Ropp in a1.
    pose proof (inner_norm_nonneg ip v) as n0.
    pose proof (Rmult_le_compat_r (nrm v) _ _ n0 nb) as nb'.
    rewrite <- (inner_norm_square ip v).
    assert (e2 : m * nrm v * nrm v = m * (nrm v * nrm v)) by cring_paths.
    linarith.
  Qed.

  (** * 3. The functional *)

  (** [f ↦ ⟨f(T) v, v⟩] on functions continuous on [[0, 1]], and [0]
      elsewhere. *)
  Definition spec_fun (v : V) (f : R -> R) : R
    := match LEM (continuous_on f 0 1) _ with
       | inl hc => ip (fT f hc v) v
       | inr _ => 0
       end.

  Lemma spec_fun_eq (v : V) (f : R -> R) (hc : continuous_on f 0 1)
    : spec_fun v f = ip (fT f hc v) v.
  Proof.
    unfold spec_fun. destruct (LEM (continuous_on f 0 1) _) as [hc' | n]; [| contradiction (n hc)].
    exact (ap (fun h => ip (fT f h v) v) (path_ishprop hc' hc)).
  Qed.

  Lemma isunitpositive_spec_fun (v : V) (hv : ip v v = 1) : IsUnitPositive (spec_fun v).
  Proof.
    split.
    - intros f g hf hg.
      assert (hfg : continuous_on (fun x => f x + g x) 0 1).
      { intros x p q. exact (continuity_pt_plus _ _ x (hf x p q) (hg x p q)). }
      rewrite (spec_fun_eq v _ hfg), (spec_fun_eq v f hf), (spec_fun_eq v g hg),
        (cfc_plus ip T sT h0 h1 f g hf hg hfg v).
      exact (inner_plus_l ip _ _ _).
    - intros c f hf.
      assert (hcf : continuous_on (fun x => c * f x) 0 1).
      { intros x p q. exact (continuity_pt_mult _ _ x (continuity_pt_const c x) (hf x p q)). }
      rewrite (spec_fun_eq v _ hcf), (spec_fun_eq v f hf), (cfc_scal ip T sT h0 h1 c f hf hcf v).
      exact (inner_scalar_l ip _ _ _).
    - intros f hf hpos. rewrite (spec_fun_eq v f hf). exact (cfc_nonneg f hf hpos v).
    - rewrite (spec_fun_eq v _ (continuous_on_const 1 0 1)), (cfc_one ip T sT h0 h1 _ v).
      exact hv.
  Qed.

  (** * 4. The measure *)

  Context `{HasTrChoice 0 nat}.

  Definition spectral_measure (v : V) (hv : ip v v = 1) : (R -> HProp) -> R
    := let i := isunitpositive_spec_fun v hv in rm_measure (spec_fun v).

  Theorem spectral_measure_represents (v : V) (hv : ip v v = 1)
      (f : R -> R) (hf : continuous_on f 0 1)
    : ip (fT f hf v) v = expectation (spectral_measure v hv) (fun x => f (clamp 0 1 x)).
  Proof.
    rewrite <- (spec_fun_eq v f hf). pose (i := isunitpositive_spec_fun v hv).
    exact (riesz_markov_unit (spec_fun v) f hf).
  Qed.

  (** * 5. Examples *)

  (** [⟨T v, v⟩] is the mean of the spectral measure of [v]. *)
  Example spectral_measure_mean (v : V) (hv : ip v v = 1)
    : ip (T v) v = expectation (spectral_measure v hv) (fun x => clamp 0 1 x).
  Proof.
    pose proof (fun x (_ : 0 ≤ x) (_ : x ≤ 1) => continuity_pt_id x) as hid.
    rewrite <- (cfc_id ip T sT h0 h1 hid v).
    exact (spectral_measure_represents v hv (fun x => x) hid).
  Qed.

  (** Off the continuous functions the functional is [0]. *)
  Example spec_fun_out (v : V) (f : R -> R) (n : ~ continuous_on f 0 1) : spec_fun v f = 0.
  Proof.
    unfold spec_fun. destruct (LEM (continuous_on f 0 1) _) as [hc | _]; [contradiction (n hc) |].
    reflexivity.
  Qed.

End Spectral.
