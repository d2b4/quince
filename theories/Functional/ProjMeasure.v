(** Projection-valued measures on the Borel sets of [R]. A family
    [E : (R -> HProp) -> V -> V] on an inner product space is a
    projection-valued measure ([IsProjMeasure]) when each [E(U)], [U]
    Borel, is a linear, self-adjoint and idempotent operator (an
    orthogonal projection), [E(R) = I], and for each [v] the map
    [U ↦ ⟨E(U) v, v⟩] is a finite measure, [q_v]. From these alone:
    [E(U)] is read off the measures by polarisation
    ([projmeasure_polar]), [E(∅) = 0] ([projmeasure_bot]),
    [E(W) = E(W ∩ U) + E(W \ U)] ([projmeasure_split]), the projections
    of disjoint sets annihilate each other ([projmeasure_disjoint]), and
    [E(A) E(B) = E(A ∩ B)] ([projmeasure_mult]), so the projections
    commute ([projmeasure_comm]).

    Original. This follows van Neerven, Functional Analysis (arXiv
    2112.11166v8), Definition 9.6 (p. 308), and the observations after
    it (pp. 308–309), read for this file: [P_∅ = 0], the additivity of
    [P] over disjoint sets with orthogonal ranges, and
    [P_{A ∩ B} = P_A P_B = P_B P_A], proved as there.
    The differences: a real inner product space, the Borel sets of [R]
    in place of a measurable space, and [E] a total family whose values
    off the Borel sets are not constrained.

    Contents:
    1. The class
    2. Polarisation, the empty set and splitting
    3. Disjoint sets and products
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
From Quince.Hierarchy Require Import Lattice.
From Quince.Hierarchy Require Import BoundedLattice.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Order.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import LinearFunctional.
From Quince.Measure Require Import SigmaAlgebra.
From Quince.Measure Require Import FiniteMeasure.
From Quince.Measure Require Import MeasureMonotone.
From Quince.Measure Require Import Borel.
From Quince.Probability Require Import ProbabilityMeasure.
From Quince.Functional Require Import SelfAdjoint.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The class *)

(** van Neerven's Definition 9.6 on the Borel sets of [R]: each [E(U)]
    an orthogonal projection, [E(R) = I], and [U ↦ ⟨E(U) v, v⟩] a
    measure, finite since its total mass is [⟨v, v⟩]. *)
Class IsProjMeasure `{lem : ExcludedMiddle} `{ua : Univalence}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    (E : (R -> HProp) -> V -> V) := {
  projmeasure_hom : forall U, measurable_R U -> IsModuleHom (R := R) (E U) ;
  projmeasure_selfadjoint : forall U, measurable_R U -> IsSelfAdjoint ip (E U) ;
  projmeasure_idem : forall U, measurable_R U -> forall x, E U (E U x) = E U x ;
  projmeasure_top : forall x, E ⊤ x = x ;
  projmeasure_finite :: forall v, IsFiniteMeasure (fun U => ip (E U v) v) }.

Arguments projmeasure_hom {lem ua V _ _ _ _} ip E {_} U _.
Arguments projmeasure_selfadjoint {lem ua V _ _ _ _} ip E {_} U _.
Arguments projmeasure_idem {lem ua V _ _ _ _} ip E {_} U _ x.
Arguments projmeasure_top {lem ua V _ _ _ _} ip E {_} x.

Section ProjMeasure.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Context (E : (R -> HProp) -> V -> V) `{!IsProjMeasure ip E}.

  Local Notation q v U := (ip (E U v) v).

  (** * 2. Polarisation, the empty set and splitting *)

  (** [⟨E(U) x, y⟩ = (q_{x+y}(U) − q_{x−y}(U)) / 4]. *)
  Lemma projmeasure_polar (U : R -> HProp) (mU : measurable_R U) (x y : V)
    : ip (E U x) y = (q (x + y) U - q (x - y) U) / 4.
  Proof.
    pose proof (projmeasure_hom ip E U mU).
    rewrite (polarisation_selfadjoint ip (E U) (projmeasure_selfadjoint ip E U mU) x y).
    cfield_paths. intros e. pose proof (Rle_of_eq _ _ e). linarith.
  Qed.

  (** [‖E(U) v‖² = q_v(U)]. *)
  Lemma projmeasure_sq (U : R -> HProp) (mU : measurable_R U) (v : V)
    : ip (E U v) (E U v) = q v U.
  Proof.
    rewrite (projmeasure_selfadjoint ip E U mU v (E U v)), (projmeasure_idem ip E U mU v).
    exact (inner_sym ip v (E U v)).
  Qed.

  (** [q_v(R) = ‖v‖²], and [q_v(U) ≤ ‖v‖²]. *)
  Lemma projmeasure_mass_top (v : V) : q v ⊤ = ip v v.
  Proof. rewrite (projmeasure_top ip E v). reflexivity. Qed.

  Lemma projmeasure_le (U : R -> HProp) (mU : measurable_R U) (v : V) : q v U ≤ ip v v.
  Proof.
    rewrite <- projmeasure_mass_top.
    exact (measure_mono (fun W => q v W) U ⊤ mU measurable_top (fun _ _ => tt)).
  Qed.

  (** [E(∅) = 0]. *)
  Theorem projmeasure_bot (x : V) : E ⊥ x = 0.
  Proof.
    apply (inner_ext ip). intros y.
    rewrite (projmeasure_polar ⊥ (measurable_bot (X := R)) x y), (inner_zero_l ip).
    rewrite (measure_bot (mu := fun W => q (x + y) W)), (measure_bot (mu := fun W => q (x - y) W)).
    cring_paths.
  Qed.

  (** [E(W) = E(W ∩ U) + E(W \ U)]. *)
  Theorem projmeasure_split (U W : R -> HProp) (mU : measurable_R U) (mW : measurable_R W) (x : V)
    : E W x = E (W ⊓ U) x + E (W ⊓ complement U) x.
  Proof.
    apply (inner_ext ip). intros y. rewrite (inner_plus_l ip).
    rewrite (projmeasure_polar W mW), (projmeasure_polar _ (measurable_meet _ _ mW mU)),
      (projmeasure_polar _ (measurable_diff _ _ mW mU)).
    rewrite (measure_split (fun Z => q (x + y) Z) U W mU mW),
      (measure_split (fun Z => q (x - y) Z) U W mU mW).
    cring_paths.
  Qed.

  (** [E(U) + E(R \ U) = I]. *)
  Corollary projmeasure_compl (U : R -> HProp) (mU : measurable_R U) (x : V)
    : E U x + E (complement U) x = x.
  Proof.
    pose proof (projmeasure_split U ⊤ mU (measurable_top (X := R)) x) as s.
    rewrite (meet_top_l U), (meet_top_l (complement U)), (projmeasure_top ip E x) in s.
    exact s^.
  Qed.

  (** * 3. Disjoint sets and products *)

  (** For disjoint [A], [B]: [E(B) E(A) = 0]. On [u = E(A) x],
      [q_u(A) = ‖u‖²] already, so [q_u(B) = 0]. *)
  Theorem projmeasure_disjoint (A B : R -> HProp) (mA : measurable_R A) (mB : measurable_R B)
      (d : forall z, A z -> B z -> Empty) (x : V)
    : E B (E A x) = 0.
  Proof.
    set (u := E A x).
    assert (qa : q u A = ip u u) by (unfold u; rewrite (projmeasure_idem ip E A mA x); reflexivity).
    pose proof (measure_join (fun W => q u W) A B mA mB d) as j.
    pose proof (projmeasure_le _ (measurable_join _ _ mA mB) u) as l.
    pose proof (measure_nonneg (mu := fun W => q u W) B mB) as n. cbn beta in j, n.
    apply (inner_self_zero ip). rewrite (projmeasure_sq B mB u). linarith.
  Qed.

  (** Multiplicativity: [E(A) E(B) = E(A ∩ B)]. *)
  Theorem projmeasure_mult (A B : R -> HProp) (mA : measurable_R A) (mB : measurable_R B) (x : V)
    : E A (E B x) = E (A ⊓ B) x.
  Proof.
    pose proof (projmeasure_hom ip E A mA).
    pose proof (measurable_meet _ _ mA mB) as mAB.
    rewrite (projmeasure_split A B mA mB x), (modulehom_plus (R := R) (E A)).
    rewrite (projmeasure_disjoint _ A (measurable_diff _ _ mB mA) mA (fun z p a => snd p a)).
    rewrite (projmeasure_split B A mB mA (E (B ⊓ A) x)), (meet_comm B A).
    rewrite (projmeasure_idem ip E _ mAB x).
    rewrite (projmeasure_disjoint _ (A ⊓ complement B) mAB (measurable_diff _ _ mA mB)
               (fun z p r => snd r (snd p))).
    rewrite !(monoid_unit_r (op := plus) (unit := zero)). reflexivity.
  Qed.

  (** The projections commute. *)
  Corollary projmeasure_comm (A B : R -> HProp) (mA : measurable_R A) (mB : measurable_R B) (x : V)
    : E A (E B x) = E B (E A x).
  Proof. rewrite (projmeasure_mult A B mA mB x), (projmeasure_mult B A mB mA x), meet_comm. reflexivity. Qed.

End ProjMeasure.

(** * 4. Examples *)

Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  (** The unit mass at [0]: [E(U) = I] when [0 ∈ U] and [E(U) = 0]
      otherwise, so [q_v = ‖v‖² δ_0]. *)
  Example isprojmeasure_dirac : IsProjMeasure ip (fun U v => scalar (dirac (0 : R) U) v).
  Proof.
    assert (idem : forall U, dirac (0 : R) U * dirac (0 : R) U = dirac (0 : R) U).
    { intros U. unfold dirac. destruct (LEM (U 0) _); cring_paths. }
    snapply Build_IsProjMeasure.
    - intros U _. snapply Build_IsModuleHom.
      + intros m m'. exact (scalar_plus_r _ m m').
      + intros r m. cbn beta. rewrite <- !scalar_mult. apply (ap (fun k => scalar k m)). cring_paths.
    - intros U _ u w. cbn beta. rewrite (inner_scalar_l ip), (inner_scalar_r ip). reflexivity.
    - intros U _ x. cbn beta. rewrite <- scalar_mult, idem. reflexivity.
    - intros x. cbn beta. unfold dirac. destruct (LEM ((⊤ : R -> HProp) 0) _) as [_ | n].
      + exact (scalar_one x).
      + destruct (n tt).
    - intros v.
      refine (transport IsFiniteMeasure _
                (isfinitemeasure_scal (X := R) (ip v v) (inner_self_nonneg ip v) (dirac (0 : R)))).
      apply path_forall. intros U. cbn beta. rewrite (inner_scalar_l ip). cring_paths.
  Qed.

  (** Under it, the projection of a set holding [0] is the identity. *)
  Example dirac_proj_ray (x : V)
    : scalar (dirac (0 : R) (ray_le 1)) x = x.
  Proof.
    unfold dirac. destruct (LEM (ray_le 1 0) _) as [_ | n].
    - exact (scalar_one x).
    - destruct (n ltac:(cbn; linarith)).
  Qed.

End Examples.
