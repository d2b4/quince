(** Algebras over a commutative ring. An [R]-algebra is a ring [A] that
    is also a left [R]-module, with the scalar action commuting with
    multiplication on either side: [r (x y) = (r x) y = x (r y)]. It is a
    refinement of both [IsRing] and [IsLeftModule] over the same
    operations, adding only those two laws. A homomorphism of
    [R]-algebras is a map that is both an [IsRingHom] and an
    [IsModuleHom]; no class is added for it. The structure map
    [r ↦ r 1] is a ring homomorphism [R -> A], and acting by [r] is
    multiplying by its image; so multiplying by a fixed element on
    either side is linear, and a two-sided ideal is a submodule. A
    commutative ring is an algebra over itself.

    Original; Mathlib [Algebra] and [Algebra.ofModule] read for the
    statement shapes (an algebra there is a ring homomorphism into the
    centre, here the action and its two laws, the form [Algebra.ofModule]
    builds from).

    Contents:
    1. Algebras
    2. The structure map, linearity and ideals
    3. The ring over itself

    Layer: Algebra.
    Dependencies: Ideal, Submodule, ModuleHom, RingHom, Module; Hierarchy Operations, Notations,
    Monoid, Ring; HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module RingHom ModuleHom Submodule Ideal.

Local Open Scope hierarchy_scope.

(** * 1. Algebras *)

Class IsAlgebra (R A : Type) `{Plus R, Mult R, One R} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar R A}
  := {
  algebra_ring :: IsRing A ;
  algebra_module :: IsLeftModule R A ;
  algebra_scalar_mult_l : forall (r : R) (x y : A), scalar r (x * y) = scalar r x * y ;
  algebra_scalar_mult_r : forall (r : R) (x y : A), scalar r (x * y) = x * scalar r y }.

Arguments algebra_scalar_mult_l {R A _ _ _ _ _ _ _ _ _ _} r x y.
Arguments algebra_scalar_mult_r {R A _ _ _ _ _ _ _ _ _ _} r x y.

(** * 2. The structure map, linearity and ideals *)

Section StructureMap.

  Context {R : Type} `{IsCommutativeRing R}
    {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar R A} `{!IsAlgebra R A}.

  Definition algebra_map (r : R) : A := scalar r 1.

  Lemma algebra_map_mult_l (r : R) (x : A) : algebra_map r * x = scalar r x.
  Proof.
    unfold algebra_map. rewrite <- algebra_scalar_mult_l. exact (ap (scalar r) (monoid_unit_l x)).
  Qed.

  Lemma algebra_map_mult_r (r : R) (x : A) : x * algebra_map r = scalar r x.
  Proof.
    unfold algebra_map. rewrite <- algebra_scalar_mult_r. exact (ap (scalar r) (monoid_unit_r x)).
  Qed.

  Global Instance isringhom_algebra_map : IsRingHom algebra_map.
  Proof.
    constructor.
    - intros r s. exact (scalar_plus_l r s one).
    - intros r s. unfold algebra_map at 1. rewrite scalar_mult.
      exact (algebra_map_mult_l r (scalar s one))^.
    - exact (scalar_one one).
  Qed.

  Global Instance ismodulehom_algebra_mult_l (x : A) : IsModuleHom (R := R) (fun y : A => x * y).
  Proof.
    constructor.
    - exact (ring_distr_l x).
    - intros r y. exact (algebra_scalar_mult_r r x y)^.
  Qed.

  Global Instance ismodulehom_algebra_mult_r (y : A) : IsModuleHom (R := R) (fun x : A => x * y).
  Proof.
    constructor.
    - intros x x'. exact (ring_distr_r x x' y).
    - intros r x. exact (algebra_scalar_mult_l r x y)^.
  Qed.

  (** [Defined]: the quotient module by an ideal is the quotient ring
      only when this reduces to the ideal's subgroup, as
      [Tensor/TensorAlgebra] uses. *)
  Global Instance issubmodule_ideal (I : A -> Type) `{!IsIdeal I} : IsSubmodule (R := R) I.
  Proof.
    constructor; [exact _ |]. intros r m pm.
    exact (transport I (algebra_map_mult_l r m) (ideal_mult_l I (algebra_map r) m pm)).
  Defined.

End StructureMap.

(** * 3. The ring over itself *)

Global Instance isalgebra_self {R : Type} `{IsCommutativeRing R} : IsAlgebra R R.
Proof.
  constructor; [exact _ | exact _ | |].
  - intros r x y. exact (sg_assoc (op := mult) r x y).
  - intros r x y. change (r * (x * y) = x * (r * y)).
    rewrite (sg_assoc (op := mult) r x y), (sg_assoc (op := mult) x r y).
    exact (ap (fun z => z * y) (cring_mult_comm r x)).
Qed.

Example algebra_map_self {R : Type} `{IsCommutativeRing R} (r : R) : algebra_map (A := R) r = r * 1
  := idpath.
