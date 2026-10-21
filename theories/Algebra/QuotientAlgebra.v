(** The quotient of an algebra by a two-sided ideal. For an [R]-algebra
    [A] over a commutative ring [R] and a two-sided ideal [I] of [A], the
    quotient ring [A / I] is, the ideal being a submodule, also the
    quotient module, and an [R]-algebra; the projection is an algebra
    homomorphism, and the homomorphism a ring and module homomorphism
    vanishing on [I] induces is linear.

    Original, over [Algebra/QuotientRing], [QuotientModule] and
    [AlgebraOver]; Mathlib [Ideal.Quotient.algebra] and
    [Ideal.Quotient.liftₐ] read for the statement shapes.

    Contents:
    1. The quotient algebra
    2. The induced homomorphism
    3. Examples

    Layer: Algebra.
    Dependencies: AlgebraOver, QuotientRing, QuotientModule, Ideal,
    RingHom, ModuleHom, Module; Hierarchy Operations, Notations, Monoid,
    Ring; HoTT Basics, Types, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module ModuleHom RingHom Ideal QuotientRing QuotientModule
  AlgebraOver.

Local Open Scope hierarchy_scope.

Section QuotientAlgebra.

  Context {R : Type} `{IsCommutativeRing R}
    {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar R A} `{!IsAlgebra R A}
    (I : A -> Type) `{!IsIdeal I}.

  (** * 1. The quotient algebra *)

  (** Definitions, not global instances: a search for [IsAlgebra R X]
      through them would look for [IsAlgebra R A] in turn, and when [A]
      is itself a quotient it does not end in practice. A quotient
      declares these as its own instances, giving the algebra [A]
      (as [Tensor/SymmetricAlgebra] does). *)
  Definition scalar_qa : Scalar R (qr_carrier I) := scalar_qm (R := R) I.
  #[local] Existing Instance scalar_qa.

  (** Proved on the quotient ring's own group, not taken from
      [QuotientModule]'s: the group of [A]'s ring and that of its module
      are equal but not convertible. *)
  Definition isleftmodule_qa : IsLeftModule R (qr_carrier I).
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _ _ _ _ _ _); [exact _ | ..].
    - intros r s. srapply Quotient_ind_hprop. intro m. exact (ap (qr_class I) (scalar_plus_l r s m)).
    - intro r. srapply Quotient_ind2_hprop. intros m n. exact (ap (qr_class I) (scalar_plus_r r m n)).
    - intros r s. srapply Quotient_ind_hprop. intro m. exact (ap (qr_class I) (scalar_mult r s m)).
    - srapply Quotient_ind_hprop. intro m. exact (ap (qr_class I) (scalar_one m)).
  Qed.
  #[local] Existing Instance isleftmodule_qa.

  (** [Defined]: a quotient of [A / I] is formed over [A / I]'s ring,
      which is [isring_qr I] only if this reduces. *)
  Definition isalgebra_qa : IsAlgebra R (qr_carrier I).
  Proof.
    constructor; [exact _ | exact _ | |]; intro r; srapply Quotient_ind2_hprop; intros x y.
    - exact (ap (qr_class I) (algebra_scalar_mult_l r x y)).
    - exact (ap (qr_class I) (algebra_scalar_mult_r r x y)).
  Defined. (* data: its value is computed with *)
  #[local] Existing Instance isalgebra_qa.

  Definition ismodulehom_qr_class : IsModuleHom (R := R) (qr_class I)
    := Build_IsModuleHom _ _ _ _ _ _ _ (qr_class I) (fun _ _ => idpath) (fun _ _ => idpath).

  (** * 2. The induced homomorphism *)

  Context {B : Type} `{Plus B, Mult B, Zero B, One B, Neg B, Scalar R B} `{!IsAlgebra R B}
    (f : A -> B) `{!IsRingHom f} `{!IsModuleHom (R := R) f} (vanish : forall x, I x -> f x = 0).

  Definition ismodulehom_qr_rec : IsModuleHom (R := R) (qr_rec I f vanish).
  Proof.
    constructor.
    - exact (ringhom_plus (qr_rec I f vanish)).
    - intro r. srapply Quotient_ind_hprop. exact (modulehom_scalar f r).
  Qed.

End QuotientAlgebra.

(** * 3. Examples *)

Section Examples.

  Context {R : Type} `{IsCommutativeRing R}
    {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar R A} `{!IsAlgebra R A}
    (I : A -> Type) `{!IsIdeal I}.

  #[local] Existing Instances scalar_qa isalgebra_qa.

  (** A scalar acts on a class through a representative. *)
  Example qa_scalar_class (r : R) (x : A)
    : scalar r (qr_class I x) = qr_class I (scalar r x) := idpath.

  (** The structure map of [A / I] is the class of [A]'s. *)
  Example qa_algebra_map (r : R)
    : algebra_map (A := qr_carrier I) r = qr_class I (algebra_map r) := idpath.

End Examples.
