(** The universal property of the symmetric algebra. For a left module
    [M] over a commutative ring [R], an [R]-algebra [A] whose
    multiplication commutes and a linear map [f : M -> A], there is
    exactly one algebra homomorphism [S(M) -> A] whose composite with
    [ι] is [f]. It is induced from the tensor algebra's homomorphism
    [T(M) -> A], which sends each commutator [ι u ι v - ι v ι u] to
    [f u f v - f v f u = 0], so the ideal they generate lies in its
    kernel. Uniqueness is the tensor algebra's, read through the
    projection.

    Original, over [Tensor/SymmetricAlgebra] and [TensorAlgebraRec];
    Mathlib [SymmetricAlgebra.lift] and [SymmetricAlgebra.algHom_ext]
    read for the statement shapes.

    Contents:
    1. The commutators vanish
    2. The induced homomorphism
    3. Uniqueness
    4. Examples

    Layer: Tensor.
    Dependencies: SymmetricAlgebra, TensorAlgebraRec, TensorAlgebra;
    Algebra AlgebraOver, QuotientRing, IdealGenerated,
    Ideal, KernelImage, RingHom, ModuleHom, Module; Hierarchy
    Operations, Notations, Monoid, Ring; HoTT Basics, Types,
    Truncations.Core, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module ModuleHom RingHom KernelImage Ideal IdealGenerated QuotientRing
  AlgebraOver.
From Quince.Tensor Require Import TensorAlgebra TensorAlgebraRec SymmetricAlgebra.

Local Open Scope hierarchy_scope.

Section SymmetricAlgebraRec.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar R A} `{!IsAlgebra R A}
    (A_comm : forall x y : A, x * y = y * x) (f : M -> A) `{!IsModuleHom (R := R) f}.

  Local Notation T := (talg_carrier (R := R) M).
  Local Notation S := (salg_carrier (R := R) M).

  (** * 1. The commutators vanish *)

  Lemma talg_rec_salg_ideal (x : T) (hx : salg_ideal M x) : talg_rec f x = 0.
  Proof.
    refine (ideal_generated_rec (salg_rels M) (kernel (eB := 0) (talg_rec f)) (fun z hz => _) x hx).
    strip_truncations. destruct hz as [[u v] p]. destruct p.
    change (talg_rec f (talg_iota M u * talg_iota M v - talg_iota M v * talg_iota M u) = 0).
    rewrite (ringhom_plus (talg_rec f)), (ringhom_neg (talg_rec f)),
      (ringhom_mult (talg_rec f) (talg_iota M u)), (ringhom_mult (talg_rec f) (talg_iota M v)),
      !(talg_rec_iota f), (A_comm (f u)).
    exact (group_inv_r _).
  Qed.

  (** * 2. The induced homomorphism *)

  Definition salg_rec : S -> A := qr_rec (salg_ideal M) (talg_rec f) talg_rec_salg_ideal.

  Global Instance isringhom_salg_rec : IsRingHom salg_rec := isringhom_qr_rec _ _ _.

  Global Instance ismodulehom_salg_rec : IsModuleHom (R := R) salg_rec.
  Proof.
    constructor.
    - exact (ringhom_plus salg_rec).
    - intro r. srapply Quotient_ind_hprop. intro x. exact (modulehom_scalar (talg_rec f) r x).
  Qed.

  Theorem salg_rec_class (x : T) : salg_rec (salg_class M x) = talg_rec f x.
  Proof. reflexivity. Qed.

  Theorem salg_rec_iota (u : M) : salg_rec (salg_iota M u) = f u.
  Proof. exact (talg_rec_iota f u). Qed.

  (** * 3. Uniqueness *)

  Theorem salg_rec_unique (g : S -> A) `{!IsRingHom g} `{!IsModuleHom (R := R) g}
    (h : forall u, g (salg_iota M u) = f u) (x : S) : g x = salg_rec x.
  Proof.
    refine (qr_rec_unique (salg_ideal M) (talg_rec f) talg_rec_salg_ideal g (fun t => _) x).
    exact (talg_rec_unique f (fun t => g (salg_class M t)) h t).
  Qed.

End SymmetricAlgebraRec.

Corollary salg_hom_ext {R : Type} `{IsCommutativeRing R}
  {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
  {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar R A} `{!IsAlgebra R A}
  (A_comm : forall x y : A, x * y = y * x)
  (g g' : salg_carrier (R := R) M -> A) `{!IsRingHom g} `{!IsModuleHom (R := R) g}
  `{!IsRingHom g'} `{!IsModuleHom (R := R) g'}
  (h : forall u, g (salg_iota M u) = g' (salg_iota M u)) (x : salg_carrier (R := R) M)
  : g x = g' x.
Proof.
  pose (f := fun u => g (salg_iota M u)).
  refine (salg_rec_unique A_comm f g (fun _ => idpath) x @ _).
  exact (salg_rec_unique A_comm f g' (fun u => (h u)^) x)^.
Qed.

(** * 4. Examples *)

Section Examples.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}.

  (** A linear functional [f : M -> R] induces [S(M) -> R], which sends
      [ι u ι v] to [f u f v]. *)
  Example salg_rec_functional (f : M -> R) `{!IsModuleHom (R := R) f} (u v : M)
    : salg_rec cring_mult_comm f (salg_iota M u * salg_iota M v) = f u * f v.
  Proof.
    rewrite (ringhom_mult (salg_rec cring_mult_comm f)).
    exact (ap011 mult (salg_rec_iota cring_mult_comm f u) (salg_rec_iota cring_mult_comm f v)).
  Qed.

  (** [ι] into the commutative [S(M)] itself induces the identity. *)
  Example salg_rec_iota_id (x : salg_carrier (R := R) M) : salg_rec (salg_mult_comm M) (salg_iota M) x = x.
  Proof. symmetry. exact (salg_rec_unique (salg_mult_comm M) (salg_iota M) idmap (fun _ => idpath) x). Qed.

End Examples.
