(** The universal property of the exterior algebra. For a left module
    [M] over a commutative ring [R], an [R]-algebra [A] and a linear map
    [f : M -> A] with [f u * f u = 0] for every [u], there is exactly one
    algebra homomorphism [Λ(M) -> A] whose composite with [ι] is [f]. It
    is induced from the tensor algebra's homomorphism [T(M) -> A], which
    sends each square [ι u ι u] to [f u f u = 0], so the ideal they
    generate lies in its kernel. Uniqueness is the tensor algebra's,
    read through the projection.

    Original, over [Tensor/ExteriorAlgebra] and [TensorAlgebraRec];
    Mathlib [ExteriorAlgebra.lift] (from [CliffordAlgebra.lift] at the
    zero quadratic form) and [ExteriorAlgebra.hom_ext] read for the
    statement shapes.

    Contents:
    1. The squares vanish
    2. The induced homomorphism
    3. Uniqueness
    4. Examples

    Layer: Tensor.
    Dependencies: ExteriorAlgebra, TensorAlgebraRec, TensorAlgebra;
    Algebra AlgebraOver, QuotientRing, IdealGenerated, Ideal,
    KernelImage, RingHom, ModuleHom, Module; Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Truncations.Core,
    Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module ModuleHom RingHom KernelImage Ideal IdealGenerated QuotientRing
  AlgebraOver.
From Quince.Tensor Require Import TensorAlgebra TensorAlgebraRec ExteriorAlgebra.

Local Open Scope hierarchy_scope.

Section ExteriorAlgebraRec.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar R A} `{!IsAlgebra R A}
    (f : M -> A) `{!IsModuleHom (R := R) f} (f_sq : forall u, f u * f u = 0).

  Local Notation T := (talg_carrier (R := R) M).
  Local Notation E := (ealg_carrier (R := R) M).

  (** * 1. The squares vanish *)

  Lemma talg_rec_ealg_ideal (x : T) (hx : ealg_ideal M x) : talg_rec f x = 0.
  Proof.
    refine (ideal_generated_rec (ealg_rels M) (kernel (eB := 0) (talg_rec f)) (fun z hz => _) x hx).
    strip_truncations. destruct hz as [u p]. destruct p.
    change (talg_rec f (talg_iota M u * talg_iota M u) = 0).
    rewrite (ringhom_mult (talg_rec f)), (talg_rec_iota f).
    exact (f_sq u).
  Qed.

  (** * 2. The induced homomorphism *)

  Definition ealg_rec : E -> A := qr_rec (ealg_ideal M) (talg_rec f) talg_rec_ealg_ideal.

  Global Instance isringhom_ealg_rec : IsRingHom ealg_rec := isringhom_qr_rec _ _ _.

  Global Instance ismodulehom_ealg_rec : IsModuleHom (R := R) ealg_rec.
  Proof.
    constructor.
    - exact (ringhom_plus ealg_rec).
    - intro r. srapply Quotient_ind_hprop. intro x. exact (modulehom_scalar (talg_rec f) r x).
  Qed.

  Theorem ealg_rec_class (x : T) : ealg_rec (ealg_class M x) = talg_rec f x.
  Proof. reflexivity. Qed.

  Theorem ealg_rec_iota (u : M) : ealg_rec (ealg_iota M u) = f u.
  Proof. exact (talg_rec_iota f u). Qed.

  (** * 3. Uniqueness *)

  Theorem ealg_rec_unique (g : E -> A) `{!IsRingHom g} `{!IsModuleHom (R := R) g}
    (h : forall u, g (ealg_iota M u) = f u) (x : E) : g x = ealg_rec x.
  Proof.
    refine (qr_rec_unique (ealg_ideal M) (talg_rec f) talg_rec_ealg_ideal g (fun t => _) x).
    exact (talg_rec_unique f (fun t => g (ealg_class M t)) h t).
  Qed.

End ExteriorAlgebraRec.

(** Two algebra homomorphisms out of [Λ(M)] that agree on [ι] agree;
    their common restriction squares to zero because [ι] does. *)
Corollary ealg_hom_ext {R : Type} `{IsCommutativeRing R}
  {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
  {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar R A} `{!IsAlgebra R A}
  (g g' : ealg_carrier (R := R) M -> A) `{!IsRingHom g} `{!IsModuleHom (R := R) g}
  `{!IsRingHom g'} `{!IsModuleHom (R := R) g'}
  (h : forall u, g (ealg_iota M u) = g' (ealg_iota M u)) (x : ealg_carrier (R := R) M)
  : g x = g' x.
Proof.
  pose (f := fun u => g (ealg_iota M u)).
  assert (f_sq : forall u, f u * f u = 0).
  { intro u. unfold f. rewrite <- (ringhom_mult g), (ealg_iota_sq M u). exact (ringhom_zero g). }
  refine (ealg_rec_unique f f_sq g (fun _ => idpath) x @ _).
  exact (ealg_rec_unique f f_sq g' (fun u => (h u)^) x)^.
Qed.

(** * 4. Examples *)

Section Examples.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}.

  (** [ι] itself, whose values square to zero, induces the identity. *)
  Example ealg_rec_iota_id (x : ealg_carrier (R := R) M)
    : ealg_rec (ealg_iota M) (ealg_iota_sq M) x = x.
  Proof. symmetry. exact (ealg_rec_unique (ealg_iota M) (ealg_iota_sq M) idmap (fun _ => idpath) x). Qed.

  (** The induced homomorphism sends [ι u ι v] to [f u f v]. *)
  Example ealg_rec_iota_mult {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar R A}
    `{!IsAlgebra R A} (f : M -> A) `{!IsModuleHom (R := R) f} (f_sq : forall u, f u * f u = 0)
    (u v : M)
    : ealg_rec f f_sq (ealg_iota M u * ealg_iota M v) = f u * f v.
  Proof.
    rewrite (ringhom_mult (ealg_rec f f_sq)).
    exact (ap011 mult (ealg_rec_iota f f_sq u) (ealg_rec_iota f f_sq v)).
  Qed.

End Examples.
