(** The universal property of the tensor algebra. For a left module [M]
    over a commutative ring [R], an [R]-algebra [A] and a linear map
    [f : M -> A], there is exactly one algebra homomorphism
    [T(M) -> A] whose composite with [ι] is [f]. It is induced from the
    free algebra's homomorphism [R⟨M⟩ -> A], which sends a word to the
    product of the images of its letters: by linearity of [f] and the
    distributive and scalar laws of [A], it vanishes on each
    multilinearity relation, so on the ideal they generate, which lies in
    its kernel. Uniqueness is the free algebra's, read through the
    projection.

    Original, over [Tensor/TensorAlgebra] and [Tensor/FreeAlgebra];
    Mathlib [TensorAlgebra.lift], [TensorAlgebra.ι_comp_lift] and
    [TensorAlgebra.lift_unique] read for the statement shapes.

    Contents:
    1. The relations vanish
    2. The induced homomorphism
    3. Uniqueness
    4. Examples

    Layer: Tensor.
    Dependencies: TensorAlgebra, FreeAlgebra, FreeModuleOn; Algebra
    AlgebraOver, IdealGenerated, Ideal, KernelImage, QuotientRing,
    RingHom, ModuleHom, Module; Hierarchy Operations, Notations, Monoid,
    Ring; HoTT Basics, Types, Truncations.Core, Colimits.Quotient,
    Spaces.List.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module ModuleHom RingHom KernelImage Ideal IdealGenerated QuotientRing
  AlgebraOver.
From Quince.Tensor Require Import FreeModuleOn FreeAlgebra TensorAlgebra.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section TensorAlgebraRec.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar R A} `{!IsAlgebra R A}
    (f : M -> A) `{!IsModuleHom (R := R) f}.

  Local Notation F := (fm_carrier (R := R) (list M)).
  Local Notation T := (talg_carrier (R := R) M).

  (** * 1. The relations vanish *)

  Lemma fa_rec_talg_rel (y : talg_rel M) : fa_rec M f (talg_rel_elem M y) = 0.
  Proof.
    destruct y as [w u v w' | w r u w']; cbn.
    - rewrite (modulehom_plus (fa_rec M f)), (modulehom_neg (R := R) (fa_rec M f)),
        (modulehom_plus (fa_rec M f)), !(fa_rec_word M f), !(word_prod_app M f). cbn.
      rewrite (modulehom_plus f), ring_distr_r, ring_distr_l. exact (group_inv_r _).
    - rewrite (modulehom_plus (fa_rec M f)), (modulehom_neg (R := R) (fa_rec M f)),
        (modulehom_scalar (fa_rec M f)), !(fa_rec_word M f), !(word_prod_app M f). cbn.
      rewrite (modulehom_scalar f), <- algebra_scalar_mult_l, <- algebra_scalar_mult_r.
      exact (group_inv_r _).
  Qed.

  Lemma fa_rec_talg_ideal (x : F) (hx : talg_ideal M x) : fa_rec M f x = 0.
  Proof.
    refine (ideal_generated_rec (talg_rels M) (kernel (eB := 0) (fa_rec M f)) (fun z hz => _) x hx).
    strip_truncations. destruct hz as [y p]. destruct p. exact (fa_rec_talg_rel y).
  Qed.

  (** * 2. The induced homomorphism *)

  Definition talg_rec : T -> A := qr_rec (talg_ideal M) (fa_rec M f) fa_rec_talg_ideal.

  Global Instance isringhom_talg_rec : IsRingHom talg_rec := isringhom_qr_rec _ _ _.

  Global Instance ismodulehom_talg_rec : IsModuleHom (R := R) talg_rec.
  Proof.
    constructor.
    - exact (ringhom_plus talg_rec).
    - intro r. srapply Quotient_ind_hprop. intro x. exact (modulehom_scalar (fa_rec M f) r x).
  Defined.

  Theorem talg_rec_class (x : F) : talg_rec (talg_class M x) = fa_rec M f x.
  Proof. reflexivity. Qed.

  Theorem talg_rec_iota (u : M) : talg_rec (talg_iota M u) = f u.
  Proof. exact (fa_rec_letter M f u). Qed.

  (** * 3. Uniqueness *)

  Theorem talg_rec_unique (g : T -> A) `{!IsRingHom g} `{!IsModuleHom (R := R) g}
    (h : forall u, g (talg_iota M u) = f u) (x : T) : g x = talg_rec x.
  Proof.
    refine (qr_rec_unique (talg_ideal M) (fa_rec M f) fa_rec_talg_ideal g (fun y => _) x).
    exact (fa_rec_unique M f (fun y => g (talg_class M y)) h y).
  Qed.

End TensorAlgebraRec.

Corollary talg_hom_ext {R : Type} `{IsCommutativeRing R}
  {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
  {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar R A} `{!IsAlgebra R A}
  (g g' : talg_carrier (R := R) M -> A) `{!IsRingHom g} `{!IsModuleHom (R := R) g}
  `{!IsRingHom g'} `{!IsModuleHom (R := R) g'}
  (h : forall u, g (talg_iota M u) = g' (talg_iota M u)) (x : talg_carrier (R := R) M)
  : g x = g' x.
Proof.
  refine (talg_rec_unique (fun u => g (talg_iota M u)) g (fun _ => idpath) x @ _).
  exact (talg_rec_unique (fun u => g (talg_iota M u)) g' (fun u => (h u)^) x)^.
Qed.

(** * 4. Examples *)

Section Examples.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar R A} `{!IsAlgebra R A}
    (f : M -> A) `{!IsModuleHom (R := R) f}.

  (** The class of a word goes to the product of the images of its
      letters. *)
  Example talg_rec_word (u v : M) : talg_rec f (talg_word M (u :: v :: nil)) = f u * (f v * 1)
    := fa_rec_word M f (u :: v :: nil).

  (** [ι] itself induces the identity. *)
  Example talg_rec_iota_id (x : talg_carrier (R := R) M) : talg_rec (talg_iota M) x = x.
  Proof. symmetry. exact (talg_rec_unique (talg_iota M) idmap (fun _ => idpath) x). Qed.

End Examples.
