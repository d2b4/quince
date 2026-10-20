(** The tensor product of two modules. Over a commutative ring [R], the
    tensor product of modules [M] and [N] is the free module on [M × N]
    ([Tensor/FreeModuleOn]) divided by the submodule of bilinearity
    relations: the image of the homomorphism from the free module on the
    relations, sending each to the difference of its two sides, as
    [(u + v) ⊗ w - (u ⊗ w + v ⊗ w)]. The pure tensor [u ⊗ w] is the
    class of the generator [(u, w)]; the relations hold in the quotient,
    so [⊗] is bilinear, and vanishes when either factor is zero.

    Re-proved from Coq-HoTT Algebra.AbGroups.TensorProduct
    ([family_biadditive_pairs], [subgroup_biadditive_pairs],
    [ab_tensor_prod], [tensor], [tensor_dist_l], [tensor_dist_r],
    [tensor_neg_l], [tensor_neg_r], [tensor_zero_l], [tensor_zero_r],
    [isbiadditive_tensor]; the module names no author) onto the Quince
    tower: modules over a commutative ring in place of abelian groups,
    so the relations also move scalars across [⊗]; the relations the
    image of a homomorphism from a free module, in place of the subgroup
    a family generates; Mathlib [LinearAlgebra.TensorProduct] read for
    the statement shapes.

    Contents:
    1. The relations
    2. The tensor product and pure tensors
    3. Bilinearity
    4. Examples

    Layer: Tensor.
    Dependencies: FreeModuleOnRec, FreeModuleOn; Algebra Bilinear,
    QuotientModule, Submodule, KernelImage, ModuleHom, Module; Hierarchy
    Operations, Notations, Monoid, Ring; HoTT Basics, Types,
    Truncations.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module ModuleHom KernelImage Submodule QuotientModule Bilinear.
From Quince.Tensor Require Import FreeModuleOn FreeModuleOnRec.

Local Open Scope hierarchy_scope.

(** In an abelian group, [x - y = 0] gives [x = y]. *)
Lemma eq_of_minus_zero {A : Type} `{Plus A, Zero A, Neg A} `{!IsAbGroup (A := A) plus zero neg}
  (x y : A) (p : x - y = 0) : x = y.
Proof.
  pose proof (group_inv_unique (op := plus) (unit := zero) (inv := neg) x (- y) p) as q.
  exact ((group_inv_inv (op := plus) (unit := zero) (inv := neg) y)^ @ ap neg q
         @ group_inv_inv (op := plus) (unit := zero) (inv := neg) x)^.
Qed.

(** * 1. The relations *)

Section TensorProduct.

  Context {R : Type} `{IsCommutativeRing R}
    (M : Type) `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    (N : Type) `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}.

  Local Notation F := (fm_carrier (R := R) (M * N)).
  Local Notation g u w := (fm_gen (R := R) (M * N) (u, w)).

  (** The four bilinearity relations, one for each argument and each operation. *)
  Inductive tensor_rel : Type :=
    | trel_plus_l (u v : M) (w : N)
    | trel_plus_r (u : M) (v w : N)
    | trel_scalar_l (r : R) (u : M) (w : N)
    | trel_scalar_r (r : R) (u : M) (w : N).

  (** Each relation as the difference of its two sides. *)
  Definition tensor_rel_elem (x : tensor_rel) : F
    := match x with
       | trel_plus_l u v w => g (u + v) w - (g u w + g v w)
       | trel_plus_r u v w => g u (v + w) - (g u v + g u w)
       | trel_scalar_l r u w => g (scalar r u) w - scalar r (g u w)
       | trel_scalar_r r u w => g u (scalar r w) - scalar r (g u w)
       end.

  Definition tensor_rels : F -> Type := image (fm_rec (R := R) tensor_rel tensor_rel_elem).

  Global Instance issubmodule_tensor_rels : IsSubmodule (R := R) tensor_rels := issubmodule_image _.

  (** * 2. The tensor product and pure tensors *)

  Definition tensor_carrier : Type := qm_carrier tensor_rels.

  Global Instance plus_tensor : Plus tensor_carrier := plus_qm tensor_rels.
  Global Instance zero_tensor : Zero tensor_carrier := zero_qm tensor_rels.
  Global Instance neg_tensor : Neg tensor_carrier := neg_qm tensor_rels.
  Global Instance scalar_tensor : Scalar R tensor_carrier := scalar_qm (R := R) tensor_rels.
  Global Instance isleftmodule_tensor : IsLeftModule R tensor_carrier := isleftmodule_qm (R := R) tensor_rels.

  (** The class of a formal combination of pairs. *)
  Definition tensor_class : F -> tensor_carrier := qm_class tensor_rels.

  Global Instance ismodulehom_tensor_class : IsModuleHom (R := R) tensor_class
    := ismodulehom_qm_class tensor_rels.

  Definition tmul (u : M) (w : N) : tensor_carrier := tensor_class (g u w).

  (** * 3. Bilinearity *)

  Lemma tensor_rel_vanish (x : tensor_rel) : tensor_class (tensor_rel_elem x) = 0.
  Proof.
    apply (qm_class_sub (R := R) tensor_rels). exact (tr (fm_gen (R := R) tensor_rel x; fm_rec_gen _ _ x)).
  Qed.

  (** Two combinations whose difference is a relation have one class. *)
  Lemma tensor_class_eq (a b : F) (x : tensor_rel) (p : tensor_rel_elem x = a - b)
    : tensor_class a = tensor_class b.
  Proof.
    apply eq_of_minus_zero.
    rewrite <- (modulehom_neg (R := R) tensor_class b), <- (modulehom_plus tensor_class a (- b)), <- p.
    exact (tensor_rel_vanish x).
  Qed.

  Global Instance isbilinear_tmul : IsBilinear (R := R) tmul.
  Proof.
    constructor; intros.
    - exact (tensor_class_eq _ _ (trel_plus_l u v w) idpath @ modulehom_plus tensor_class _ _).
    - exact (tensor_class_eq _ _ (trel_scalar_l r u w) idpath @ modulehom_scalar tensor_class _ _).
    - exact (tensor_class_eq _ _ (trel_plus_r u v w) idpath @ modulehom_plus tensor_class _ _).
    - exact (tensor_class_eq _ _ (trel_scalar_r r u w) idpath @ modulehom_scalar tensor_class _ _).
  Defined.

  Lemma tmul_zero_l (w : N) : tmul 0 w = 0.
  Proof. exact (bilinear_zero_l (R := R) tmul w). Qed.

  Lemma tmul_zero_r (u : M) : tmul u 0 = 0.
  Proof. exact (bilinear_zero_r (R := R) tmul u). Qed.

  Lemma tmul_neg_l (u : M) (w : N) : tmul (- u) w = - tmul u w.
  Proof. exact (bilinear_neg_l (R := R) tmul u w). Qed.

  Lemma tmul_neg_r (u : M) (w : N) : tmul u (- w) = - tmul u w.
  Proof. exact (bilinear_neg_r (R := R) tmul u w). Qed.
End TensorProduct.

Arguments tmul {R _ _ _ _ _ _ M _ _ N _ _} u w.


(** * 4. Examples *)

Section Examples.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}.

  Example tmul_class (u : M) (w : N) : tmul (R := R) u w = tensor_class M N (fm_gen (R := R) (M * N) (u, w))
    := idpath.

  (** A scalar moves across [⊗]. *)
  Example tmul_scalar_swap (r : R) (u : M) (w : N)
    : tmul (R := R) (scalar r u) w = tmul u (scalar r w)
    := bilinear_scalar_l tmul r u w @ (bilinear_scalar_r tmul r u w)^.
End Examples.
