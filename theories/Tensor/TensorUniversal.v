(** The universal property of the tensor product as an equivalence.
    Being bilinear is a proposition, as being a homomorphism is
    ([LinearAlgebra/LinearMap]). A bilinear map [f : M -> N -> P]
    induces the homomorphism [tensor_rec f] on [M ⊗ N]
    ([Tensor/TensorRec]); a homomorphism [h] on [M ⊗ N] restricts to
    the bilinear map [(u, w) ↦ h (u ⊗ w)]. Restricting [tensor_rec f]
    gives back [f] by the computation rule, and inducing from the
    restriction of [h] gives back [h] by uniqueness, so the type of
    bilinear maps [M -> N -> P] is equivalent to the type of
    homomorphisms [M ⊗ N -> P].

    Re-proved from Coq-HoTT Algebra.AbGroups.TensorProduct
    ([istrunc_isbiadditive], [biadditive_ab_tensor_prod],
    [equiv_ab_tensor_prod_rec]; the module names no author) onto the
    Quince tower: bilinear maps of modules over a commutative ring in
    place of biadditive maps of abelian groups, and maps paired with
    their [IsBilinear] or [IsModuleHom] instance in place of upstream's
    records [Biadditive] and group homomorphisms.

    Contents:
    1. Being bilinear is a proposition
    2. The equivalence
    3. Examples

    Layer: Tensor.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module ModuleHom Bilinear.
From Quince.LinearAlgebra Require Import LinearMap.
From Quince.Tensor Require Import TensorProduct TensorRec.

Local Open Scope hierarchy_scope.

(** * 1. Being bilinear is a proposition *)

Section IsBilinearProp.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}
    {P : Type} `{Plus P, Zero P, Neg P, Scalar R P} `{!IsLeftModule R P}.

  Global Instance ishprop_isbilinear (f : M -> N -> P) : IsHProp (IsBilinear (R := R) f).
  Proof.
    apply hprop_allpath. intros [a b c d] [a' b' c' d'].
    destruct (path_ishprop a a'), (path_ishprop b b'), (path_ishprop c c'), (path_ishprop d d').
    reflexivity.
  Qed.
End IsBilinearProp.

(** * 2. The equivalence *)

Section Universal.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}
    {P : Type} `{Plus P, Zero P, Neg P, Scalar R P} `{!IsLeftModule R P}.

  Local Notation T := (tensor_carrier (R := R) M N).

  (** The bilinear maps [M -> N -> P] and the homomorphisms [M ⊗ N -> P]. *)
  Local Notation Bil := {f : M -> N -> P & IsBilinear (R := R) f}.
  Local Notation Hom := {h : T -> P & IsModuleHom (R := R) h}.

  Definition tensor_rec_bil (fb : Bil) : Hom
    := (tensor_rec fb.1 (IsBilinear0 := fb.2); ismodulehom_tensor_rec fb.1 (IsBilinear0 := fb.2)).

  Definition tensor_restrict (hh : Hom) : Bil
    := (fun u w => hh.1 (tmul u w); isbilinear_compose_l tmul hh.1 (IsModuleHom0 := hh.2)).

  Theorem tensor_restrict_rec (fb : Bil) : tensor_restrict (tensor_rec_bil fb) = fb.
  Proof.
    destruct fb as [f hf]. apply path_sigma_hprop.
    apply path_forall; intro u. apply path_forall; intro w.
    exact (tensor_rec_tmul f (IsBilinear0 := hf) u w).
  Qed.

  Theorem tensor_rec_restrict (hh : Hom) : tensor_rec_bil (tensor_restrict hh) = hh.
  Proof.
    destruct hh as [h hh]. apply path_sigma_hprop. apply path_forall; intro x.
    exact (tensor_rec_unique _ h (IsBilinear0 := isbilinear_compose_l tmul h) (fun u w => idpath) x)^.
  Qed.

  (** The universal property: bilinear maps [M -> N -> P] are
      homomorphisms [M ⊗ N -> P]. *)
  Definition equiv_tensor_rec : Bil <~> Hom
    := equiv_adjointify tensor_rec_bil tensor_restrict tensor_rec_restrict tensor_restrict_rec.

  Theorem equiv_tensor_rec_tmul (fb : Bil) (u : M) (w : N) : (equiv_tensor_rec fb).1 (tmul u w) = fb.1 u w.
  Proof. exact (tensor_rec_tmul fb.1 (IsBilinear0 := fb.2) u w). Qed.
End Universal.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  (** Multiplication induces [r ⊗ s ↦ r s] on [R ⊗ R]. *)
  Example equiv_tensor_rec_mult (r s : R)
    : (equiv_tensor_rec (R := R) (mult; isbilinear_mult)).1 (tmul r s) = r * s
    := equiv_tensor_rec_tmul _ r s.

  (** Restricting a homomorphism is precomposing [⊗]. *)
  Example tensor_restrict_at (h : tensor_carrier (R := R) R R -> R) (hh : IsModuleHom (R := R) h) (r s : R)
    : (tensor_restrict (h; hh)).1 r s = h (tmul r s) := idpath.
End Examples.
