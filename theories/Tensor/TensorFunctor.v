(** Functoriality and symmetry of the tensor product. Homomorphisms
    [f : M -> M'] and [g : N -> N'] induce [f ⊗ g : M ⊗ N -> M' ⊗ N'],
    sending [u ⊗ w] to [f u ⊗ g w], since [(u, w) ↦ f u ⊗ g w] is
    bilinear. The identities induce the identity and composites induce
    composites, each by uniqueness on pure tensors, and pointwise equal
    homomorphisms induce equal maps. The swap
    [M ⊗ N -> N ⊗ M], [u ⊗ w ↦ w ⊗ u], is its own inverse, so the two
    tensor products are isomorphic modules.

    Re-proved from Coq-HoTT Algebra.AbGroups.TensorProduct
    ([functor_ab_tensor_prod], [functor_ab_tensor_prod_id],
    [functor_ab_tensor_prod_compose], [functor2_ab_tensor_prod],
    [ab_tensor_swap], [ab_tensor_swap_swap], and [ab_tensor_swap_natural]
    only for endomorphisms [f : M -> M], [g : N -> N], as an example;
    the module names no author) onto the Quince tower: homomorphisms of
    modules over a commutative ring in place of abelian groups.

    Contents:
    1. The tensor product of two homomorphisms
    2. The swap
    3. Examples

    Layer: Tensor.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbGroups.TensorProduct; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 857 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Ring.
From Quince.Algebra Require Import Module ModuleHom Bilinear.
From Quince.Tensor Require Import TensorProduct TensorRec.

Local Open Scope hierarchy_scope.

(** * 1. The tensor product of two homomorphisms *)

Section TensorMap.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}
    {M' : Type} `{Plus M', Zero M', Neg M', Scalar R M'} `{!IsLeftModule R M'}
    {N' : Type} `{Plus N', Zero N', Neg N', Scalar R N'} `{!IsLeftModule R N'}.

  Definition tensor_map (f : M -> M') (g : N -> N') `{!IsModuleHom (R := R) f} `{!IsModuleHom (R := R) g}
    : tensor_carrier (R := R) M N -> tensor_carrier (R := R) M' N'
    := tensor_rec (fun u w => tmul (f u) (g w)).

  Global Instance ismodulehom_tensor_map (f : M -> M') (g : N -> N') `{!IsModuleHom (R := R) f}
    `{!IsModuleHom (R := R) g} : IsModuleHom (R := R) (tensor_map f g)
    := ismodulehom_tensor_rec _.

  Theorem tensor_map_tmul (f : M -> M') (g : N -> N') `{!IsModuleHom (R := R) f} `{!IsModuleHom (R := R) g}
    (u : M) (w : N) : tensor_map f g (tmul u w) = tmul (f u) (g w).
  Proof. exact (tensor_rec_tmul _ u w). Qed.

End TensorMap.

Section TensorMapLaws.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}
    {M' : Type} `{Plus M', Zero M', Neg M', Scalar R M'} `{!IsLeftModule R M'}
    {N' : Type} `{Plus N', Zero N', Neg N', Scalar R N'} `{!IsLeftModule R N'}
    {M'' : Type} `{Plus M'', Zero M'', Neg M'', Scalar R M''} `{!IsLeftModule R M''}
    {N'' : Type} `{Plus N'', Zero N'', Neg N'', Scalar R N''} `{!IsLeftModule R N''}.

  Theorem tensor_map_idmap (x : tensor_carrier (R := R) M N) : tensor_map idmap idmap x = x.
  Proof. exact (tensor_hom_ext _ idmap (tensor_map_tmul idmap idmap) x). Qed.

  Theorem tensor_map_compose (f : M -> M') (g : N -> N') (f' : M' -> M'') (g' : N' -> N'')
    `{!IsModuleHom (R := R) f} `{!IsModuleHom (R := R) g}
    `{!IsModuleHom (R := R) f'} `{!IsModuleHom (R := R) g'} (x : tensor_carrier (R := R) M N)
    : tensor_map (fun u => f' (f u)) (fun w => g' (g w)) x = tensor_map f' g' (tensor_map f g x).
  Proof.
    refine (tensor_hom_ext _ (fun x => tensor_map f' g' (tensor_map f g x)) (fun u w => _) x).
    rewrite !tensor_map_tmul. reflexivity.
  Qed.

  Theorem tensor_map_ext (f f' : M -> M') (g g' : N -> N') `{!IsModuleHom (R := R) f}
    `{!IsModuleHom (R := R) f'} `{!IsModuleHom (R := R) g} `{!IsModuleHom (R := R) g'}
    (hf : forall u, f u = f' u) (hg : forall w, g w = g' w) (x : tensor_carrier (R := R) M N)
    : tensor_map f g x = tensor_map f' g' x.
  Proof.
    refine (tensor_hom_ext (tensor_map f g) (tensor_map f' g') (fun u w => _) x).
    rewrite !tensor_map_tmul, hf, hg. reflexivity.
  Qed.
End TensorMapLaws.

(** * 2. The swap *)

Section Swap.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}.

  Global Instance isbilinear_tmul_flip : IsBilinear (R := R) (fun (u : M) (w : N) => tmul (R := R) w u).
  Proof.
    constructor; intros.
    - exact (bilinear_plus_r tmul _ _ _).
    - exact (bilinear_scalar_r tmul _ _ _).
    - exact (bilinear_plus_l tmul _ _ _).
    - exact (bilinear_scalar_l tmul _ _ _).
  Qed.

  Definition tensor_swap : tensor_carrier (R := R) M N -> tensor_carrier (R := R) N M
    := tensor_rec (fun u w => tmul w u).

  Global Instance ismodulehom_tensor_swap : IsModuleHom (R := R) tensor_swap := ismodulehom_tensor_rec _.

  Theorem tensor_swap_tmul (u : M) (w : N) : tensor_swap (tmul u w) = tmul w u.
  Proof. exact (tensor_rec_tmul _ u w). Qed.
End Swap.

Section SwapSwap.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}.

  Theorem tensor_swap_swap (x : tensor_carrier (R := R) M N) : tensor_swap (tensor_swap x) = x.
  Proof.
    refine (tensor_hom_ext (fun x => tensor_swap (tensor_swap x)) idmap (fun u w => _) x).
    rewrite !tensor_swap_tmul. reflexivity.
  Qed.

End SwapSwap.

Section SwapEquiv.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}.

  (** [M ⊗ N] and [N ⊗ M] are isomorphic modules. *)
  Definition tensor_swap_equiv : tensor_carrier (R := R) M N <~> tensor_carrier (R := R) N M
    := equiv_adjointify tensor_swap tensor_swap (tensor_swap_swap (M := N) (N := M)) tensor_swap_swap.

  Global Instance ismodulehom_tensor_swap_equiv : IsModuleHom (R := R) tensor_swap_equiv
    := ismodulehom_tensor_swap.
End SwapEquiv.

(** * 3. Examples *)

Section Examples.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}.

  (** The swap is natural: it commutes with [f ⊗ g]. *)
  Example tensor_swap_natural (f : M -> M) (g : N -> N) `{!IsModuleHom (R := R) f} `{!IsModuleHom (R := R) g}
    (x : tensor_carrier (R := R) M N) : tensor_swap (tensor_map f g x) = tensor_map g f (tensor_swap x).
  Proof.
    refine (tensor_hom_ext (fun x => tensor_swap (tensor_map f g x)) (fun x => tensor_map g f (tensor_swap x))
              (fun u w => _) x).
    rewrite tensor_map_tmul, !tensor_swap_tmul, tensor_map_tmul. reflexivity.
  Qed.

  (** Scaling by [r] on the left factor is scaling the tensor. *)
  Example tensor_map_scalar_l (r : R) (u : M) (w : N)
    : tensor_map (scalar r) idmap (tmul (R := R) u w) = scalar r (tmul u w)
    := tensor_map_tmul _ _ u w @ bilinear_scalar_l tmul r u w.
End Examples.
