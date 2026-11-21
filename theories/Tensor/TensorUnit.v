(** The ring is a unit for the tensor product. For a module [M] over a
    commutative ring [R], the scalar action [R × M -> M] is bilinear, so
    it induces [R ⊗ M -> M], [r ⊗ m ↦ r m]; its inverse is
    [m ↦ 1 ⊗ m], since [r ⊗ m = (r 1) ⊗ m = r (1 ⊗ m) = 1 ⊗ r m]. So
    [R ⊗ M] and [M] are isomorphic modules, and through the swap so are
    [M ⊗ R] and [M].

    Re-proved from Coq-HoTT Algebra.AbGroups.TensorProduct
    ([ab_tensor_prod_Z_r], [left_unitor_ab_tensor_prod]; the module
    names no author) onto the Quince tower: the ring [R] and its action
    in place of the integers and theirs; upstream proves the right unit
    and gets the left through the swap, here the left unit is proved
    and the right follows through the swap; the isomorphisms only, not
    the naturality of the unitors. Mathlib [TensorProduct.lid] and
    [TensorProduct.rid] at 56a00585 read for the statement shapes.

    Contents:
    1. The left unit
    2. The right unit
    3. Examples

    Layer: Tensor.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbGroups.TensorProduct; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 857 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module ModuleHom Bilinear.
From Quince.Tensor Require Import TensorProduct TensorRec TensorFunctor.

Local Open Scope hierarchy_scope.

Section TensorUnit.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}.

  (** * 1. The left unit *)

  Definition tensor_unit_l : tensor_carrier (R := R) R M -> M := tensor_rec scalar.

  Global Instance ismodulehom_tensor_unit_l : IsModuleHom (R := R) tensor_unit_l := ismodulehom_tensor_rec _.

  Definition tensor_unit_l_inv (m : M) : tensor_carrier (R := R) R M := tmul one m.

  Global Instance ismodulehom_tensor_unit_l_inv : IsModuleHom (R := R) tensor_unit_l_inv
    := ismodulehom_bilinear_r tmul one.

  Theorem tensor_unit_l_tmul (r : R) (m : M) : tensor_unit_l (tmul r m) = scalar r m.
  Proof. exact (tensor_rec_tmul _ r m). Qed.

  Theorem tensor_unit_l_sect (m : M) : tensor_unit_l (tensor_unit_l_inv m) = m.
  Proof. exact (tensor_unit_l_tmul one m @ scalar_one m). Qed.

  Theorem tensor_unit_l_retr (x : tensor_carrier (R := R) R M) : tensor_unit_l_inv (tensor_unit_l x) = x.
  Proof.
    refine (tensor_hom_ext (fun x => tensor_unit_l_inv (tensor_unit_l x)) idmap (fun r m => _) x).
    cbn. rewrite tensor_unit_l_tmul. unfold tensor_unit_l_inv.
    rewrite (bilinear_scalar_r tmul), <- (bilinear_scalar_l tmul).
    exact (ap (fun s => tmul s m) (monoid_unit_r (op := mult) r)).
  Qed.

  Definition tensor_unit_l_equiv : tensor_carrier (R := R) R M <~> M
    := equiv_adjointify tensor_unit_l tensor_unit_l_inv tensor_unit_l_sect tensor_unit_l_retr.

  (** * 2. The right unit *)

  Definition tensor_unit_r (x : tensor_carrier (R := R) M R) : M := tensor_unit_l (tensor_swap x).

  Global Instance ismodulehom_tensor_unit_r : IsModuleHom (R := R) tensor_unit_r
    := ismodulehom_compose tensor_swap tensor_unit_l.

  Definition tensor_unit_r_inv (m : M) : tensor_carrier (R := R) M R := tmul m one.

  Global Instance ismodulehom_tensor_unit_r_inv : IsModuleHom (R := R) tensor_unit_r_inv
    := ismodulehom_bilinear_l tmul one.

  Theorem tensor_unit_r_tmul (m : M) (r : R) : tensor_unit_r (tmul m r) = scalar r m.
  Proof. unfold tensor_unit_r. rewrite tensor_swap_tmul. exact (tensor_unit_l_tmul r m). Qed.

  Theorem tensor_unit_r_sect (m : M) : tensor_unit_r (tensor_unit_r_inv m) = m.
  Proof. exact (tensor_unit_r_tmul m one @ scalar_one m). Qed.

  Theorem tensor_unit_r_retr (x : tensor_carrier (R := R) M R) : tensor_unit_r_inv (tensor_unit_r x) = x.
  Proof.
    refine (tensor_hom_ext (fun x => tensor_unit_r_inv (tensor_unit_r x)) idmap (fun m r => _) x).
    cbn. rewrite tensor_unit_r_tmul. unfold tensor_unit_r_inv.
    rewrite (bilinear_scalar_l tmul), <- (bilinear_scalar_r tmul).
    exact (ap (tmul m) (monoid_unit_r (op := mult) r)).
  Qed.

  Definition tensor_unit_r_equiv : tensor_carrier (R := R) M R <~> M
    := equiv_adjointify tensor_unit_r tensor_unit_r_inv tensor_unit_r_sect tensor_unit_r_retr.
End TensorUnit.

(** * 3. Examples *)

Section Examples.

  Context {R : Type} `{IsCommutativeRing R}.

  (** On [R ⊗ R], the left unit is multiplication. *)
  Example tensor_unit_l_ring (r s : R) : tensor_unit_l (tmul (R := R) r s) = r * s
    := tensor_unit_l_tmul r s.

  Example tensor_unit_l_inv_at (r : R) : tensor_unit_l_inv (R := R) r = tmul one r := idpath.
End Examples.
