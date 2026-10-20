(** The tensor product of free modules of finite rank is free with the
    product rank. Over a commutative ring [R], a homomorphism out of
    [Rᵐ ⊗ Rⁿ] is determined by its values on the pure tensors
    [eᵢ ⊗ eⱼ] of basis vectors, since it is determined on [u ⊗ eⱼ] by
    its values on the basis of [Rᵐ], and then on [u ⊗ w] by its values
    on the basis of [Rⁿ]. Indexing [Fin m × Fin n] by [Fin (m n)] through
    [equiv_fin_mul], the bilinear map [(u, w) ↦ (u i w j)₍ᵢ,ⱼ₎] induces
    [Rᵐ ⊗ Rⁿ -> Rᵐⁿ], sending [eᵢ ⊗ eⱼ] to the basis vector at [(i, j)];
    the homomorphism out of [Rᵐⁿ] sending that basis vector back to
    [eᵢ ⊗ eⱼ] is its inverse.

    Original. Mathlib [Basis.tensorProduct] and
    [TensorProduct.finrank_tensorProduct] read for the statement shapes;
    no code is ported.

    Contents:
    1. Homomorphisms out of [Rᵐ ⊗ Rⁿ]
    2. The Kronecker delta on pairs
    3. The isomorphism [Rᵐ ⊗ Rⁿ ≃ Rᵐⁿ]
    4. Examples

    Layer: Tensor.
    Dependencies: TensorRec, TensorProduct; Algebra CRingTactic,
    CRingNormal, Bilinear, FreeModuleRec,
    FreeModule, ModuleHom, Module; Combinatorics FinArith; Hierarchy
    Operations, Notations, Monoid, Ring; HoTT Basics, Types,
    Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import FinArith.
From Quince.Algebra Require Import CRingNormal CRingTactic Module ModuleHom Bilinear FreeModule
  FreeModuleRec.
From Quince.Tensor Require Import TensorProduct TensorRec.

Local Open Scope hierarchy_scope.

Section TensorFree.

  Context `{Funext} {R : Type} `{IsCommutativeRing R} (m n : nat).

  Local Notation T := (tensor_carrier (R := R) (fvec (R := R) m) (fvec (R := R) n)).
  Local Notation e := (equiv_fin_mul m n).

  (** * 1. Homomorphisms out of [Rᵐ ⊗ Rⁿ] *)

  Theorem tensor_fvec_hom_ext {P : Type} `{Plus P, Zero P, Neg P, Scalar R P} `{!IsLeftModule R P}
    (h h' : T -> P) `{!IsModuleHom (R := R) h} `{!IsModuleHom (R := R) h'}
    (b : forall i j, h (tmul (fbasis m i) (fbasis n j)) = h' (tmul (fbasis m i) (fbasis n j)))
    (x : T) : h x = h' x.
  Proof.
    refine (tensor_hom_ext h h' (fun u w => _) x).
    assert (hj : forall j u, h (tmul u (fbasis n j)) = h' (tmul u (fbasis n j))).
    { intros j u'.
      exact (fvec_hom_ext m (fun u => h (tmul u (fbasis n j))) (fun u => h' (tmul u (fbasis n j)))
               (fun i => b i j) u'). }
    exact (fvec_hom_ext n (fun w => h (tmul u w)) (fun w => h' (tmul u w)) (fun j => hj j u) w).
  Qed.

  (** * 2. The Kronecker delta on pairs *)

  Lemma kronecker_pair (i i' : Fin m) (j j' : Fin n)
    : kronecker m i i' * kronecker n j j' = kronecker (m * n) (e (i, j)) (e (i', j')).
  Proof.
    destruct (dec_paths i i') as [p | p]; [destruct (dec_paths j j') as [q | q] |].
    - destruct p, q. rewrite !kronecker_refl. exact (monoid_unit_r (op := mult) _).
    - rewrite (kronecker_neq n j j' q), ring_mult_0_r. symmetry. apply kronecker_neq.
      intro r. exact (q (ap snd (equiv_inj e r))).
    - rewrite (kronecker_neq m i i' p), ring_mult_0_l. symmetry. apply kronecker_neq.
      intro r. exact (p (ap fst (equiv_inj e r))).
  Qed.

  (** * 3. The isomorphism [Rᵐ ⊗ Rⁿ ≃ Rᵐⁿ] *)

  Definition tensor_fvec_pair (u : fvec m) (w : fvec n) : fvec (m * n)
    := fun k => u (fst (e^-1 k)) * w (snd (e^-1 k)).

  Example tensor_fvec_pair_at (u : fvec m) (w : fvec n) (k : Fin (m * n))
    : tensor_fvec_pair u w k = u (fst (e^-1 k)) * w (snd (e^-1 k)) := idpath.

  Global Instance isbilinear_tensor_fvec_pair : IsBilinear (R := R) tensor_fvec_pair.
  Proof.
    constructor; intros; apply path_forall; intro k; unfold tensor_fvec_pair;
      set (a := fst (e^-1 k)); set (c := snd (e^-1 k)).
    - change ((u a + v a) * w c = u a * w c + v a * w c). cring_paths.
    - change ((r * u a) * w c = r * (u a * w c)). cring_paths.
    - change (u a * (v c + w c) = u a * v c + u a * w c). cring_paths.
    - change (u a * (r * w c) = r * (u a * w c)). cring_paths.
  Qed.

  Definition tensor_fvec_to : T -> fvec (m * n) := tensor_rec tensor_fvec_pair.

  Global Instance ismodulehom_tensor_fvec_to : IsModuleHom (R := R) tensor_fvec_to
    := ismodulehom_tensor_rec _.

  Definition tensor_fvec_of : fvec (m * n) -> T
    := fvec_rec (m * n) (fun k => tmul (fbasis m (fst (e^-1 k))) (fbasis n (snd (e^-1 k)))).

  Global Instance ismodulehom_tensor_fvec_of : IsModuleHom (R := R) tensor_fvec_of
    := ismodulehom_fvec_rec _ _.

  Theorem tensor_fvec_to_basis (i : Fin m) (j : Fin n)
    : tensor_fvec_to (tmul (fbasis m i) (fbasis n j)) = fbasis (m * n) (e (i, j)).
  Proof.
    unfold tensor_fvec_to. rewrite tensor_rec_tmul. apply path_forall; intro k.
    unfold tensor_fvec_pair, fbasis. refine (kronecker_pair _ _ _ _ @ _).
    exact (ap (fun k' => kronecker (m * n) k' (e (i, j))) (eisretr e k)).
  Qed.

  Theorem tensor_fvec_of_basis (i : Fin m) (j : Fin n)
    : tensor_fvec_of (fbasis (m * n) (e (i, j))) = tmul (fbasis m i) (fbasis n j).
  Proof.
    unfold tensor_fvec_of. rewrite fvec_rec_basis. rewrite (eissect e (i, j)). reflexivity.
  Qed.

  Theorem tensor_fvec_to_of (v : fvec (m * n)) : tensor_fvec_to (tensor_fvec_of v) = v.
  Proof.
    refine (fvec_hom_ext (m * n) (fun v => tensor_fvec_to (tensor_fvec_of v)) idmap (fun k => _) v).
    refine (transport (fun k => tensor_fvec_to (tensor_fvec_of (fbasis (m * n) k)) = fbasis (m * n) k)
              (eisretr e k) _).
    exact (ap tensor_fvec_to (tensor_fvec_of_basis (fst (e^-1 k)) (snd (e^-1 k)))
           @ tensor_fvec_to_basis _ _).
  Qed.

  Theorem tensor_fvec_of_to (x : T) : tensor_fvec_of (tensor_fvec_to x) = x.
  Proof.
    refine (tensor_fvec_hom_ext (fun x => tensor_fvec_of (tensor_fvec_to x)) idmap (fun i j => _) x).
    exact (ap tensor_fvec_of (tensor_fvec_to_basis i j) @ tensor_fvec_of_basis i j).
  Qed.

  Definition tensor_fvec_equiv : T <~> fvec (m * n)
    := equiv_adjointify tensor_fvec_to tensor_fvec_of tensor_fvec_to_of tensor_fvec_of_to.

  Global Instance ismodulehom_tensor_fvec_equiv : IsModuleHom (R := R) tensor_fvec_equiv
    := ismodulehom_tensor_fvec_to.

  Theorem tensor_fvec_tmul_at (u : fvec m) (w : fvec n) (i : Fin m) (j : Fin n)
    : tensor_fvec_equiv (tmul u w) (e (i, j)) = u i * w j.
  Proof.
    exact (ap10 (tensor_rec_tmul tensor_fvec_pair u w) (e (i, j))
           @ ap (fun p => u (fst p) * w (snd p)) (eissect e (i, j))).
  Qed.

End TensorFree.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} {R : Type} `{IsCommutativeRing R} (m n : nat).

  (** The inverse sends the basis vector at an index to the pure tensor
      of basis vectors at its two coordinates. *)
  Example tensor_fvec_of_at (v : fvec (R := R) (m * n))
    : tensor_fvec_of m n v
      = fvec_rec (m * n) (fun k => tmul (fbasis m (fst ((equiv_fin_mul m n)^-1 k)))
                                        (fbasis n (snd ((equiv_fin_mul m n)^-1 k)))) v
    := idpath.

  (** A pure tensor of basis vectors goes to a basis vector of [Rᵐⁿ]. *)
  Example tensor_fvec_equiv_basis (i : Fin m) (j : Fin n)
    : tensor_fvec_equiv (R := R) m n (tmul (fbasis m i) (fbasis n j))
      = fbasis (m * n) (equiv_fin_mul m n (i, j))
    := tensor_fvec_to_basis m n i j.

  (** The coordinate of [u ⊗ eⱼ] at [(i, j)] is the [i]-th coordinate of [u]. *)
  Example tensor_fvec_tmul_basis_r (u : fvec (R := R) m) (i : Fin m) (j : Fin n)
    : tensor_fvec_equiv m n (tmul u (fbasis n j)) (equiv_fin_mul m n (i, j)) = u i.
  Proof.
    refine (tensor_fvec_tmul_at m n u _ i j @ _). unfold fbasis. rewrite kronecker_refl.
    exact (monoid_unit_r (op := mult) _).
  Qed.

End Examples.
