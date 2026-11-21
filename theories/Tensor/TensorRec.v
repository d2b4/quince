(** The universal property of the tensor product. A bilinear map
    [f : M -> N -> P] extends from pairs to the free module on [M × N]
    ([Tensor/FreeModuleOnRec]); there each bilinearity relation goes to
    0, so the extension vanishes on the submodule of relations and
    descends to a homomorphism [tensor_rec f] on [M ⊗ N] with
    [tensor_rec f (u ⊗ w) = f u w]. Every element of [M ⊗ N] is a sum of
    pure tensors, so a property closed under sums that holds on pure
    tensors holds everywhere; in particular two homomorphisms agreeing on
    pure tensors are equal, and [tensor_rec f] is the only homomorphism
    through which [f] factors. Applied twice, or three times, the
    uniqueness gives the same for homomorphisms out of [A ⊗ (B ⊗ C)],
    [(A ⊗ B) ⊗ C] and [A ⊗ (B ⊗ (C ⊗ D))] agreeing on the triple or
    quadruple pure tensors.

    Re-proved from Coq-HoTT Algebra.AbGroups.TensorProduct
    ([ab_tensor_prod_rec_helper], [ab_tensor_prod_rec],
    [ab_tensor_prod_ind_hprop], [ab_tensor_prod_ind_homotopy],
    [ab_tensor_prod_ind_homotopy_triple],
    [ab_tensor_prod_ind_homotopy_quad],
    and of [equiv_ab_tensor_prod_rec] only its content, the computation
    rule and uniqueness, not the equivalence of the type of bilinear
    maps with that of homomorphisms; the module names no author) onto
    the Quince tower: bilinear maps of modules in place of biadditive
    maps of abelian groups; induction over formal sums in place of the
    free abelian group's.

    Contents:
    1. The induced homomorphism
    2. Induction over sums of pure tensors
    3. Uniqueness
    4. Induction over triple and quadruple pure tensors
    5. Examples

    Layer: Tensor.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbGroups.TensorProduct; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 857 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module ModuleHom KernelImage QuotientModule Bilinear.
From Quince.Tensor Require Import FreeModuleOn FreeModuleOnRec TensorProduct.

Local Open Scope hierarchy_scope.

(** * 1. The induced homomorphism *)

Section TensorRec.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}
    {P : Type} `{Plus P, Zero P, Neg P, Scalar R P} `{!IsLeftModule R P}.

  Local Notation T := (tensor_carrier (R := R) M N).

  Section Rec.

    Context (f : M -> N -> P) `{!IsBilinear (R := R) f}.

    (** [f] on the free module on [M × N]. *)
    Definition tensor_pair_map : fm_carrier (R := R) (M * N) -> P := fm_rec (M * N) (fun p => f (fst p) (snd p)).

    Lemma tensor_pair_map_gen (u : M) (w : N) : tensor_pair_map (fm_gen (R := R) (M * N) (u, w)) = f u w.
    Proof. exact (fm_rec_gen (M * N) _ (u, w)). Qed.

    Lemma tensor_pair_map_rel (x : tensor_rel (R := R) M N) : tensor_pair_map (tensor_rel_elem M N x) = 0.
    Proof.
      destruct x as [u v w | u v w | r u w | r u w]; cbn;
        rewrite (modulehom_plus tensor_pair_map), (modulehom_neg (R := R) tensor_pair_map);
        rewrite ?(modulehom_plus tensor_pair_map), ?(modulehom_scalar tensor_pair_map), !tensor_pair_map_gen.
      - rewrite (bilinear_plus_l f). exact (group_inv_r _).
      - rewrite (bilinear_plus_r f). exact (group_inv_r _).
      - rewrite (bilinear_scalar_l f). exact (group_inv_r _).
      - rewrite (bilinear_scalar_r f). exact (group_inv_r _).
    Qed.

    Lemma tensor_pair_map_vanish (m : fm_carrier (R := R) (M * N)) (hm : tensor_rels M N m) : tensor_pair_map m = 0.
    Proof.
      unfold tensor_rels, image in hm. strip_truncations. destruct hm as [z p]. destruct p.
      pose (k := fm_rec (R := R) (tensor_rel M N) (tensor_rel_elem M N)).
      refine (fm_hom_ext _ (fun z => tensor_pair_map (k z)) (fun z => scalar 0 (tensor_pair_map (k z)))
                (fun x => _) z @ scalar_zero_l _).
      unfold k. rewrite fm_rec_gen, tensor_pair_map_rel. exact (scalar_zero_r _)^.
    Qed.

    Definition tensor_rec : T -> P := qm_rec (tensor_rels M N) tensor_pair_map tensor_pair_map_vanish.

    Global Instance ismodulehom_tensor_rec : IsModuleHom (R := R) tensor_rec := ismodulehom_qm_rec _ _ _.

    Theorem tensor_rec_tmul (u : M) (w : N) : tensor_rec (tmul u w) = f u w.
    Proof. exact (tensor_pair_map_gen u w). Qed.
  End Rec.

  (** * 2. Induction over sums of pure tensors *)

  Theorem tensor_ind_hprop (Q : T -> Type) `{forall x, IsHProp (Q x)}
    (hin : forall u w, Q (tmul u w)) (hplus : forall x y, Q x -> Q y -> Q (x + y)) (x : T) : Q x.
  Proof.
    revert x; srapply Quotient_ind_hprop; intro m. revert m; srapply Quotient_ind_hprop; intro l.
    change (Q (tensor_class M N (fm_class (M * N) l))).
    induction l as [| [a [u w]] l IH].
    - refine (transport Q _ (hin 0 0)). exact (tmul_zero_l M N 0).
    - rewrite fm_class_cons, (modulehom_plus (tensor_class M N)), (modulehom_scalar (tensor_class M N)).
      apply hplus; [| exact IH].
      exact (transport Q (bilinear_scalar_l tmul a u w) (hin (scalar a u) w)).
  Qed.

  (** * 3. Uniqueness *)

  Theorem tensor_hom_ext (h h' : T -> P) `{!IsModuleHom (R := R) h} `{!IsModuleHom (R := R) h'}
    (e : forall u w, h (tmul u w) = h' (tmul u w)) (x : T) : h x = h' x.
  Proof.
    refine (tensor_ind_hprop (fun x => h x = h' x) e (fun x y p q => _) x).
    rewrite (modulehom_plus h), (modulehom_plus h'), p, q. reflexivity.
  Qed.

  Theorem tensor_rec_unique (f : M -> N -> P) `{!IsBilinear (R := R) f} (h : T -> P) `{!IsModuleHom (R := R) h}
    (e : forall u w, h (tmul u w) = f u w) (x : T) : h x = tensor_rec f x.
  Proof. exact (tensor_hom_ext h (tensor_rec f) (fun u w => e u w @ (tensor_rec_tmul f u w)^) x). Qed.
End TensorRec.

(** * 4. Induction over triple and quadruple pure tensors *)

Section Ext.

  Context {R : Type} `{IsCommutativeRing R}
    {A : Type} `{Plus A, Zero A, Neg A, Scalar R A} `{!IsLeftModule R A}
    {B : Type} `{Plus B, Zero B, Neg B, Scalar R B} `{!IsLeftModule R B}
    {C : Type} `{Plus C, Zero C, Neg C, Scalar R C} `{!IsLeftModule R C}
    {P : Type} `{Plus P, Zero P, Neg P, Scalar R P} `{!IsLeftModule R P}.

  Theorem tensor_hom_ext3_r
    (h h' : tensor_carrier (R := R) A (tensor_carrier (R := R) B C) -> P)
    `{!IsModuleHom (R := R) h} `{!IsModuleHom (R := R) h'}
    (e : forall a b c, h (tmul a (tmul b c)) = h' (tmul a (tmul b c))) x : h x = h' x.
  Proof.
    refine (tensor_hom_ext h h' (fun a y => _) x). revert y.
    (* Given by hand: found by search, these two take seconds each. *)
    pose proof (isbilinear_tmul (R := R) A (tensor_carrier (R := R) B C)).
    pose proof (ismodulehom_bilinear_r (R := R) (tmul (M := A) (N := tensor_carrier (R := R) B C)) a).
    exact (tensor_hom_ext (fun y => h (tmul a y)) (fun y => h' (tmul a y))
             (IsModuleHom0 := ismodulehom_compose (tmul a) h) (IsModuleHom1 := ismodulehom_compose (tmul a) h') (e a)).
  Qed.

  Theorem tensor_hom_ext3_l
    (h h' : tensor_carrier (R := R) (tensor_carrier (R := R) A B) C -> P)
    `{!IsModuleHom (R := R) h} `{!IsModuleHom (R := R) h'}
    (e : forall a b c, h (tmul (tmul a b) c) = h' (tmul (tmul a b) c)) x : h x = h' x.
  Proof.
    refine (tensor_hom_ext h h' (fun y c => _) x). revert y.
    pose proof (isbilinear_tmul (R := R) (tensor_carrier (R := R) A B) C).
    pose proof (ismodulehom_bilinear_l (R := R) (tmul (M := tensor_carrier (R := R) A B) (N := C)) c).
    exact (tensor_hom_ext (fun y => h (tmul y c)) (fun y => h' (tmul y c))
             (IsModuleHom0 := ismodulehom_compose (fun y => tmul y c) h)
             (IsModuleHom1 := ismodulehom_compose (fun y => tmul y c) h') (fun a b => e a b c)).
  Qed.
End Ext.

Section Ext4.

  Context {R : Type} `{IsCommutativeRing R}
    {A : Type} `{Plus A, Zero A, Neg A, Scalar R A} `{!IsLeftModule R A}
    {B : Type} `{Plus B, Zero B, Neg B, Scalar R B} `{!IsLeftModule R B}
    {C : Type} `{Plus C, Zero C, Neg C, Scalar R C} `{!IsLeftModule R C}
    {D : Type} `{Plus D, Zero D, Neg D, Scalar R D} `{!IsLeftModule R D}
    {P : Type} `{Plus P, Zero P, Neg P, Scalar R P} `{!IsLeftModule R P}.

  Theorem tensor_hom_ext4
    (h h' : tensor_carrier (R := R) A (tensor_carrier (R := R) B (tensor_carrier (R := R) C D)) -> P)
    `{!IsModuleHom (R := R) h} `{!IsModuleHom (R := R) h'}
    (e : forall a b c d, h (tmul a (tmul b (tmul c d))) = h' (tmul a (tmul b (tmul c d)))) x
    : h x = h' x.
  Proof.
    refine (tensor_hom_ext h h' (fun a y => _) x). revert y.
    pose proof (isbilinear_tmul (R := R) A (tensor_carrier (R := R) B (tensor_carrier (R := R) C D))).
    pose proof (ismodulehom_bilinear_r (R := R)
                  (tmul (M := A) (N := tensor_carrier (R := R) B (tensor_carrier (R := R) C D))) a).
    exact (tensor_hom_ext3_r (fun y => h (tmul a y)) (fun y => h' (tmul a y))
             (IsModuleHom0 := ismodulehom_compose (tmul a) h) (IsModuleHom1 := ismodulehom_compose (tmul a) h') (e a)).
  Qed.
End Ext4.

(** * 5. Examples *)

Section Examples.

  Context {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}.

  (** [⊗] itself induces the identity. *)
  Example tensor_rec_tmul_id (x : tensor_carrier (R := R) M N) : tensor_rec tmul x = x
    := (tensor_rec_unique tmul idmap (fun u w => idpath) x)^.

  Example tensor_pair_map_at (f : M -> N -> R) `{!IsBilinear (R := R) f}
    : tensor_pair_map f = fm_rec (M * N) (fun p => f (fst p) (snd p))
    := idpath.
End Examples.
