(** Associativity of the tensor product. For each [a : A] the map
    [(b, c) ↦ b ⊗ (a ⊗ c)] is bilinear, so it induces a homomorphism
    [B ⊗ C -> B ⊗ (A ⊗ C)]; it is additive and commutes with scalars in
    [a], by induction over pure tensors, so the family induces the twist
    [A ⊗ (B ⊗ C) -> B ⊗ (A ⊗ C)], [a ⊗ (b ⊗ c) ↦ b ⊗ (a ⊗ c)], its own
    inverse by uniqueness twice over. Swapping the inner factors, then
    twisting, then swapping the outer factors sends [a ⊗ (b ⊗ c)] to
    [(a ⊗ b) ⊗ c]: the associator, an isomorphism of modules
    [A ⊗ (B ⊗ C) ≃ (A ⊗ B) ⊗ C].

    Re-proved from Coq-HoTT Algebra.AbGroups.TensorProduct
    ([ab_tensor_prod_twist_map], [ab_tensor_prod_twist_map_tensor],
    [ab_tensor_prod_twist], [ab_tensor_prod_assoc],
    [ab_tensor_prod_assoc_tensor]; the module names no author) onto the
    Quince tower: modules over a commutative ring in place of abelian
    groups, so the twist also commutes with scalars.

    Contents:
    1. The twist
    2. The twist is an involution
    3. The associator
    4. Examples

    Layer: Tensor.
    Dependencies: TensorFunctor, TensorRec, TensorProduct; Algebra AbHom,
    Bilinear, ModuleHom, Module; Hierarchy Operations, Notations, Monoid, Group,
    Ring; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring.
From Quince.Algebra Require Import Module ModuleHom AbHom Bilinear.
From Quince.Tensor Require Import TensorProduct TensorRec TensorFunctor.

Local Open Scope hierarchy_scope.

(** * 1. The twist *)

Section Twist.

  Context {R : Type} `{IsCommutativeRing R}
    {A : Type} `{Plus A, Zero A, Neg A, Scalar R A} `{!IsLeftModule R A}
    {B : Type} `{Plus B, Zero B, Neg B, Scalar R B} `{!IsLeftModule R B}
    {C : Type} `{Plus C, Zero C, Neg C, Scalar R C} `{!IsLeftModule R C}.

  Global Instance isbilinear_twist_pair (a : A)
    : IsBilinear (R := R) (fun (b : B) (c : C) => tmul (R := R) b (tmul (R := R) a c)).
  Proof.
    constructor; intros.
    - exact (bilinear_plus_l tmul _ _ _).
    - exact (bilinear_scalar_l tmul _ _ _).
    - rewrite (bilinear_plus_r tmul a). exact (bilinear_plus_r tmul _ _ _).
    - rewrite (bilinear_scalar_r tmul _ a). exact (bilinear_scalar_r tmul _ _ _).
  Qed.

  (** The twist with [a] held fixed. *)
  Definition twist_at (a : A) : tensor_carrier (R := R) B C -> tensor_carrier (R := R) B (tensor_carrier (R := R) A C)
    := tensor_rec (fun b c => tmul b (tmul a c)).

  Global Instance ismodulehom_twist_at (a : A) : IsModuleHom (R := R) (twist_at a) := ismodulehom_tensor_rec _.

  Lemma twist_at_tmul (a : A) (b : B) (c : C) : twist_at a (tmul b c) = tmul b (tmul a c).
  Proof. exact (tensor_rec_tmul _ b c). Qed.

  Global Instance isbilinear_twist_at : IsBilinear (R := R) twist_at.
  Proof.
    constructor.
    - intros a a'. refine (tensor_ind_hprop _ (fun b c => _) (fun x y p q => _)).
      + rewrite !twist_at_tmul, (bilinear_plus_l tmul a a' c). exact (bilinear_plus_r tmul _ _ _).
      + rewrite (modulehom_plus (twist_at (a + a'))), (modulehom_plus (twist_at a)), (modulehom_plus (twist_at a')), p, q.
        exact (abgroup_interchange _ _ _ _).
    - intros r a. refine (tensor_ind_hprop _ (fun b c => _) (fun x y p q => _)).
      + rewrite !twist_at_tmul, (bilinear_scalar_l tmul r a c). exact (bilinear_scalar_r tmul _ _ _).
      + rewrite (modulehom_plus (twist_at (scalar r a))), (modulehom_plus (twist_at a)), p, q.
        exact (scalar_plus_r _ _ _)^.
    - intros a. exact (modulehom_plus (twist_at a)).
    - intros r a. exact (modulehom_scalar (twist_at a) r).
  Qed.

  Definition tensor_twist
    : tensor_carrier (R := R) A (tensor_carrier (R := R) B C) -> tensor_carrier (R := R) B (tensor_carrier (R := R) A C)
    := tensor_rec twist_at.

  Global Instance ismodulehom_tensor_twist : IsModuleHom (R := R) tensor_twist := ismodulehom_tensor_rec _.

  Theorem tensor_twist_tmul (a : A) (b : B) (c : C)
    : tensor_twist (tmul a (tmul b c)) = tmul b (tmul a c).
  Proof. exact (tensor_rec_tmul _ a _ @ twist_at_tmul a b c). Qed.

  (** Swapping the inner factors, [id ⊗ swap]. *)
  Definition tensor_swap_r
    : tensor_carrier (R := R) A (tensor_carrier (R := R) B C) -> tensor_carrier (R := R) A (tensor_carrier (R := R) C B)
    := tensor_map idmap (tensor_swap (M := B) (N := C)).

  Global Instance ismodulehom_tensor_swap_r : IsModuleHom (R := R) tensor_swap_r := ismodulehom_tensor_map _ _.

  Theorem tensor_swap_r_tmul (a : A) (b : B) (c : C) : tensor_swap_r (tmul a (tmul b c)) = tmul a (tmul c b).
  Proof. unfold tensor_swap_r. rewrite tensor_map_tmul. exact (ap (tmul a) (tensor_swap_tmul b c)). Qed.
End Twist.

(** * 2. The twist is an involution *)

Section TwistTwist.

  Context {R : Type} `{IsCommutativeRing R}
    {A : Type} `{Plus A, Zero A, Neg A, Scalar R A} `{!IsLeftModule R A}
    {B : Type} `{Plus B, Zero B, Neg B, Scalar R B} `{!IsLeftModule R B}
    {C : Type} `{Plus C, Zero C, Neg C, Scalar R C} `{!IsLeftModule R C}.

  Theorem tensor_twist_twist (x : tensor_carrier (R := R) A (tensor_carrier (R := R) B C))
    : tensor_twist (tensor_twist x) = x.
  Proof.
    refine (tensor_hom_ext (fun x => tensor_twist (tensor_twist x)) idmap (fun a y => _) x).
    revert y. refine (tensor_hom_ext (fun y => tensor_twist (tensor_twist (tmul a y))) (tmul a) (fun b c => _)).
    cbn. rewrite !tensor_twist_tmul. reflexivity.
  Qed.

  (** Swapping the inner factors twice changes nothing. *)
  Lemma tensor_swap_r_swap_r (x : tensor_carrier (R := R) A (tensor_carrier (R := R) B C))
    : tensor_swap_r (tensor_swap_r x) = x.
  Proof.
    refine (tensor_hom_ext (fun x => tensor_swap_r (tensor_swap_r x)) idmap (fun a y => _) x).
    revert y. refine (tensor_hom_ext (fun y => tensor_swap_r (tensor_swap_r (tmul a y))) (tmul a) (fun b c => _)).
    cbn. rewrite !tensor_swap_r_tmul. reflexivity.
  Qed.
End TwistTwist.

(** * 3. The associator *)

Section Assoc.

  Context {R : Type} `{IsCommutativeRing R}
    {A : Type} `{Plus A, Zero A, Neg A, Scalar R A} `{!IsLeftModule R A}
    {B : Type} `{Plus B, Zero B, Neg B, Scalar R B} `{!IsLeftModule R B}
    {C : Type} `{Plus C, Zero C, Neg C, Scalar R C} `{!IsLeftModule R C}.

  Local Notation L := (tensor_carrier (R := R) A (tensor_carrier (R := R) B C)).
  Local Notation Rt := (tensor_carrier (R := R) (tensor_carrier (R := R) A B) C).

  (** Unfolding these while matching instances runs away; each has its own instance. *)
  Local Typeclasses Opaque tensor_swap tensor_twist tensor_swap_r.

  Definition tensor_assoc (x : L) : Rt := tensor_swap (tensor_twist (tensor_swap_r x)).

  Definition tensor_assoc_inv (z : Rt) : L := tensor_swap_r (tensor_twist (tensor_swap z)).

  Global Instance ismodulehom_tensor_assoc : IsModuleHom (R := R) tensor_assoc
    := ismodulehom_compose (fun x : L => tensor_twist (tensor_swap_r x)) tensor_swap.

  Global Instance ismodulehom_tensor_assoc_inv : IsModuleHom (R := R) tensor_assoc_inv
    := ismodulehom_compose (fun z : Rt => tensor_twist (tensor_swap z)) tensor_swap_r.

  Theorem tensor_assoc_tmul (a : A) (b : B) (c : C) : tensor_assoc (tmul a (tmul b c)) = tmul (tmul a b) c.
  Proof.
    unfold tensor_assoc. rewrite tensor_swap_r_tmul, tensor_twist_tmul. exact (tensor_swap_tmul _ _).
  Qed.

  Theorem tensor_assoc_inv_tmul (a : A) (b : B) (c : C) : tensor_assoc_inv (tmul (tmul a b) c) = tmul a (tmul b c).
  Proof.
    unfold tensor_assoc_inv. rewrite tensor_swap_tmul, tensor_twist_tmul. exact (tensor_swap_r_tmul _ _ _).
  Qed.

  Theorem tensor_assoc_retr (x : L) : tensor_assoc_inv (tensor_assoc x) = x.
  Proof. unfold tensor_assoc_inv, tensor_assoc. rewrite tensor_swap_swap, tensor_twist_twist. exact (tensor_swap_r_swap_r x). Qed.

  Theorem tensor_assoc_sect (z : Rt) : tensor_assoc (tensor_assoc_inv z) = z.
  Proof. unfold tensor_assoc_inv, tensor_assoc. rewrite tensor_swap_r_swap_r, tensor_twist_twist. exact (tensor_swap_swap z). Qed.

  (** [A ⊗ (B ⊗ C)] and [(A ⊗ B) ⊗ C] are isomorphic modules. *)
  Definition tensor_assoc_equiv : L <~> Rt
    := equiv_adjointify tensor_assoc tensor_assoc_inv tensor_assoc_sect tensor_assoc_retr.
End Assoc.

(** * 4. Examples *)

Section Examples.

  Context {R : Type} `{IsCommutativeRing R}
    {A : Type} `{Plus A, Zero A, Neg A, Scalar R A} `{!IsLeftModule R A}.

  Example twist_at_at (a : A) : twist_at (B := R) (C := R) a = tensor_rec (fun b c => tmul b (tmul a c)) := idpath.

  (** On [R ⊗ (R ⊗ R)] the twist exchanges the first two factors. *)
  Example tensor_twist_ring (r s t : R)
    : tensor_twist (tmul (R := R) r (tmul (R := R) s t)) = tmul s (tmul r t)
    := tensor_twist_tmul r s t.

  Example tensor_assoc_ring (r s t : R)
    : tensor_assoc (tmul (R := R) r (tmul (R := R) s t)) = tmul (tmul r s) t
    := tensor_assoc_tmul r s t.
End Examples.
