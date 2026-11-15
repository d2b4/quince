(** The symmetric monoidal structure of the tensor product. Two
    homomorphisms out of [A ⊗ (B ⊗ C)], or out of [(A ⊗ B) ⊗ C], that
    agree on the triple pure tensors are equal, and so are two out of
    [A ⊗ (B ⊗ (C ⊗ D))] that agree on the quadruple ones. With these,
    the swap, the twist, the two unitors and the associator commute with
    the tensor products of any homomorphisms (each is natural), and the
    triangle, pentagon and hexagon identities hold, each checked on
    pure tensors.

    Re-proved from Coq-HoTT Algebra.AbGroups.TensorProduct
    ([ab_tensor_prod_ind_homotopy_triple],
    [ab_tensor_prod_ind_homotopy_quad], [ab_tensor_swap_natural],
    [ab_tensor_prod_twist_natural], the naturality in
    [rightunitor_ab_tensor_prod] and [left_unitor_ab_tensor_prod], the
    naturality of [associator_ab_tensor_prod], [triangle_ab_tensor_prod],
    [pentagon_ab_tensor_prod] and [hexagon_ab_tensor_prod]; the module
    names no author) onto the Quince tower: modules over a commutative
    ring in place of abelian groups, and each law as a pointwise
    equation between homomorphisms, not as an instance of the wild
    categorical classes [NatEquiv], [TriangleIdentity],
    [PentagonIdentity] and [HexagonIdentity]. Upstream proves the
    triangle, pentagon and hexagon in the twist form of
    WildCat.MonoidalTwistConstruction; here they are stated for the
    associator [A ⊗ (B ⊗ C) -> (A ⊗ B) ⊗ C] of [Tensor/TensorAssoc]
    directly, which on pure tensors is the same check.

    Contents:
    1. Induction over triple and quadruple pure tensors
    2. Naturality
    3. The triangle, pentagon and hexagon identities
    4. Examples

    Layer: Tensor.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Ring.
From Quince.Algebra Require Import Module ModuleHom Bilinear.
From Quince.Tensor Require Import TensorProduct TensorRec TensorFunctor TensorUnit TensorAssoc.

Local Open Scope hierarchy_scope.

(** Searching for a homomorphism instance can unfold these maps, and
    the quotient modules under them, while trying instances such as
    [ismodulehom_bilinear_l], whose pattern [fun u => f u w] fits any
    λ-term: seconds per goal once [Tensor/TensorUnit] is loaded, and a
    runaway on the composites below. These maps are opaque to the
    search, and [modhom] builds a composite's instance by
    [ismodulehom_compose] without searching over λ-terms. *)
Local Typeclasses Opaque tensor_unit_l_inv tensor_unit_r_inv tensor_unit_l tensor_unit_r tensor_swap tensor_map
  tensor_rec tmul tensor_twist tensor_assoc tensor_assoc_inv tensor_swap_r twist_at.

Local Ltac modhom :=
  match goal with
  | |- IsModuleHom (fun x => ?g x) => change (IsModuleHom g); exact _
  | |- IsModuleHom (fun x => ?g (@?f x)) =>
      unshelve notypeclasses refine (ismodulehom_compose f g);
      lazymatch goal with |- IsModuleHom _ => idtac | |- _ => exact _ end;
      modhom
  | |- _ => exact _
  end.

(** Apply an extensionality lemma [t], its structure instances found
    first and its homomorphism instances then built by [modhom]; the
    equation on pure tensors is left. *)
Local Tactic Notation "by_ext" uconstr(t) :=
  unshelve notypeclasses refine t;
  lazymatch goal with |- IsModuleHom _ => idtac | |- _ = _ => idtac | |- _ => exact _ end;
  lazymatch goal with |- IsModuleHom _ => modhom | |- _ => idtac end.

(** * 1. Induction over triple and quadruple pure tensors *)

Section Ext.

  Context {R : Type} `{IsCommutativeRing R}
    {A : Type} `{Plus A, Zero A, Neg A, Scalar R A} `{!IsLeftModule R A}
    {B : Type} `{Plus B, Zero B, Neg B, Scalar R B} `{!IsLeftModule R B}
    {C : Type} `{Plus C, Zero C, Neg C, Scalar R C} `{!IsLeftModule R C}
    {D : Type} `{Plus D, Zero D, Neg D, Scalar R D} `{!IsLeftModule R D}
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

(** * 2. Naturality *)

Section Natural.

  Context {R : Type} `{IsCommutativeRing R}
    {A : Type} `{Plus A, Zero A, Neg A, Scalar R A} `{!IsLeftModule R A}
    {B : Type} `{Plus B, Zero B, Neg B, Scalar R B} `{!IsLeftModule R B}
    {C : Type} `{Plus C, Zero C, Neg C, Scalar R C} `{!IsLeftModule R C}
    {A' : Type} `{Plus A', Zero A', Neg A', Scalar R A'} `{!IsLeftModule R A'}
    {B' : Type} `{Plus B', Zero B', Neg B', Scalar R B'} `{!IsLeftModule R B'}
    {C' : Type} `{Plus C', Zero C', Neg C', Scalar R C'} `{!IsLeftModule R C'}
    (f : A -> A') (g : B -> B') (h : C -> C')
    `{!IsModuleHom (R := R) f} `{!IsModuleHom (R := R) g} `{!IsModuleHom (R := R) h}.

  (** The swap commutes with [f ⊗ g]. *)
  Theorem tensor_swap_map (x : tensor_carrier (R := R) A B)
    : tensor_swap (tensor_map f g x) = tensor_map g f (tensor_swap x).
  Proof.
    by_ext (tensor_hom_ext (fun x => tensor_swap (tensor_map f g x)) (fun x => tensor_map g f (tensor_swap x))
              (fun a b => _) x).
    cbn beta.
    rewrite (tensor_map_tmul f g a b), (tensor_swap_tmul (f a) (g b)), (tensor_swap_tmul a b).
    exact (tensor_map_tmul g f b a)^.
  Qed.

  Theorem tensor_twist_map (x : tensor_carrier (R := R) A (tensor_carrier (R := R) B C))
    : tensor_twist (tensor_map f (tensor_map g h) x) = tensor_map g (tensor_map f h) (tensor_twist x).
  Proof.
    by_ext (tensor_hom_ext3_r (fun x => tensor_twist (tensor_map f (tensor_map g h) x))
              (fun x => tensor_map g (tensor_map f h) (tensor_twist x)) (fun a b c => _) x).
    cbn beta.
    rewrite (tensor_map_tmul f (tensor_map g h) a (tmul b c)), (tensor_map_tmul g h b c).
    rewrite (tensor_twist_tmul (f a) (g b) (h c)), (tensor_twist_tmul a b c).
    rewrite (tensor_map_tmul g (tensor_map f h) b (tmul a c)), (tensor_map_tmul f h a c).
    reflexivity.
  Qed.

  Theorem tensor_unit_l_map (x : tensor_carrier (R := R) R A)
    : f (tensor_unit_l x) = tensor_unit_l (tensor_map idmap f x).
  Proof.
    by_ext (tensor_hom_ext (fun x => f (tensor_unit_l x)) (fun x => tensor_unit_l (tensor_map idmap f x))
              (fun r a => _) x).
    cbn beta.
    rewrite (tensor_unit_l_tmul r a), (tensor_map_tmul idmap f r a), (tensor_unit_l_tmul (idmap r) (f a)).
    exact (modulehom_scalar f r a).
  Qed.

  Theorem tensor_unit_r_map (x : tensor_carrier (R := R) A R)
    : f (tensor_unit_r x) = tensor_unit_r (tensor_map f idmap x).
  Proof.
    by_ext (tensor_hom_ext (fun x => f (tensor_unit_r x)) (fun x => tensor_unit_r (tensor_map f idmap x))
              (fun a r => _) x).
    cbn beta.
    rewrite (tensor_unit_r_tmul a r), (tensor_map_tmul f idmap a r), (tensor_unit_r_tmul (f a) (idmap r)).
    exact (modulehom_scalar f r a).
  Qed.

  Theorem tensor_assoc_map (x : tensor_carrier (R := R) A (tensor_carrier (R := R) B C))
    : tensor_assoc (tensor_map f (tensor_map g h) x) = tensor_map (tensor_map f g) h (tensor_assoc x).
  Proof.
    by_ext (tensor_hom_ext3_r (fun x => tensor_assoc (tensor_map f (tensor_map g h) x))
              (fun x => tensor_map (tensor_map f g) h (tensor_assoc x)) (fun a b c => _) x).
    cbn beta.
    rewrite (tensor_map_tmul f (tensor_map g h) a (tmul b c)), (tensor_map_tmul g h b c).
    rewrite (tensor_assoc_tmul (f a) (g b) (h c)), (tensor_assoc_tmul a b c).
    rewrite (tensor_map_tmul (tensor_map f g) h (tmul a b) c), (tensor_map_tmul f g a b).
    reflexivity.
  Qed.
End Natural.

(** * 3. The triangle, pentagon and hexagon identities *)

Section Coherence.

  Context {R : Type} `{IsCommutativeRing R}
    {A : Type} `{Plus A, Zero A, Neg A, Scalar R A} `{!IsLeftModule R A}
    {B : Type} `{Plus B, Zero B, Neg B, Scalar R B} `{!IsLeftModule R B}
    {C : Type} `{Plus C, Zero C, Neg C, Scalar R C} `{!IsLeftModule R C}
    {D : Type} `{Plus D, Zero D, Neg D, Scalar R D} `{!IsLeftModule R D}.

  (** [A ⊗ (R ⊗ B) -> (A ⊗ R) ⊗ B -> A ⊗ B] is [id ⊗ λ]. *)
  Theorem tensor_triangle (x : tensor_carrier (R := R) A (tensor_carrier (R := R) R B))
    : tensor_map tensor_unit_r idmap (tensor_assoc x) = tensor_map idmap tensor_unit_l x.
  Proof.
    by_ext (tensor_hom_ext3_r (fun x => tensor_map tensor_unit_r idmap (tensor_assoc x))
              (tensor_map idmap tensor_unit_l) (fun a r b => _) x).
    cbn beta.
    rewrite (tensor_assoc_tmul a r b), (tensor_map_tmul tensor_unit_r idmap (tmul a r) b).
    rewrite (tensor_unit_r_tmul a r), (tensor_map_tmul idmap tensor_unit_l a (tmul r b)).
    rewrite (tensor_unit_l_tmul r b).
    exact (bilinear_scalar_l tmul r a b @ (bilinear_scalar_r tmul r a b)^).
  Qed.

  (** The two ways from [A ⊗ (B ⊗ (C ⊗ D))] to [((A ⊗ B) ⊗ C) ⊗ D]. *)
  Theorem tensor_pentagon
    (x : tensor_carrier (R := R) A (tensor_carrier (R := R) B (tensor_carrier (R := R) C D)))
    : tensor_assoc (tensor_assoc x)
      = tensor_map tensor_assoc idmap (tensor_assoc (tensor_map idmap tensor_assoc x)).
  Proof.
    by_ext (tensor_hom_ext4 (fun x => tensor_assoc (tensor_assoc x))
              (fun x => tensor_map tensor_assoc idmap (tensor_assoc (tensor_map idmap tensor_assoc x)))
              (fun a b c d => _) x).
    cbn beta.
    rewrite (tensor_assoc_tmul a b (tmul c d)), (tensor_assoc_tmul (tmul a b) c d).
    rewrite (tensor_map_tmul idmap tensor_assoc a (tmul b (tmul c d))), (tensor_assoc_tmul b c d).
    rewrite (tensor_assoc_tmul (idmap a) (tmul b c) d).
    rewrite (tensor_map_tmul tensor_assoc idmap (tmul (idmap a) (tmul b c)) d).
    rewrite (tensor_assoc_tmul (idmap a) b c).
    reflexivity.
  Qed.

  (** The two ways from [A ⊗ (B ⊗ C)] to [(C ⊗ A) ⊗ B]. *)
  Theorem tensor_hexagon (x : tensor_carrier (R := R) A (tensor_carrier (R := R) B C))
    : tensor_assoc (tensor_swap (tensor_assoc x))
      = tensor_map tensor_swap idmap (tensor_assoc (tensor_map idmap tensor_swap x)).
  Proof.
    by_ext (tensor_hom_ext3_r (fun x => tensor_assoc (tensor_swap (tensor_assoc x)))
              (fun x => tensor_map tensor_swap idmap (tensor_assoc (tensor_map idmap tensor_swap x)))
              (fun a b c => _) x).
    cbn beta.
    rewrite (tensor_assoc_tmul a b c), (tensor_swap_tmul (tmul a b) c), (tensor_assoc_tmul c a b).
    rewrite (tensor_map_tmul idmap tensor_swap a (tmul b c)), (tensor_swap_tmul b c).
    rewrite (tensor_assoc_tmul (idmap a) c b), (tensor_map_tmul tensor_swap idmap (tmul (idmap a) c) b).
    rewrite (tensor_swap_tmul (idmap a) c).
    reflexivity.
  Qed.
End Coherence.

(** * 4. Examples *)

Section Examples.

  Context {R : Type} `{IsCommutativeRing R}
    {A : Type} `{Plus A, Zero A, Neg A, Scalar R A} `{!IsLeftModule R A}.

  (** Scaling the left factor of [R ⊗ A] and then swapping is swapping
      and then scaling the right factor. *)
  Example tensor_swap_map_scale (s : R) (x : tensor_carrier (R := R) R A)
    : tensor_swap (tensor_map (fun u : R => s * u) idmap x) = tensor_map idmap (fun u : R => s * u) (tensor_swap x)
    := tensor_swap_map _ _ x.

  (** On [R ⊗ (R ⊗ R)], the triangle sends [r ⊗ (s ⊗ t)] to [r ⊗ s t]. *)
  Example tensor_triangle_ring (r s t : R)
    : tensor_map tensor_unit_r idmap (tensor_assoc (tmul (R := R) r (tmul (R := R) s t))) = tmul r (s * t).
  Proof.
    rewrite tensor_triangle, (tensor_map_tmul idmap tensor_unit_l r (tmul s t)), (tensor_unit_l_tmul s t).
    reflexivity.
  Qed.
End Examples.
