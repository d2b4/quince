(** The precategories of semirings, rings and commutative rings, and
    their univalence. Each of the first two is the precategory of
    structures (Categories/Structure) of a standard notion of structure
    on [hset_precategory]: a semiring structure on a set, with the ring
    homomorphisms that keep [0]; a ring structure, with the ring
    homomorphisms. Commutative rings are the full subcategory of rings
    whose multiplication commutes. Under Univalence each is univalent by
    the structure identity principle [isunivalent_structures], the
    identity being a homomorphism from one structure on a set to
    another only when they are equal: the zero and negation of a ring
    are determined by the operations a homomorphism keeps. An
    equivalence that is a homomorphism is an isomorphism, its inverse
    being a homomorphism ([RingHom.isringhom_inverse]); RingTransport's
    paths between rings come from this.

    Re-proved from Coq-HoTT Classes.isomorphisms.rings
    ([iso_same_semirings], [iso_same_rings]) onto Categories/Structure:
    the proof that the identity identifies two structures is upstream's
    proof that an isomorphism does, after induction on the equivalence.
    The HoTT Book: The Univalent Foundations Program, Homotopy Type
    Theory, first edition, section 9.8, theorem 9.8.2.

    Contents:
    1. Semirings
    2. Rings and commutative rings

    Layer: Algebra.
    Dependencies: AlgebraPrecategory, RingHom; Categories Category,
    Iso, Univalent, SigmaCategory, SigmaUnivalent, Structure; Hierarchy
    Operations, Notations, Monoid, Ring, AlgebraStructures; HoTT Basics,
    Types, Universes.HSet.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.HSet.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring AlgebraStructures.
From Quince.Categories Require Import Category Iso Univalent SigmaCategory SigmaUnivalent
  Structure.
From Quince.Algebra Require Import RingHom AlgebraPrecategory.

Local Open Scope hierarchy_scope.

(** * 1. Semirings *)

(** A semiring structure on a type: addition, multiplication, zero and
    one satisfying the laws. *)
Definition semiring_structure_on (X : Type) : Type
  := {pl : Plus X & {ml : Mult X & {zr : Zero X & {un : One X & IsSemiRing X}}}}.

(** A homomorphism of semiring structures: a ring homomorphism that
    keeps [0], which the classes alone do not give for semirings. *)
Definition IsSemiRingStructureHom {A B : Type} (s : semiring_structure_on A)
  (t : semiring_structure_on B) (f : A -> B) : Type
  := @IsRingHom A B s.1 s.2.1 s.2.2.2.1 t.1 t.2.1 t.2.2.2.1 f * (f s.2.2.1 = t.2.2.1).

Section SemiRings.

  Context `{Funext}.

  Definition semiring_structure : NotionOfStructure hset_precategory.
  Proof.
    snapply (Build_NotionOfStructure hset_precategory (fun A => semiring_structure_on A)
               (fun A B f s t => IsSemiRingStructureHom s t f)).
    - intros A B f s t. unfold IsSemiRingStructureHom. exact _.
    - intros A s. exact (isringhom_id, idpath).
    - intros A B C f g s t u [hf zf] [hg zg].
      exact (@isringhom_compose _ _ _ _ _ _ _ _ _ _ _ _ f g hf hg, ap g zf @ zg).
  Defined. (* data: a notion of structure *)

  Global Instance isstandard_semiring_structure : IsStandardStructure semiring_structure.
  Proof.
    intros A [pl [ml [zr [un s]]]] [pl' [ml' [zr' [un' s']]]] [h hz] _; cbn in *.
    assert (pp : pl = pl') by (funext x y; exact (@ringhom_plus _ _ _ _ _ _ _ _ idmap h x y)).
    assert (pm : ml = ml') by (funext x y; exact (@ringhom_mult _ _ _ _ _ _ _ _ idmap h x y)).
    assert (po : un = un') by exact (@ringhom_one _ _ _ _ _ _ _ _ idmap h).
    destruct pp, pm, po, hz.
    apply ap, ap, ap, ap, path_ishprop.
  Qed.

  (** The precategory of semirings. *)
  Definition semiring_precategory : PreCategory
    := precategory_of_structures hset_precategory semiring_structure.

  Definition semiring_object (R : SemiRing) : semiring_precategory
    := (Build_HSet R; (semiring_plus R; (semiring_mult R; (semiring_zero R;
         (semiring_one R; semiring_is_semiring R))))).

  Definition object_semiring (s : semiring_precategory) : SemiRing
    := Build_SemiRing s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.

  Example semiring_precategory_hom (A B : HSet) (s : semiring_structure_on A)
    (t : semiring_structure_on B)
    : @hom semiring_precategory _ (A; s) (B; t) = {f : A -> B & IsSemiRingStructureHom s t f}
    := idpath.

  Example object_semiring_object (R : SemiRing) : object_semiring (semiring_object R) = R
    := idpath.

  (** An equivalence that is a ring homomorphism keeping [0] is an
      isomorphism of semirings. *)
  Definition semiring_structure_iso {A B : HSet} {s : semiring_structure_on A}
    {t : semiring_structure_on B} (e : A <~> B) (h : IsSemiRingStructureHom s t e)
    : @Iso semiring_precategory (A; s) (B; t).
  Proof.
    refine (structure_iso semiring_structure _ e h).
    intros A' B' e' s' t' [h' z']. split.
    - exact (@isringhom_inverse _ _ _ _ _ _ _ _ e' h' _).
    - exact (ap e'^-1 z'^ @ eissect e' _).
  Defined. (* data: an isomorphism *)

End SemiRings.

Theorem isunivalent_semiring_precategory `{Univalence} : IsUnivalent semiring_precategory.
Proof. exact (isunivalent_structures _ _ isunivalent_hset). Qed.

(** * 2. Rings and commutative rings *)

(** A ring structure on a type: addition, multiplication, zero, one and
    negation satisfying the laws. *)
Definition ring_structure_on (X : Type) : Type
  := {pl : Plus X & {ml : Mult X & {zr : Zero X & {un : One X & {ng : Neg X & IsRing X}}}}}.

Section Rings.

  Context `{Funext}.

  (** Ring structures on sets, kept by the ring homomorphisms. *)
  Definition ring_structure : NotionOfStructure hset_precategory
    := Build_NotionOfStructure hset_precategory (fun A => ring_structure_on A)
         (fun A B f s t => @IsRingHom A B s.1 s.2.1 s.2.2.2.1 t.1 t.2.1 t.2.2.2.1 f) _
         (fun A s => isringhom_id)
         (fun A B C f g s t u h k => @isringhom_compose _ _ _ _ _ _ _ _ _ _ _ _ f g h k).

  Global Instance isstandard_ring_structure : IsStandardStructure ring_structure.
  Proof.
    intros A [pl [ml [zr [un [ng s]]]]] [pl' [ml' [zr' [un' [ng' s']]]]] h _; cbn in *.
    assert (pp : pl = pl') by (funext x y; exact (@ringhom_plus _ _ _ _ _ _ _ _ idmap h x y)).
    assert (pm : ml = ml') by (funext x y; exact (@ringhom_mult _ _ _ _ _ _ _ _ idmap h x y)).
    assert (po : un = un') by exact (@ringhom_one _ _ _ _ _ _ _ _ idmap h).
    destruct pp, pm, po.
    assert (pz : zr = zr') by exact (ringhom_zero (A := A) (B := A) idmap).
    destruct pz.
    assert (pn : ng = ng') by (funext x; exact (ringhom_neg (A := A) (B := A) idmap x)).
    destruct pn.
    apply ap, ap, ap, ap, ap, path_ishprop.
  Qed.

  (** The precategory of rings. *)
  Definition ring_precategory : PreCategory
    := precategory_of_structures hset_precategory ring_structure.

  Definition ring_object (R : Ring) : ring_precategory
    := (Build_HSet R; (ring_plus R; (ring_mult R; (ring_zero R; (ring_one R;
         (ring_neg R; ring_is_ring R)))))).

  Definition object_ring (s : ring_precategory) : Ring
    := Build_Ring s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.

  Example ring_precategory_hom (A B : HSet) (s : ring_structure_on A) (t : ring_structure_on B)
    : @hom ring_precategory _ (A; s) (B; t)
      = {f : A -> B & @IsRingHom A B s.1 s.2.1 s.2.2.2.1 t.1 t.2.1 t.2.2.2.1 f}
    := idpath.

  Example object_ring_object (R : Ring) : object_ring (ring_object R) = R := idpath.

  (** An equivalence that is a ring homomorphism is an isomorphism of
      rings. *)
  Definition ring_structure_iso {A B : HSet} {s : ring_structure_on A}
    {t : ring_structure_on B} (e : A <~> B)
    (h : @IsRingHom A B s.1 s.2.1 s.2.2.2.1 t.1 t.2.1 t.2.2.2.1 e)
    : @Iso ring_precategory (A; s) (B; t)
    := structure_iso ring_structure
         (fun A B e s t h => @isringhom_inverse _ _ _ _ _ _ _ _ e h _) e h.

  (** Commutative rings: the full subcategory of rings whose
      multiplication commutes. *)
  Definition ring_object_commutes (s : ring_precategory) : Type
    := forall x y : s.1, s.2.2.1 x y = s.2.2.1 y x.

  Definition cring_precategory : PreCategory
    := full_subcategory ring_precategory ring_object_commutes.

  Definition cring_object (R : CommutativeRing) : cring_precategory
    := ((Build_HSet R; (cring_plus R; (cring_mult R; (cring_zero R; (cring_one R;
         (cring_neg R; cring_ring)))))); cring_mult_comm).

  Definition object_cring (s : cring_precategory) : CommutativeRing
    := Build_CommutativeRing s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2.1 s.1.2.2.2.2.1
         s.1.2.2.2.2.2.1 (Build_IsCommutativeRing _ _ _ _ _ _ s.1.2.2.2.2.2.2 s.2).

  Example object_cring_object (R : CommutativeRing) : object_cring (cring_object R) = R
    := idpath.

  (** A morphism of commutative rings is one of their rings. *)
  Example cring_precategory_hom (R R' : CommutativeRing)
    : @hom cring_precategory _ (cring_object R) (cring_object R')
      = @hom ring_precategory _ (cring_object R).1 (cring_object R').1
    := idpath.

  (** The two-element commutative ring as an object: its multiplication
      is conjunction. *)
  Example cring_object_bool : (cring_object bool_commutative_ring).1.2.2.1 true false = false
    := idpath.

End Rings.

Theorem isunivalent_ring_precategory `{Univalence} : IsUnivalent ring_precategory.
Proof. exact (isunivalent_structures _ _ isunivalent_hset). Qed.

Theorem isunivalent_cring_precategory `{Univalence} : IsUnivalent cring_precategory.
Proof. exact (isunivalent_full_subcategory _ _ isunivalent_ring_precategory). Qed.
