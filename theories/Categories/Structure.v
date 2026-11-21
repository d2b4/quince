(** The structure identity principle. A notion of structure over a
    precategory [X] is a family [P] of structures on its objects with,
    for each morphism, a proposition saying it is a homomorphism between
    two structures, closed under identities and composites (the HoTT
    Book's definition 9.8.1). The homomorphisms over an identity order
    the structures on an object; the notion is standard when this
    preorder is antisymmetric, and then each type of structures is a
    set. The precategory of structures has pairs of an object and a
    structure as objects and homomorphisms as morphisms; the structure
    identity principle (theorem 9.8.2) says it is univalent when [X] is
    and the notion is standard. Pointed sets are the example: a point
    on each set, the maps that keep it, univalent under Univalence.

    Re-proved from Coq-HoTT Categories.Structure.Core
    ([NotionOfStructure], [preorder_is_structure_homomorphism],
    [IsStandardNotionOfStructure],
    [istrunc_homomorphism_standard_notion_of_structure],
    [precategory_of_structures]) and Categories.Structure.IdentityPrinciple
    ([structure_identity_principle]); Jason Gross. The precategory of
    structures is [SigmaCategory.subcategory] over the homomorphism
    propositions, where Coq-HoTT builds it again with a record of
    morphisms, and the principle is [SigmaUnivalent.isunivalent_sigma],
    whose hypothesis holds because both the paths between two
    structures on an object and the isomorphisms over its identity are
    propositions, each giving the other; Coq-HoTT transports along
    [isotoid] by hand ([sip_isotoid], [sip_helper]). The notations of
    Structure.Notations and Structure.Utf8 are the definition
    [structure_le].

    The HoTT Book: The Univalent Foundations Program, Homotopy Type
    Theory, first edition, online build, section 9.8, definition 9.8.1
    and theorem 9.8.2, pp. 329-330.

    Contents:
    1. Notions of structure
    2. Standard notions of structure
    3. The precategory of structures
    4. The structure identity principle
    5. Pointed sets

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Structure.Core,
    Structure.IdentityPrinciple, Structure.Notations, Structure.Utf8; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 391 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.HSet.
From Quince.Categories Require Import Category Iso Univalent SigmaCategory SigmaUnivalent.

(** * 1. Notions of structure *)

(** A notion of structure over [X]: structures on each object, and for
    each morphism a proposition that it is a homomorphism from one
    structure to another, holding of identities and closed under
    composites. *)
Record NotionOfStructure (X : PreCategory) := {
  structure_on :> X -> Type ;
  is_structure_hom : forall {x y : X}, hom x y -> structure_on x -> structure_on y -> Type ;
  ishprop_is_structure_hom : forall (x y : X) (f : hom x y) a b,
      IsHProp (is_structure_hom f a b) ;
  structure_hom_id : forall (x : X) (a : structure_on x), is_structure_hom (cat_id x) a a ;
  structure_hom_comp : forall (x y z : X) (f : hom x y) (g : hom y z) a b c,
      is_structure_hom f a b -> is_structure_hom g b c -> is_structure_hom (cat_comp f g) a c }.

Arguments structure_on {X} _ _.
Arguments is_structure_hom {X} _ {x y} _ _ _.
Arguments ishprop_is_structure_hom {X} _ {x y} _ _ _.
Arguments structure_hom_id {X} _ {x} _.
Arguments structure_hom_comp {X} _ {x y z f g a b c} _ _.

Global Existing Instance ishprop_is_structure_hom.

(** Every morphism keeps the trivial structure. *)
Definition trivial_structure (X : PreCategory) : NotionOfStructure X
  := {| structure_on := fun _ => Unit ;
        is_structure_hom := fun _ _ _ _ _ => Unit ;
        structure_hom_id := fun _ _ => tt ;
        structure_hom_comp := fun _ _ _ _ _ _ _ _ _ _ => tt |}.

Example trivial_structure_hom (X : PreCategory) (x y : X) (f : hom x y)
  : is_structure_hom (trivial_structure X) f tt tt = Unit := idpath.

(** The order on the structures on [x]: [a ≤ₓ b] when the identity of
    [x] is a homomorphism from [a] to [b]. *)
Definition structure_le {X : PreCategory} (P : NotionOfStructure X) (x : X) (a b : P x) : Type
  := is_structure_hom P (cat_id x) a b.

Example structure_le_trivial (X : PreCategory) (x : X)
  : structure_le (trivial_structure X) x tt tt = Unit := idpath.

Lemma structure_le_refl {X : PreCategory} (P : NotionOfStructure X) (x : X) (a : P x)
  : structure_le P x a a.
Proof. exact (structure_hom_id P a). Qed.

Lemma structure_le_trans {X : PreCategory} (P : NotionOfStructure X) (x : X) (a b c : P x)
  : structure_le P x a b -> structure_le P x b c -> structure_le P x a c.
Proof.
  intros h k. unfold structure_le.
  exact (transport (fun w => is_structure_hom P w a c) (id_left (cat_id x))
           (structure_hom_comp P h k)).
Qed.

(** * 2. Standard notions of structure *)

(** A notion of structure is standard when its order on the structures
    on each object is antisymmetric. *)
Class IsStandardStructure {X : PreCategory} (P : NotionOfStructure X)
  := structure_antisymm : forall (x : X) (a b : P x),
      structure_le P x a b -> structure_le P x b a -> a = b.

Arguments structure_antisymm {X} P {_} {x a b} _ _.

(** The structures of a standard notion on an object form a set. *)
Global Instance ishset_standard_structure {X : PreCategory} (P : NotionOfStructure X)
  `{!IsStandardStructure P} (x : X)
  : IsHSet (P x).
Proof.
  snapply (@ishset_hrel_subpaths _ (fun a b => structure_le P x a b * structure_le P x b a)).
  - intro a. exact (structure_le_refl P x a, structure_le_refl P x a).
  - exact _.
  - intros a b [h k]. exact (structure_antisymm P h k).
Qed.

Global Instance isstandard_trivial_structure (X : PreCategory)
  : IsStandardStructure (trivial_structure X).
Proof. intros x [] [] _ _. reflexivity. Qed.

(** * 3. The precategory of structures *)

(** Objects of [X] with a structure, and the homomorphisms between them:
    the subcategory over [P] and the homomorphism propositions. *)
Definition precategory_of_structures (X : PreCategory) (P : NotionOfStructure X) : PreCategory
  := subcategory X P (fun s d f => is_structure_hom P f s.2 d.2)
       (fun s => structure_hom_id P s.2)
       (fun s d e f g h k => structure_hom_comp P h k).

Example precategory_of_structures_hom (X : PreCategory) (P : NotionOfStructure X)
  (s d : precategory_of_structures X P)
  : hom s d = {f : @hom X _ s.1 d.1 & is_structure_hom P f s.2 d.2} := idpath.

Example precategory_of_structures_comp (X : PreCategory) (P : NotionOfStructure X)
  (s d e : precategory_of_structures X P) (f : hom s d) (g : hom d e)
  : (cat_comp f g).1 = @cat_comp X _ _ s.1 d.1 e.1 f.1 g.1 := idpath.

(** * 4. The structure identity principle *)

Section Principle.

  Context (X : PreCategory) (P : NotionOfStructure X) `{!IsStandardStructure P}.

  Local Notation S := (precategory_of_structures X P).

  (** An isomorphism of structures over an identity has an inverse over
      the identity too. *)
  Local Lemma iso_inv_over_id (x : X) (a b : P x) (f : @Iso S (x; a) (x; b))
    (p : (iso_mor f).1 = cat_id x)
    : (iso_inv (iso_is_iso f)).1 = cat_id x.
  Proof.
    refine ((id_right _)^ @ _).
    refine (ap (cat_comp _) p^ @ _).
    exact (ap pr1 (iso_retr (iso_is_iso f))).
  Qed.

  (** The isomorphisms over an identity between two structures form a
      proposition. *)
  Local Instance ishprop_iso_over (x : X) (a b : P x)
    : IsHProp {f : @Iso S (x; a) (x; b) & (iso_mor f).1 = cat_id x}.
  Proof.
    apply hprop_allpath. intros [f p] [g q].
    apply path_sigma_hprop. apply path_iso. apply path_sigma_hprop.
    exact (p @ q^).
  Qed.

  (** The structure identity principle: over a univalent precategory, the
      precategory of the structures of a standard notion is univalent. *)
  Theorem isunivalent_structures (U : IsUnivalent X) : IsUnivalent S.
  Proof.
    snapply (isunivalent_sigma X P _ _ _ _ _ _ U).
    intros x a b. snapply isequiv_iff_hprop; [exact _ | exact _ |].
    intros [f p]. apply (structure_antisymm P).
    - exact (transport (fun w => is_structure_hom P w a b) p (iso_mor f).2).
    - exact (transport (fun w => is_structure_hom P w b a) (iso_inv_over_id x a b f p)
               (iso_inv (iso_is_iso f)).2).
  Qed.

End Principle.

(** * 5. Pointed sets *)

Section Pointed.

  Context `{Funext}.

  (** A point of each set, kept by the maps that send one point to the
      other. *)
  Definition pointed_structure : NotionOfStructure hset_precategory
    := Build_NotionOfStructure hset_precategory (fun A => A) (fun A B f a b => f a = b) _
         (fun A a => idpath) (fun A B C f g a b c h k => ap g h @ k).

  Example pointed_structure_le (A : HSet) (a b : A)
    : structure_le pointed_structure A a b = (a = b) := idpath.

  Global Instance isstandard_pointed_structure : IsStandardStructure pointed_structure.
  Proof. intros A a b h _. exact h. Qed.

  (** Pointed sets and the maps that keep the point. *)
  Definition pointed_set_precategory : PreCategory
    := precategory_of_structures hset_precategory pointed_structure.

  Example pointed_set_precategory_hom (A B : HSet) (a : A) (b : B)
    : @hom pointed_set_precategory _ (A; a) (B; b) = {f : A -> B & f a = b} := idpath.

End Pointed.

(** Under Univalence, the precategory of pointed sets is univalent. *)
Theorem isunivalent_pointed_set `{Univalence} : IsUnivalent pointed_set_precategory.
Proof. exact (isunivalent_structures _ _ isunivalent_hset). Qed.
