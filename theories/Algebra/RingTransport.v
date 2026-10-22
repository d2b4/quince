(** Ring structure transported along an equivalence. Under Univalence,
    an equivalence of carriers that preserves the operations is a path
    of bundled semirings, rings and commutative rings of
    [Hierarchy/AlgebraStructures]; so any property of a ring holds of
    every ring isomorphic to it. The equivalence is an isomorphism in
    AlgebraPrecategory's [semiring_precategory], [ring_precategory] or
    [cring_precategory], univalent by the structure identity principle,
    and the path between the objects is a path between the records.

    Re-proved from Coq-HoTT Classes.isomorphisms.rings
    ([iso_same_semirings], [iso_same_rings], [iso_leibnitz]; the module
    names no author) onto the Quince tower: the bundled records of
    [Hierarchy/AlgebraStructures] rather than a Σ-type of operations,
    and the proof by the univalence of the precategories of structures
    rather than by computing transports.

    Contents:
    1. Semirings
    2. Rings
    3. Commutative rings

    Layer: Algebra.
    Dependencies: RingHom, AlgebraPrecategory, RingPrecategory;
    Categories Iso, Univalent, SigmaUnivalent; Hierarchy Operations,
    Notations, Monoid, Ring, AlgebraStructures; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring AlgebraStructures.
From Quince.Categories Require Import Iso Univalent SigmaUnivalent.
From Quince.Algebra Require Import RingHom AlgebraPrecategory RingPrecategory.

Local Open Scope hierarchy_scope.

Section Transport.

  Context `{Univalence}.

  (** * 1. Semirings *)

  (** A semiring homomorphism need not preserve zero by the classes
      alone, so [f 0 = 0] is a hypothesis. *)
  Theorem path_semiring (A B : SemiRing) (f : A -> B) `{ef : !IsEquiv f} `{hf : !IsRingHom f}
    (h0 : f 0 = 0)
    : A = B.
  Proof.
    exact (ap object_semiring (isotoid isunivalent_semiring_precategory
      (semiring_structure_iso (s := (semiring_object A).2) (t := (semiring_object B).2)
         (Build_Equiv _ _ f ef) (hf, h0)))).
  Qed.

  Corollary semiring_transport (A B : SemiRing) (f : A -> B) `{!IsEquiv f} `{!IsRingHom f}
    (h0 : f 0 = 0) (P : SemiRing -> Type)
    : P A -> P B.
  Proof. exact (transport P (path_semiring A B f h0)). Qed.

  (** * 2. Rings *)

  Theorem path_ring (A B : Ring) (f : A -> B) `{ef : !IsEquiv f} `{hf : !IsRingHom f}
    : A = B.
  Proof.
    exact (ap object_ring (isotoid isunivalent_ring_precategory
      (ring_structure_iso (s := (ring_object A).2) (t := (ring_object B).2)
         (Build_Equiv _ _ f ef) hf))).
  Qed.

  Corollary ring_transport (A B : Ring) (f : A -> B) `{!IsEquiv f} `{!IsRingHom f}
    (P : Ring -> Type)
    : P A -> P B.
  Proof. exact (transport P (path_ring A B f)). Qed.

  (** * 3. Commutative rings *)

  Theorem path_cring (A B : CommutativeRing) (f : A -> B) `{ef : !IsEquiv f} `{hf : !IsRingHom f}
    : A = B.
  Proof.
    exact (ap object_cring (isotoid isunivalent_cring_precategory
      ((induced_iso_equiv ring_precategory pr1 (cring_object A) (cring_object B))^-1
         (ring_structure_iso (s := (cring_object A).1.2) (t := (cring_object B).1.2)
            (Build_Equiv _ _ f ef) hf)))).
  Qed.

  Corollary cring_transport (A B : CommutativeRing) (f : A -> B) `{!IsEquiv f} `{!IsRingHom f}
    (P : CommutativeRing -> Type)
    : P A -> P B.
  Proof. exact (transport P (path_cring A B f)). Qed.

End Transport.
