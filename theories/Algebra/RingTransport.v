(** Ring structure transported along an equivalence. Under Univalence,
    an equivalence of carriers that preserves the operations is a path
    of bundled semirings, rings and commutative rings of
    [Hierarchy/AlgebraStructures]; so any property of a ring holds of
    every ring isomorphic to it. By the kernel's [equiv_induction] the
    equivalence may be taken to be the identity, and then the operations
    agree pointwise, the structure predicate being a proposition.

    Re-proved from Coq-HoTT Classes.isomorphisms.rings
    ([iso_same_semirings], [iso_same_rings], [iso_leibnitz]; the module
    names no author) onto the Quince tower: the bundled records of
    [Hierarchy/AlgebraStructures] rather than a Σ-type of operations,
    and the proof by induction on the equivalence rather than by
    computing transports.

    Contents:
    1. Semirings
    2. Rings
    3. Commutative rings

    Layer: Algebra.
    Dependencies: RingHom; Hierarchy Operations, Notations, Monoid,
    Ring, AlgebraStructures; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring AlgebraStructures.
From Quince.Algebra Require Import RingHom.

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
    destruct A as [TA plA mlA zA oA sA], B as [TB plB mlB zB oB sB]; cbn in *.
    revert hf h0. change f with (equiv_fun (Build_Equiv _ _ f _)).
    generalize (Build_Equiv TA TB f _); clear f ef; intro e.
    revert TB e plB mlB zB oB sB.
    refine (equiv_induction _ _).
    intros plB mlB zB oB sB h h0; cbn in *.
    assert (pp : plA = plB)
      by (apply path_forall; intro x; apply path_forall; intro y; exact (ringhom_plus idmap x y)).
    assert (pm : mlA = mlB)
      by (apply path_forall; intro x; apply path_forall; intro y; exact (ringhom_mult idmap x y)).
    assert (po : oA = oB) by exact (ringhom_one idmap).
    destruct pp, pm, po, h0.
    exact (ap _ (path_ishprop sA sB)).
  Qed.

  Corollary semiring_transport (A B : SemiRing) (f : A -> B) `{!IsEquiv f} `{!IsRingHom f}
    (h0 : f 0 = 0) (P : SemiRing -> Type)
    : P A -> P B.
  Proof. exact (transport P (path_semiring A B f h0)). Qed.

  (** * 2. Rings *)

  Theorem path_ring (A B : Ring) (f : A -> B) `{ef : !IsEquiv f} `{hf : !IsRingHom f}
    : A = B.
  Proof.
    destruct A as [TA plA mlA zA oA nA rA], B as [TB plB mlB zB oB nB rB]; cbn in *.
    revert hf. change f with (equiv_fun (Build_Equiv _ _ f _)).
    generalize (Build_Equiv TA TB f _); clear f ef; intro e.
    revert TB e plB mlB zB oB nB rB.
    refine (equiv_induction _ _).
    intros plB mlB zB oB nB rB h; cbn in *.
    assert (pp : plA = plB)
      by (apply path_forall; intro x; apply path_forall; intro y; exact (ringhom_plus idmap x y)).
    assert (pm : mlA = mlB)
      by (apply path_forall; intro x; apply path_forall; intro y; exact (ringhom_mult idmap x y)).
    assert (po : oA = oB) by exact (ringhom_one idmap).
    destruct pp, pm, po.
    assert (pz : zA = zB) by exact (ringhom_zero (A := TA) (B := TA) idmap).
    destruct pz.
    assert (pn : nA = nB)
      by (apply path_forall; intro x; exact (ringhom_neg (A := TA) (B := TA) idmap x)).
    destruct pn.
    exact (ap _ (path_ishprop rA rB)).
  Qed.

  Corollary ring_transport (A B : Ring) (f : A -> B) `{!IsEquiv f} `{!IsRingHom f}
    (P : Ring -> Type)
    : P A -> P B.
  Proof. exact (transport P (path_ring A B f)). Qed.

  (** * 3. Commutative rings *)

  Theorem path_cring (A B : CommutativeRing) (f : A -> B) `{ef : !IsEquiv f} `{hf : !IsRingHom f}
    : A = B.
  Proof.
    destruct A as [TA plA mlA zA oA nA rA], B as [TB plB mlB zB oB nB rB]; cbn in *.
    revert hf. change f with (equiv_fun (Build_Equiv _ _ f _)).
    generalize (Build_Equiv TA TB f _); clear f ef; intro e.
    revert TB e plB mlB zB oB nB rB.
    refine (equiv_induction _ _).
    intros plB mlB zB oB nB rB h; cbn in *.
    assert (pp : plA = plB)
      by (apply path_forall; intro x; apply path_forall; intro y; exact (ringhom_plus idmap x y)).
    assert (pm : mlA = mlB)
      by (apply path_forall; intro x; apply path_forall; intro y; exact (ringhom_mult idmap x y)).
    assert (po : oA = oB) by exact (ringhom_one idmap).
    destruct pp, pm, po.
    assert (pz : zA = zB) by exact (ringhom_zero (A := TA) (B := TA) idmap).
    destruct pz.
    assert (pn : nA = nB)
      by (apply path_forall; intro x; exact (ringhom_neg (A := TA) (B := TA) idmap x)).
    destruct pn.
    exact (ap _ (path_ishprop rA rB)).
  Qed.

  Corollary cring_transport (A B : CommutativeRing) (f : A -> B) `{!IsEquiv f} `{!IsRingHom f}
    (P : CommutativeRing -> Type)
    : P A -> P B.
  Proof. exact (transport P (path_cring A B f)). Qed.

End Transport.
