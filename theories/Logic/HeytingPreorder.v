(** Heyting preorders: a preorder with finite meets and joins and an
    implication right adjoint to meeting ([IsHeytingPreorder]), the
    fibres of a first-order hyperdoctrine ([Logic/Hyperdoctrine]).
    Meeting is monotone and commutative up to the order
    ([hpo_meet_mono], [hpo_meet_swap]), joining is monotone
    ([hpo_join_mono]), implication is antitone in its first argument
    and monotone in its second ([hpo_imp_mono]), and the implication's
    adjunction holds both ways ([hpo_imp_adj]). Every Heyting algebra
    is one under its lattice order ([isheytingpreorder_heyting]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999),
    Definition 4.2.1, p. 233: the fibres of a first-order fibration are
    preorders with finite products and coproducts and exponents. A
    Heyting algebra of [Hierarchy/Heyting] is the antisymmetric case
    over a set; the subobjects of an object form a Heyting preorder
    that is not antisymmetric.

    Contents:
    1. Heyting preorders
    2. Examples

    Layer: Logic.
    Dependencies: Hierarchy Operations, Notations, Orders, Lattice,
    LatticeOrder, BoundedLattice, Heyting; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Lattice LatticeOrder
  BoundedLattice Heyting.

Local Open Scope hierarchy_scope.

(** * 1. Heyting preorders *)

(** A preorder with finite meets and joins and an implication [imp]
    right adjoint to meeting. *)
Class IsHeytingPreorder (A : Type) `{Le A, Meet A, Join A, Top A, Bot A}
  (imp : A -> A -> A) := {
  hpo_preorder :: IsPreOrder A ;
  hpo_top : forall x : A, x ≤ ⊤ ;
  hpo_meet_l : forall x y : A, x ⊓ y ≤ x ;
  hpo_meet_r : forall x y : A, x ⊓ y ≤ y ;
  hpo_meet_intro : forall x y z : A, z ≤ x -> z ≤ y -> z ≤ x ⊓ y ;
  hpo_bot : forall x : A, ⊥ ≤ x ;
  hpo_join_l : forall x y : A, x ≤ x ⊔ y ;
  hpo_join_r : forall x y : A, y ≤ x ⊔ y ;
  hpo_join_elim : forall x y z : A, x ≤ z -> y ≤ z -> x ⊔ y ≤ z ;
  hpo_imp_intro : forall x y z : A, z ⊓ x ≤ y -> z ≤ imp x y ;
  hpo_imp_elim : forall x y : A, imp x y ⊓ x ≤ y }.

Section HeytingPreorder.

  Context {A : Type} {imp : A -> A -> A} `{IsHeytingPreorder A imp}.

  Definition hpo_refl (x : A) : x ≤ x := reflexivity x.

  Definition hpo_trans {x y z : A} : x ≤ y -> y ≤ z -> x ≤ z := transitivity.

  Lemma hpo_meet_mono {x x' y y' : A} : x ≤ x' -> y ≤ y' -> x ⊓ y ≤ x' ⊓ y'.
  Proof.
    intros p q. apply hpo_meet_intro.
    - exact (hpo_trans (hpo_meet_l x y) p).
    - exact (hpo_trans (hpo_meet_r x y) q).
  Qed.

  Lemma hpo_meet_swap (x y : A) : x ⊓ y ≤ y ⊓ x.
  Proof. exact (hpo_meet_intro _ _ _ (hpo_meet_r x y) (hpo_meet_l x y)). Qed.

  Lemma hpo_imp_adj (x y z : A) : z ≤ imp x y <-> z ⊓ x ≤ y.
  Proof.
    split.
    - intro p. exact (hpo_trans (hpo_meet_mono p (hpo_refl x)) (hpo_imp_elim x y)).
    - exact (hpo_imp_intro x y z).
  Qed.

  Lemma hpo_join_mono {x x' y y' : A} : x ≤ x' -> y ≤ y' -> x ⊔ y ≤ x' ⊔ y'.
  Proof.
    intros p q. apply hpo_join_elim.
    - exact (hpo_trans p (hpo_join_l x' y')).
    - exact (hpo_trans q (hpo_join_r x' y')).
  Qed.

  (** Implication is antitone in its first argument. *)
  Lemma hpo_imp_mono {x x' y y' : A} : x' ≤ x -> y ≤ y' -> imp x y ≤ imp x' y'.
  Proof.
    intros p q. apply hpo_imp_intro.
    refine (hpo_trans (hpo_meet_mono (hpo_refl _) p) _).
    exact (hpo_trans (hpo_imp_elim x y) q).
  Qed.

End HeytingPreorder.

(** A Heyting algebra, under its lattice order. *)
Global Instance isheytingpreorder_heyting {A : Type} `{IsHeytingAlgebra A}
  : IsHeytingPreorder A himp.
Proof.
  pose proof (bounded_lattice_lattice (A := A)) as HL.
  pose proof (lattice_meet_semilattice (A := A)) as HM.
  pose proof (lattice_join_semilattice (A := A)) as HJ.
  constructor.
  - constructor; [intros x y; exact _ | exact _ | exact _].
  - exact le_top.
  - exact meet_le_l.
  - exact meet_le_r.
  - exact meet_le_case.
  - exact bot_le.
  - exact join_le_l.
  - exact join_le_r.
  - exact join_le_case.
  - intros x y z. exact himp_adjoint_r.
  - exact himp_eval.
Qed.

(** * 2. Examples *)

Example isheytingpreorder_bool : IsHeytingPreorder Bool himp := _.

(** The booleans' implication, read through [himp]. *)
Example bool_himp : himp false true = true := idpath.
