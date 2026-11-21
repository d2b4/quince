(** Lattices from orders. A partial order with a meet that is a
    greatest lower bound and a join that is a least upper bound is a
    lattice order; its meet and join then satisfy the lattice laws, each
    proved by antisymmetry from the bound properties, and the order of
    the lattice ([lattice_le], [x ⊓ y = x]) is the given order. This is
    how an order with minimum and maximum, such as that of an ordered
    field, carries Quince's algebraic [IsLattice].

    Re-proved from Coq-HoTT Classes.interfaces.orders
    ([MeetSemiLatticeOrder], [JoinSemiLatticeOrder], [LatticeOrder])
    and Classes.orders.lattices ([meet_sl_order_meet_sl],
    [join_sl_order_join_sl], [meet_l], [meet_sl_le_spec],
    [join_sl_le_spec]; the modules name no author) onto the Quince
    tower: one property class over [Le], [Meet] and [Join] on
    [IsPartialOrder], with the lattice obtained through
    [islattice_of_absorb] as a definition rather than an instance, so
    that it does not compete with the order derived from a meet.

    Contents:
    1. Lattice orders [IsLatticeOrder]
    2. The lattice laws
    3. The order of the lattice is the given order
    4. An example on [Unit]

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Classes.interfaces.orders,
    Classes.orders.lattices; commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    855 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Lattice.
Local Open Scope hierarchy_scope.

(** * 1. Lattice orders *)

Class IsLatticeOrder (A : Type) `{Le A, Meet A, Join A} := {
  lattice_order_partial :: IsPartialOrder A ;
  meet_lb_l : forall x y : A, x ⊓ y ≤ x ;
  meet_lb_r : forall x y : A, x ⊓ y ≤ y ;
  meet_glb : forall x y z : A, z ≤ x -> z ≤ y -> z ≤ x ⊓ y ;
  join_ub_l : forall x y : A, x ≤ x ⊔ y ;
  join_ub_r : forall x y : A, y ≤ x ⊔ y ;
  join_lub : forall x y z : A, x ≤ z -> y ≤ z -> x ⊔ y ≤ z }.

Global Instance ishprop_islatticeorder `{Funext} {A : Type} `{Le A, Meet A, Join A}
  : IsHProp (IsLatticeOrder A).
Proof.
  apply hprop_allpath. intros [a1 a2 a3 a4 a5 a6 a7] [b1 b2 b3 b4 b5 b6 b7].
  destruct (path_ishprop a1 b1), (path_ishprop a2 b2), (path_ishprop a3 b3),
    (path_ishprop a4 b4), (path_ishprop a5 b5), (path_ishprop a6 b6), (path_ishprop a7 b7).
  reflexivity.
Qed.

Section LatticeOrderLemmas.

  Context {A : Type} `{IsLatticeOrder A}.

  (** * 2. The lattice laws *)

  Lemma lo_meet_assoc (x y z : A) : x ⊓ (y ⊓ z) = (x ⊓ y) ⊓ z.
  Proof.
    apply (antisymmetry le).
    - apply meet_glb; [apply meet_glb |].
      + apply meet_lb_l.
      + exact (transitivity (meet_lb_r _ _) (meet_lb_l _ _)).
      + exact (transitivity (meet_lb_r _ _) (meet_lb_r _ _)).
    - apply meet_glb; [| apply meet_glb].
      + exact (transitivity (meet_lb_l _ _) (meet_lb_l _ _)).
      + exact (transitivity (meet_lb_l _ _) (meet_lb_r _ _)).
      + apply meet_lb_r.
  Qed.

  Lemma lo_meet_comm (x y : A) : x ⊓ y = y ⊓ x.
  Proof.
    apply (antisymmetry le); apply meet_glb; first [apply meet_lb_r | apply meet_lb_l].
  Qed.

  Lemma lo_join_assoc (x y z : A) : x ⊔ (y ⊔ z) = (x ⊔ y) ⊔ z.
  Proof.
    apply (antisymmetry le).
    - apply join_lub; [| apply join_lub].
      + exact (transitivity (join_ub_l _ _) (join_ub_l _ _)).
      + exact (transitivity (join_ub_r _ _) (join_ub_l _ _)).
      + apply join_ub_r.
    - apply join_lub; [apply join_lub |].
      + apply join_ub_l.
      + exact (transitivity (join_ub_l _ _) (join_ub_r _ _)).
      + exact (transitivity (join_ub_r _ _) (join_ub_r _ _)).
  Qed.

  Lemma lo_join_comm (x y : A) : x ⊔ y = y ⊔ x.
  Proof.
    apply (antisymmetry le); apply join_lub; first [apply join_ub_r | apply join_ub_l].
  Qed.

  Lemma lo_meet_absorb (x y : A) : x ⊓ (x ⊔ y) = x.
  Proof.
    apply (antisymmetry le); [apply meet_lb_l |].
    apply meet_glb; [exact (reflexivity x) | apply join_ub_l].
  Qed.

  Lemma lo_join_absorb (x y : A) : x ⊔ (x ⊓ y) = x.
  Proof.
    apply (antisymmetry le); [| apply join_ub_l].
    apply join_lub; [exact (reflexivity x) | apply meet_lb_l].
  Qed.

  Definition islattice_latticeorder : IsLattice A
    := islattice_of_absorb lo_meet_assoc lo_meet_comm lo_join_assoc lo_join_comm
         lo_meet_absorb lo_join_absorb.

  (** * 3. The order of the lattice is the given order *)

  Lemma lo_le_iff_meet (x y : A) : x ≤ y <-> x ⊓ y = x.
  Proof.
    split.
    - intro p. apply (antisymmetry le); [apply meet_lb_l |].
      exact (meet_glb _ _ _ (reflexivity x) p).
    - intro e. exact (transport (fun w => w ≤ y) e (meet_lb_r x y)).
  Qed.

  Lemma lo_le_iff_join (x y : A) : x ≤ y <-> x ⊔ y = y.
  Proof.
    split.
    - intro p. apply (antisymmetry le); [| apply join_ub_r].
      exact (join_lub _ _ _ p (reflexivity y)).
    - intro e. exact (transport (fun w => x ≤ w) e (join_ub_l x y)).
  Qed.

End LatticeOrderLemmas.

(** * 4. An example on [Unit] *)

Section Examples.

  #[local] Instance le_unit'' : Le Unit := fun _ _ => Unit.
  #[local] Instance meet_unit'' : Meet Unit := fun _ _ => tt.
  #[local] Instance join_unit'' : Join Unit := fun _ _ => tt.

  Example islatticeorder_unit : IsLatticeOrder Unit.
  Proof.
    constructor; try (intros; exact tt).
    constructor; [constructor |].
    - exact _.
    - intro x. exact tt.
    - intros x y z _ _. exact tt.
    - intros [] [] _ _. reflexivity.
  Qed.

End Examples.
