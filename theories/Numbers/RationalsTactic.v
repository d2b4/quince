(** Registration of the rationals with Rocq's ring and field tactics: a
    Prop-valued equality [Qeq] that Stdlib's Ring_theory and
    Field_theory can use, convertible with paths in both directions
    because paths in [Q] are decidable, and the tactics [q_ring] and
    [q_field] that close a path between ring or field expressions over
    [Q]. With them, the density of the order: the midpoint of two
    rationals lies strictly between them.

    The pattern is Numbers/IntRing.v and Reals/Ring.v; the bridge back
    to paths is a definition, not an axiom.

    Contents:
    1. The Prop-valued equality and its bridges
    2. Setoid and morphism instances
    3. Ring and field registration; [q_ring], [q_field]
    4. Two, its inverse, and density

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, Hierarchy Operations,
    Notations, OrderedRing; HoTT Basics, Types; Stdlib Setoid,
    Morphisms, Ring_theory, Field_theory, Ring, Field.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Ring_theory Field_theory Ring Field.
Local Open Scope hierarchy_scope.
Local Set Universe Minimization ToSet.

(** * 1. The Prop-valued equality and its bridges *)

Definition Qeq (x y : Q) : Prop :=
  match dec (x = y) with
  | inl _ => Logic.True
  | inr _ => Logic.False
  end.

Lemma Qeq_refl (x : Q) : Qeq x x.
Proof.
  unfold Qeq. destruct (dec (x = x)) as [_ | n].
  - exact Logic.I.
  - exact (Empty_rec (n idpath)).
Qed.

Lemma paths_Qeq (x y : Q) : x = y -> Qeq x y.
Proof. intros []. apply Qeq_refl. Qed.

Definition Qeq_paths (x y : Q) : Qeq x y -> x = y.
Proof.
  unfold Qeq. destruct (dec (x = y)) as [p | n].
  - exact (fun _ => p).
  - exact (fun f => match f with end).
Qed.

Lemma Qeq_sym (x y : Q) : Qeq x y -> Qeq y x.
Proof. intro H. apply paths_Qeq. exact (Qeq_paths _ _ H)^. Qed.

Lemma Qeq_trans (x y z : Q) : Qeq x y -> Qeq y z -> Qeq x z.
Proof. intros H1 H2. apply paths_Qeq. exact (Qeq_paths _ _ H1 @ Qeq_paths _ _ H2). Qed.

(** * 2. Setoid and morphism instances *)

#[export] Instance Qeq_Equivalence : Equivalence Qeq :=
  Build_Equivalence _ Qeq_refl Qeq_sym Qeq_trans.

#[export] Instance Qplus_Proper : Proper (Qeq ==> Qeq ==> Qeq) plus.
Proof.
  intros ?? Hx ?? Hy. apply paths_Qeq.
  exact (ap011 plus (Qeq_paths _ _ Hx) (Qeq_paths _ _ Hy)).
Qed.

#[export] Instance Qmult_Proper : Proper (Qeq ==> Qeq ==> Qeq) mult.
Proof.
  intros ?? Hx ?? Hy. apply paths_Qeq.
  exact (ap011 mult (Qeq_paths _ _ Hx) (Qeq_paths _ _ Hy)).
Qed.

#[export] Instance Qneg_Proper : Proper (Qeq ==> Qeq) neg.
Proof. intros ?? H. apply paths_Qeq. exact (ap neg (Qeq_paths _ _ H)). Qed.

#[export] Instance Qinv_Proper : Proper (Qeq ==> Qeq) inv.
Proof. intros ?? H. apply paths_Qeq. exact (ap inv (Qeq_paths _ _ H)). Qed.

(** * 3. Ring and field registration; [q_ring], [q_field] *)

Lemma Q_ring_theory : ring_theory 0 1 plus mult (fun x y => plus x (neg y)) neg Qeq.
Proof.
  constructor; intros; apply paths_Qeq.
  - exact (Q_plus_0_l _).
  - exact (Q_plus_comm _ _).
  - exact (Q_plus_assoc _ _ _).
  - exact (Q_mult_1_l _).
  - exact (Q_mult_comm _ _).
  - exact (Q_mult_assoc _ _ _).
  - exact (Q_distr_r _ _ _).
  - reflexivity.
  - exact (Q_plus_neg_r _).
Qed.

Add Ring Q_ring : Q_ring_theory@{Set Set Set}.

Lemma Q_field_theory
  : field_theory 0 1 plus mult (fun x y => plus x (neg y)) neg (fun x y => mult x (inv y)) inv Qeq.
Proof.
  constructor.
  - exact Q_ring_theory.
  - intro H. exact (match Q_one_ne_zero (Qeq_paths _ _ H) with end).
  - intros x y. apply Qeq_refl.
  - intros x H. apply paths_Qeq. refine (Q_mult_comm _ _ @ Q_mult_inv x _).
    intro p. exact (match H (paths_Qeq _ _ p) with end).
Qed.

Add Field Q_field : Q_field_theory@{Set Set Set}.

Ltac q_ring := apply Qeq_paths; ring.
Ltac q_field := apply Qeq_paths; field.

Example q_ring_example (x y : Q) : (x + y) * (x + y) = x * x + (1 + 1) * x * y + y * y.
Proof. q_ring. Qed.

(** * 4. Two, its inverse, and density *)

Definition Q_two : Q := 1 + 1.

Lemma Q_two_pos : 0 < Q_two.
Proof. reflexivity. Qed.

Lemma Q_half_pos : 0 < / Q_two.
Proof. reflexivity. Qed.

Lemma Q_two_Qneq : Logic.not (Qeq Q_two 0).
Proof. intro H. exact (match Q_lt_irrefl 0 (transport (lt 0) (Qeq_paths _ _ H) Q_two_pos) with end). Qed.

Example Q_half_value : / Q_two + / Q_two = 1.
Proof. unfold Q_two. apply Qeq_paths. field. exact Q_two_Qneq. Qed.

Definition Q_mid (x y : Q) : Q := (x + y) / Q_two.

Lemma Q_mid_lt_l (x y : Q) : x < y -> x < Q_mid x y.
Proof.
  intro p.
  refine (transport (fun w => w < Q_mid x y) (_ : (x + x) / Q_two = x) _).
  - unfold Q_two. apply Qeq_paths. field. exact Q_two_Qneq.
  - exact (Q_mult_lt_r _ _ _ Q_half_pos (strict_ordered_ring_plus_lt_l x x y p)).
Qed.

Lemma Q_mid_lt_r (x y : Q) : x < y -> Q_mid x y < y.
Proof.
  intro p.
  refine (transport (fun w => Q_mid x y < w) (_ : (y + y) / Q_two = y) _).
  - unfold Q_two. apply Qeq_paths. field. exact Q_two_Qneq.
  - exact (Q_mult_lt_r _ _ _ Q_half_pos (strict_ordered_ring_plus_lt_r x y y p)).
Qed.
