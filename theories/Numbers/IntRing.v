(** Registration of the integers with Rocq's ring tactic: a Prop-valued
    equality [Ieq] that Stdlib's Ring_theory can use, convertible with
    paths in both directions, and the tactic [int_ring] that closes a
    path between ring expressions over [Int].

    The pattern is Reals/Ring.v: paths in [Int] are decidable, so
    [Ieq x y] is [True] or [False] by cases and the bridge back to
    paths is a definition, not an axiom.

    Contents:
    1. The Prop-valued equality and its bridges
    2. Setoid and morphism instances
    3. Ring registration and the tactic [int_ring]
    4. Examples

    Layer: Numbers.
    Dependencies: Int, Hierarchy Operations, Notations, HoTT Basics,
    Types, Spaces.Int; Stdlib Setoid, Morphisms, Ring_theory, Ring,
    InitialRing.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Numbers Require Import Int.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Ring_theory Ring InitialRing.
Local Open Scope hierarchy_scope.
Local Set Universe Minimization ToSet.

(** * 1. The Prop-valued equality *)

Definition Ieq (x y : Int) : Prop :=
  match dec (x = y) with
  | inl _ => Logic.True
  | inr _ => Logic.False
  end.

Lemma Ieq_refl (x : Int) : Ieq x x.
Proof.
  unfold Ieq. destruct (dec (x = x)) as [_ | n].
  - exact Logic.I.
  - exact (Empty_rec (n idpath)).
Qed.

Definition paths_Ieq {x y : Int} (p : x = y) : Ieq x y
  := match p with idpath => Ieq_refl x end.

Definition Ieq_paths {x y : Int} : Ieq x y -> x = y.
Proof.
  unfold Ieq. destruct (dec (x = y)) as [p | n].
  - exact (fun _ => p).
  - exact (fun f => match f with end).
Qed.

(** * 2. Setoid and morphism instances *)

Definition Ieq_sym {x y : Int} (e : Ieq x y) : Ieq y x
  := paths_Ieq (Ieq_paths e)^.

Definition Ieq_trans {x y z : Int} (e : Ieq x y) (e' : Ieq y z) : Ieq x z
  := paths_Ieq (Ieq_paths e @ Ieq_paths e').

#[export] Instance Ieq_Equivalence : Equivalence Ieq
  := Build_Equivalence _ Ieq_refl (@Ieq_sym) (@Ieq_trans).

#[export] Instance int_plus_Proper : Proper (Ieq ==> Ieq ==> Ieq) (plus (A := Int)).
Proof.
  intros ? ? ex ? ? ey. apply paths_Ieq.
  exact (ap011 plus (Ieq_paths ex) (Ieq_paths ey)).
Qed.

#[export] Instance int_mult_Proper : Proper (Ieq ==> Ieq ==> Ieq) (mult (A := Int)).
Proof.
  intros ? ? ex ? ? ey. apply paths_Ieq.
  exact (ap011 mult (Ieq_paths ex) (Ieq_paths ey)).
Qed.

#[export] Instance int_neg_Proper : Proper (Ieq ==> Ieq) (neg (A := Int)).
Proof.
  intros ? ? e. apply paths_Ieq. exact (ap neg (Ieq_paths e)).
Qed.

(** * 3. Ring registration *)

Lemma Int_ring_theory
  : ring_theory 0 1 plus mult (fun x y : Int => x - y) neg Ieq.
Proof.
  constructor.
  - intro x. apply paths_Ieq. exact (int_add_0_l x).
  - intros x y. apply paths_Ieq. exact (int_add_comm x y).
  - intros x y z. apply paths_Ieq. exact (int_add_assoc x y z).
  - intro x. apply paths_Ieq. exact (int_mul_1_l x).
  - intros x y. apply paths_Ieq. exact (int_mul_comm x y).
  - intros x y z. apply paths_Ieq. exact (int_mul_assoc x y z).
  - intros x y z. apply paths_Ieq. exact (int_dist_r x y z).
  - intros x y. apply Ieq_refl.
  - intro x. apply paths_Ieq. exact (int_add_neg_r x).
Qed.

Add Ring Int_ring : Int_ring_theory.

(** Close a path between ring expressions over [Int]. *)
Ltac int_ring := apply Ieq_paths; ring.

(** * 4. Examples *)

Example int_ring_square (a b : Int) : (a + b) * (a + b) = a * a + 2 * a * b + b * b.
Proof. int_ring. Qed.

Example int_ring_sub (a b c : Int) : (a - b) * c = a * c - b * c.
Proof. int_ring. Qed.

Example int_ring_cross (a b c d : Int) : a * d - c * b = - (c * b - a * d).
Proof. int_ring. Qed.
