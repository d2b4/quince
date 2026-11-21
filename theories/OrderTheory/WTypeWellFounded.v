(** A W-type is well-founded under its immediate-subtree relation:
    [w < w_sup a f] holds when there merely is a [b : B a] with
    [f b = w], and every tree is accessible for it, by induction on
    the tree. So no tree is an immediate subtree of itself, and
    well-founded recursion ([wf_rec] of WellFounded.v) runs on any
    W-type.

    Original. HoTT Book (first edition, current online build) Example
    10.3.6, page 357, statement and proof; there [A] and each [B a] are
    sets, here any types, and the relation is defined, as there, by
    recursion on its second argument. The W-type is the kernel's
    [W] (Coq-HoTT Types.WType). Funext makes accessibility a
    proposition, which the truncated relation needs.

    Contents:
    1. The immediate-subtree relation
    2. Well-foundedness
    3. Examples

    Layer: OrderTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.Bool Types.WType Truncations.Core.
From Quince.OrderTheory Require Import WellFounded.

(** * 1. The immediate-subtree relation *)

(** [wtype_lt w v]: [w] is one of the immediate subtrees of [v]. *)
Definition wtype_lt {A : Type} {B : A -> Type} : Relation (W A B)
  := fun w v => match v with
                | w_sup a f => merely {b : B a & f b = w}
                end.

(** * 2. Well-foundedness *)

Global Instance iswellfounded_wtype_lt `{Funext} {A : Type} {B : A -> Type}
  : IsWellFounded (@wtype_lt A B).
Proof.
  intros v. induction v as [a f IH].
  apply acc. intros w. cbn.
  apply Trunc_rec. intros [b p]. destruct p. exact (IH b).
Defined. (* computes: wf_rec on a W-type reduces through it, as wtype_height_two *)

(** No tree is an immediate subtree of itself. *)
Corollary wtype_lt_irreflexive `{Funext} {A : Type} {B : A -> Type}
  (w : W A B) : ~ wtype_lt w w.
Proof.
  exact (accessible_irreflexive _ w (well_founded w)).
Qed.

(** * 3. Examples *)

(** The natural numbers as a W-type: label [false] for zero, with no
    subtrees, and [true] for a successor, with one. Zero is an
    immediate subtree of one. *)
Example wtype_lt_zero_one
  : let B := fun b : Bool => if b then Unit else Empty in
    @wtype_lt Bool B (w_sup Bool B false (Empty_rec _))
      (w_sup Bool B true (fun _ => w_sup Bool B false (Empty_rec _)))
  := tr (tt; idpath).

(** Well-founded recursion on that W-type: the height of a tree. *)
Example wtype_height_two `{Funext}
  : let B := fun b : Bool => if b then Unit else Empty in
    let zero := w_sup Bool B false (Empty_rec _) in
    let succ := fun w => w_sup Bool B true (fun _ => w) in
    wf_rec (@wtype_lt Bool B)
      (fun v => match v return ((forall u, wtype_lt u v -> nat) -> nat) with
                | w_sup true f => fun rec => S (rec (f tt) (tr (tt; idpath)))
                | w_sup false _ => fun _ => O
                end) (succ (succ zero)) = 2%nat
  := idpath.
