(** Unique choice: a family of propositions [P] over [X] that is
    merely inhabited and holds at most once has a point, [iota P]; so a
    relation [R] with exactly one [y] for each [x], merely, is the
    graph of a function ([unique_choice]). No axiom is used: the type
    [{x : X & P x}] is a proposition, so the truncation's recursion
    reaches it.

    Re-proved from Coq-HoTT (commit fd312335), module
    HIT.unique_choice; the Coq-HoTT contributors. The module is outside
    the closed core of Coq-HoTT (docs/standards/kernel.md).

    Contents:
    1. At most one, and unique existence
    2. Unique choice
    3. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.HIT.unique_choice; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 27 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.

(** * 1. At most one, and unique existence *)

(** Any two points of [X] are equal. *)
Definition atmost1 (X : Type) := forall x1 x2 : X, x1 = x2.

(** [P] holds of at most one point of [X]. *)
Definition atmost1P {X : Type} (P : X -> Type)
  := forall x1 x2 : X, P x1 -> P x2 -> x1 = x2.

(** [P] holds of exactly one point, merely. *)
Definition hunique {X : Type} (P : X -> Type) := hexists P * atmost1P P.

(** For a family of propositions holding at most once, its total
    type has at most one point. *)
Lemma atmost {X : Type} {P : X -> Type}
  : (forall x, IsHProp (P x)) -> atmost1P P -> atmost1 (sig P).
Proof.
  intros H H0 [x p] [y q].
  specialize (H0 x y p q).
  induction H0.
  assert (H0 : p = q) by apply path_ishprop.
  by induction H0.
Qed.

(** * 2. Unique choice *)

(** The point of [P], from its unique existence. *)
Lemma iota {X : Type} (P : X -> Type)
  : (forall x, IsHProp (P x)) -> hunique P -> sig P.
Proof.
  intros H1 [H H0].
  apply (@Trunc_rec (-1) (sig P)); auto.
  by apply hprop_allpath, atmost.
Qed.

(** A relation with exactly one [y] for each [x] is a function's
    graph. *)
Lemma unique_choice {X Y : Type} (R : X -> Y -> Type)
  : (forall x y, IsHProp (R x y)) -> (forall x, hunique (R x))
    -> {f : X -> Y & forall x, R x (f x)}.
Proof.
  intros X0 X1.
  exists (fun x : X => (iota _ (X0 x) (X1 x)).1).
  intro x. exact (iota _ (X0 x) (X1 x)).2.
Qed.

(** * 3. Examples *)

(** Any two points of [Unit] are equal. *)
Example atmost1_unit : atmost1 Unit
  := fun x y => match x, y with tt, tt => idpath end.

(** The predicate [x = true] holds of at most one boolean. *)
Example atmost1P_true : atmost1P (fun b : Bool => b = true)
  := fun b1 b2 p q => p @ q^.

(** Exactly one boolean is [true]. *)
Example hunique_true : hunique (fun b : Bool => b = true)
  := (tr (true; idpath), atmost1P_true).

(** [iota] picks [true]; its first projection computes to it only up
    to a path, [iota] being opaque, as upstream's is. *)
Example iota_true
  : (iota (fun b : Bool => b = true) _ hunique_true).1 = true
  := (iota _ _ hunique_true).2.
