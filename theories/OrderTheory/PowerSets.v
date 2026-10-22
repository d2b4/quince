(** Power sets. The power type of [A] is [A → HProp], its subsets; it
    is a set under Univalence. With propositional resizing a set
    injects into its power type, by sending [x] to the singleton
    [{y | x = y}] resized into the universe of [HProp]. Iterating the
    power type [n] times gives a set that [X] injects into, and is
    infinite when [X] is.

    Re-proved from Coq-HoTT Sets.Powers ([power_type],
    [Injection_power], [power_iterated], [power_iterated_shift],
    [hset_power], [hset_power_iterated], [Injection_power_iterated],
    [infinite_inject], [infinite_power_iterated]); Dominik Kirst.
    [Injection], [InjectsInto] and [infinite] are the
    kernel's, from Spaces.Card. The set-ness of the power type is the
    kernel's instance for [HProp] under Univalence, where Coq-HoTT
    proves it again.

    Contents:
    1. The power type
    2. Iterated powers

    Layer: OrderTheory.
    Dependencies: HoTT Basics, Types, Universes.TruncType,
    Universes.Smallness, Spaces.Nat.Core, Spaces.Card.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.TruncType Universes.Smallness
  Spaces.Nat.Core Spaces.Card.

(** * 1. The power type *)

(** The subsets of [A], as propositions on it. *)
Definition power_type (A : Type) : Type := A -> HProp.

Example power_type_bool_true : power_type Bool
  := fun b => Build_HProp (b = true).

Global Instance ishset_power_type `{Univalence} (X : Type) : IsHSet (power_type X).
Proof. unfold power_type. exact _. Qed.

(** The singleton of [x], resized into the universe of [HProp]. *)
Definition power_singleton `{PropResizing} {X : Type} `{IsHSet X} (x : X) : power_type X
  := fun y => Build_HProp (smalltype (x = y)).

Example power_singleton_self `{PropResizing} {X : Type} `{IsHSet X} (x : X)
  : power_singleton x x
  := (equiv_smalltype (x = x))^-1 idpath.

(** A set injects into its power type. *)
Lemma injection_power `{PropResizing} (X : Type) `{IsHSet X}
  : Injection X (power_type X).
Proof.
  exists power_singleton. intros x x' e.
  apply (equiv_smalltype (x = x')).
  change (power_singleton x x'). rewrite e.
  exact ((equiv_smalltype (x' = x'))^-1 idpath).
Qed.

(** * 2. Iterated powers *)

(** The [n]-fold power type of [X]. *)
Definition power_iterated (X : Type) (n : nat) : Type := nat_iter n power_type X.

Example power_iterated_two (X : Type)
  : power_iterated X 2 = power_type (power_type X) := idpath.

Definition power_iterated_shift (X : Type) (n : nat)
  : power_iterated (power_type X) n = power_type (power_iterated X n)
  := (nat_iter_succ_r _ _ _)^.

Global Instance ishset_power_iterated `{Univalence} (X : Type) `{IsHSet X} (n : nat)
  : IsHSet (power_iterated X n).
Proof.
  destruct n as [|n].
  - exact _.
  - exact (ishset_power_type _).
Qed.

Lemma injection_power_iterated `{Univalence} `{PropResizing} (X : Type) `{IsHSet X}
  (n : nat) : Injection X (power_iterated X n).
Proof.
  induction n as [|n IHn].
  - reflexivity.
  - exact (Injection_trans _ _ _ IHn (injection_power (power_iterated X n))).
Qed.

(** An injection carries infinity forward. *)
Lemma infinite_inject (X Y : Type) : infinite X -> Injection X Y -> infinite Y.
Proof. apply Injection_trans. Qed.

Lemma infinite_power_iterated `{Univalence} `{PropResizing} (X : Type) `{IsHSet X}
  (n : nat) : infinite X -> infinite (power_iterated X n).
Proof.
  intro h. exact (infinite_inject _ _ h (injection_power_iterated X n)).
Qed.
