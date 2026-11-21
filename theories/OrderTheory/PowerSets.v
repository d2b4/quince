(** Power sets. The power type of [A] is [A → HProp], its subsets as
    Hierarchy/Subsets has them; it is a set under Univalence. With
    propositional resizing a set injects into its power type, by sending [x] to the singleton
    [{y | x = y}] resized into the universe of [HProp]. Iterating the
    power type [n] times gives a set that [X] injects into, and is
    infinite when [X] is.

    Re-proved from Coq-HoTT Sets.Powers ([Injection_power],
    [power_iterated], [power_iterated_shift], [hset_power_iterated],
    [Injection_power_iterated], [infinite_inject],
    [infinite_power_iterated]); Dominik Kirst. Its [power_type A] is
    written [A -> HProp], and its [hset_power], the set-ness of the
    power type, is the kernel's instance for [HProp] under Univalence.
    [Injection], [InjectsInto] and [infinite] are
    OrderTheory/Injection's, from Spaces.Card.

    Contents:
    1. A set in its power type
    2. Iterated powers

    Layer: OrderTheory.

    Provenance: Coq-HoTT; module HoTT.Sets.Powers; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 67 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.TruncType Spaces.Nat.Core.
From Quince.Hierarchy Require Import Smallness.
From Quince.OrderTheory Require Import Injection.

(** * 1. A set in its power type *)

(** The singleton of [x], resized into the universe of [HProp]. *)
Definition power_singleton `{PropResizing} {X : Type} `{IsHSet X} (x : X) : X -> HProp
  := fun y => Build_HProp (smalltype (x = y)).

Example power_singleton_self `{PropResizing} {X : Type} `{IsHSet X} (x : X)
  : power_singleton x x
  := (equiv_smalltype (x = x))^-1 idpath.

(** A set injects into its power type. *)
Lemma injection_power `{PropResizing} (X : Type) `{IsHSet X}
  : Injection X (X -> HProp).
Proof.
  exists power_singleton. intros x x' e.
  apply (equiv_smalltype (x = x')).
  change (power_singleton x x'). rewrite e.
  exact ((equiv_smalltype (x' = x'))^-1 idpath).
Qed.

(** * 2. Iterated powers *)

(** The [n]-fold power type of [X]. *)
Definition power_iterated (X : Type) (n : nat) : Type
  := nat_iter n (fun A => A -> HProp) X.

Example power_iterated_two (X : Type)
  : power_iterated X 2 = ((X -> HProp) -> HProp) := idpath.

Definition power_iterated_shift (X : Type) (n : nat)
  : power_iterated (X -> HProp) n = (power_iterated X n -> HProp)
  := (nat_iter_succ_r _ _ _)^.

Global Instance ishset_power_iterated `{Univalence} (X : Type) `{IsHSet X} (n : nat)
  : IsHSet (power_iterated X n).
Proof.
  destruct n as [|n].
  - exact _.
  - change (IsHSet (power_iterated X n -> HProp)). exact _.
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
