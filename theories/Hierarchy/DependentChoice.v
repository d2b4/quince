(** The axiom of dependent choice, as a hypothesis class. A type [A]
    has dependent choice when every entire relation on [A], one under
    which each element merely has a successor, merely has a sequence
    along it from any starting element ([HasDependentChoice]). The
    staged form, a relation that depends on the step [n], follows from
    dependent choice on [nat * A] ([dependent_choice_staged]), and so
    does countable choice of elements of [A]
    ([nat_choice_of_dependent_choice]).

    Like [HasTrChoice] in [Hierarchy/Projective], the class is assumed
    by the theorems that use it and is never declared as an axiom, so
    each statement says over which type the choices are made.

    Original. The nLab page "dependent choice" (revision of 2025-12-10)
    states that an entire relation on an inhabited set has a sequence
    along it. The class starts the sequence at any given element [a0],
    which gives that statement at any point of the inhabited type.

    Contents:
    1. Dependent choice
    2. The staged form and countable choice
    3. Examples

    Layer: Hierarchy.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Spaces.Nat.Core.

(** * 1. Dependent choice *)

Class HasDependentChoice (A : Type) :=
  dependent_choice :
    forall (Rel : A -> A -> HProp), (forall a, merely {b : A & Rel a b})
    -> forall a0 : A, merely {u : nat -> A & ((u 0%nat = a0) * forall n, Rel (u n) (u (S n)))%type}.

(** * 2. The staged form and countable choice *)

(** The relation at [nat * A] steps the index by one and relates the
    elements by the relation of that step. *)
Lemma dependent_choice_staged {A : Type} `{HasDependentChoice (nat * A)}
  (Rel : nat -> A -> A -> HProp) (h : forall n a, merely {b : A & Rel n a b}) (a0 : A)
  : merely {u : nat -> A & ((u 0%nat = a0) * forall n, Rel n (u n) (u (S n)))%type}.
Proof.
  pose (Rel' := fun p q : nat * A
                => Build_HProp ((fst q = S (fst p)) * Rel (fst p) (snd p) (snd q))%type).
  refine (Trunc_functor (-1) _ (dependent_choice Rel' _ (0%nat, a0))).
  - intros [v [v0 hv]].
    assert (f : forall n, fst (v n) = n).
    { intros n. induction n as [| n IH].
      - exact (ap fst v0).
      - exact (fst (hv n) @ ap S IH). }
    refine (fun n => snd (v n); (ap snd v0, fun n => _)).
    exact (transport (fun k => Rel k (snd (v n)) (snd (v (S n)))) (f n) (snd (hv n))).
  - intros [n a]. refine (Trunc_functor (-1) _ (h n a)). intros [b r].
    exact ((S n, b); (idpath, r)).
Qed.

(** Countable choice from dependent choice: the [n]-th choice is the
    successor at step [n]. *)
Lemma nat_choice_of_dependent_choice {A : Type} `{HasDependentChoice (nat * A)}
  (B : nat -> A -> HProp) (h : forall n, merely {a : A & B n a})
  : merely (forall n, {a : A & B n a}).
Proof.
  pose proof (h 0%nat) as a0. strip_truncations. destruct a0 as [a0 _].
  refine (Trunc_functor (-1) _ (dependent_choice_staged (fun n _ b => B n b) (fun n _ => h n) a0)).
  intros [u [_ hu]]. exact (fun n => (u (S n); hu n)).
Qed.

(** * 3. Examples *)

(** [Unit] has dependent choice: the constant sequence. *)
#[export] Instance hasdependentchoice_unit : HasDependentChoice Unit.
Proof.
  intros Rel h a0. pose proof (h tt) as b. strip_truncations. destruct b as [b r].
  refine (tr (fun _ => tt; (path_unit _ _, fun n => _))).
  exact (transport (Rel tt) (path_unit b tt) r).
Defined. (* data: the instance the example below unfolds *)

Example dependent_choice_unit_at (Rel : Unit -> Unit -> HProp)
  (h : forall a, merely {b : Unit & Rel a b})
  : dependent_choice Rel h tt = hasdependentchoice_unit Rel h tt := idpath.
