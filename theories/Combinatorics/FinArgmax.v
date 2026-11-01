(** The argmax of a family over a finite type, for any reflexive,
    transitive relation [le] with a dichotomy [le x y + le y x]: along
    an enumeration [Fin (S m)] a point where the family is largest is
    found by comparing, and on a finite type [X] that is merely
    inhabited an argmax merely exists. Analysis/FiniteArgmax takes
    [le] to be the order of the reals, Complexity/DecisionTree the
    order of [nat], whose dichotomy [leq_dich] is here. Example: over [Fin 2] in [nat], the family [1, 3]
    has its argmax at the second point.

    Original; it states once the two proofs Analysis/FiniteArgmax and
    Complexity/DecisionTree had each given for their own order.

    Contents:
    1. Argmax along an enumeration
    2. Argmax over a finite type
    3. Examples

    Layer: Combinatorics.
    Dependencies: Combinatorics FiniteType; Hierarchy Fin; HoTT Basics,
    Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin.
From Quince.Combinatorics Require Import FiniteType.

Section FinArgmax.

  Context {A : Type} (le : A -> A -> Type)
    (le_refl : forall x, le x x)
    (le_trans : forall x y z, le x y -> le y z -> le x z)
    (le_dich : forall x y, le x y + le y x).

  (** * 1. Argmax along an enumeration *)

  Definition fin_argmax_by (m : nat) (g : Fin (S m) -> A)
    : {k : Fin (S m) & forall j, le (g j) (g k)}.
  Proof.
    induction m as [| m IH].
    - exists (inr tt). intros [[] | []]. exact (le_refl _).
    - destruct (IH (fun j => g (inl j))) as [k hk].
      destruct (le_dich (g (inl k)) (g (inr tt))) as [l | l].
      + exists (inr tt). intros [j | []].
        * exact (le_trans _ _ _ (hk j) l).
        * exact (le_refl _).
      + exists (inl k). intros [j | []].
        * exact (hk j).
        * exact l.
  Defined. (* data: its value is computed with *)

  Definition fin_argmax_at_by (n : nat) (k0 : Fin n) (g : Fin n -> A)
    : {k : Fin n & forall j, le (g j) (g k)}.
  Proof. destruct n as [| n]; [destruct k0 | exact (fin_argmax_by n g)]. Defined. (* data: its value is computed with *)

  (** * 2. Argmax over a finite type *)

  Lemma argmax_merely_by {X : Type} `{Finite X} (g : X -> A) (x0 : merely X)
    : merely {a : X & forall a', le (g a') (g a)}.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    destruct (fin_argmax_at_by _ (e x0) (fun k => g (e^-1 k))) as [k hk].
    refine (tr (e^-1 k; fun a' => _)).
    exact (transport (fun y => le (g y) _) (eissect e a') (hk (e a'))).
  Qed.

End FinArgmax.

(** The dichotomy of [nat]'s order, in the form the section takes. *)
Definition leq_dich (x y : nat) : (x <= y)%nat + (y <= x)%nat
  := match leq_dichotomy x y with inl l => inl l | inr l => inr (leq_lt l) end.

(** * 3. Examples *)

Local Open Scope nat_scope.

Example fin_argmax_by_two
  : (fin_argmax_by (fun x y : nat => x <= y) (fun x => leq_refl x)
       (fun x y z => @leq_trans x y z) leq_dich 1
       (fun k => match k with inl _ => 1 | inr _ => 3 end)).1 = inr tt.
Proof. reflexivity. Qed.
