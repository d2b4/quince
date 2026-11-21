(** An element of a finite abelian group whose order every order
    divides. Any [a] and [b] have a [c] whose order both orders divide:
    CommuteOrder's [common_multiple_order] gives an element of positive
    order [c] in the relation [IsOrderOf], divided by both orders, and
    that order is [c]'s [elem_order]. Folding over an enumeration of the
    group gives an element whose order every order divides, so its
    order [m] has [xᵐ = e] for every [x].

    Original. The statement is Mathlib's
    [Monoid.exists_orderOf_eq_exponent] (GroupTheory.Exponent) in the
    form that every order divides the one found; nothing is copied.
    Orders of products, and the induction behind [common_order], are in
    CommuteOrder, for commuting elements of any monoid.

    Contents:
    1. A common multiple of two orders
    2. An element whose order every order divides

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Combinatorics Require Import FiniteTypes NatDivision.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid
  Group Power.
From Quince.Algebra Require Import ElementOrder MonoidOrder CommuteOrder.

Local Open Scope nat_scope.

Section OrderProduct.
  Context `{Funext} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsAbGroup op e inv}
    `{Finite A}.

  Local Notation pow := (@npow A op e).
  Local Notation ord := (elem_order (op := op) (e := e) (inv := inv)).

  (** * 1. A common multiple of two orders *)

  (** The orders of [a] and [b] both divide the order of [c]. *)
  Definition CommonOrder (a b c : A) : Type := (ord a | ord c) * (ord b | ord c).

  Theorem common_order (a b : A) : {c : A & CommonOrder a b c}.
  Proof.
    destruct (common_multiple_order (IsCommutativeMonoid0 := iscommutativemonoid_isabgroup)
                a _ (isorderof_elem_order a) (elem_order_pos a)
                b _ (isorderof_elem_order b) (elem_order_pos b)) as [c [n [[[hc _] ha] hb]]].
    pose proof (isorderof_unique c _ _ hc (isorderof_elem_order c)) as q.
    exists c. exact (transport (fun w => (ord a | w)) q ha, transport (fun w => (ord b | w)) q hb).
  Qed.

  (** * 2. An element whose order every order divides *)

  Lemma common_order_fin (N : nat) (f : Fin N -> A) : {c : A & forall i, (ord (f i) | ord c)}.
  Proof.
    induction N as [| N IH].
    - exists e. intros [].
    - destruct (IH (f o inl)) as [c hc]. destruct (common_order c (f (inr tt))) as [d [h1 h2]].
      exists d. intros [i | []]; [exact (nat_divides_trans (hc i) h1) | exact h2].
  Qed.

  Theorem exponent_element : merely {c : A & forall x, (ord x | ord c)}.
  Proof.
    pose proof (merely_equiv_fin A) as m. strip_truncations. apply tr.
    destruct (common_order_fin _ m^-1) as [c hc]. exists c. intro x.
    exact (transport (fun w => (ord w | ord c)) (eissect m x) (hc (m x))).
  Qed.

  Corollary pow_exponent_element : merely {c : A & forall x, pow x (ord c) = e}.
  Proof.
    pose proof exponent_element as m. strip_truncations. destruct m as [c hc].
    exact (tr (c; fun x => snd (pow_unit_iff_divides x _) (hc x))).
  Qed.

End OrderProduct.

(** In the trivial group [tt] serves itself. *)
Example common_order_unit `{Funext}
  : CommonOrder (op := fun _ _ : Unit => tt) (e := tt) (inv := fun _ => tt)
      (IsAbGroup0 := isabgroup_unit) tt tt tt
  := (nat_divides_refl _, nat_divides_refl _).
