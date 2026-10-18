(** Pairing elements with their inverses. In a commutative monoid, let
    [iv] be a map that on the members of a list is an involution giving
    right inverses. A list without repetition that is closed under [iv]
    and has no fixed point of [iv] has product one: its head [x] meets
    [iv x] later in the list, the pair contributes [x * iv x = 1], and
    the rest of the list keeps all four properties. This is the
    combinatorial core of Wilson's theorem.

    Original; the argument is Gauss's pairing proof of Wilson's theorem
    (Disquisitiones Arithmeticae, art. 77), stated over lists.

    Contents:
    1. The pairing lemma
    2. Examples

    Layer: Algebra.
    Dependencies: Combinatorics ListSum, Permutation, PermutationCons,
    ListNoDup; Hierarchy Operations, Notations, Monoid; HoTT Basics,
    Types, Spaces.Nat, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum Permutation PermutationCons ListNoDup.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The pairing lemma *)

Section InversePairs.

  Context {A : Type} `{Mult A, One A} `{!IsCommutativeMonoid (A := A) mult one}
    (iv : A -> A).

  Definition IsInverseOn (l : list A) : Type
    := forall y, InList y l -> (y * iv y = 1) * (iv (iv y) = y).

  Definition IsInverseClosed (l : list A) : Type := forall y, InList y l -> InList (iv y) l.

  Definition IsFixedPointFree (l : list A) : Type := forall y, InList y l -> iv y <> y.

  (** The rest of a list after its head and the head's inverse. *)
  Lemma inverse_pairs_step (x : A) (rest : list A) (io : IsInverseOn (x :: rest))
    (h : list_nodup (x :: rest))
    (cl : IsInverseClosed (x :: rest)) (nf : IsFixedPointFree (x :: rest))
    : {r : list A & ((length rest = S (length r)) * (list_prod (x :: rest) = list_prod r)
                    * IsInverseOn r * list_nodup r * IsInverseClosed r * IsFixedPointFree r)%type}.
  Proof.
    assert (ix : InList (iv x) rest).
    { destruct (cl x (inl idpath)) as [e | i]; [elim (nf x (inl idpath) e^) | exact i]. }
    pose (s := perm_select (iv x) rest ix).
    pose (nd := nodup_select (iv x) rest ix (snd h)).
    pose (inr' := fun y (j : InList y (list_select (iv x) rest ix))
                  => perm_inlist (perm_sym s) y (inr j)).
    refine (list_select (iv x) rest ix; ((((((length_select _ _ ix, _), _), snd nd), _), _))).
    - refine (ap (mult x) (perm_list_prod s) @ sg_assoc (op := mult) _ _ _ @ _).
      exact (ap (fun w => w * _) (fst (io x (inl idpath))) @ monoid_unit_l _).
    - intros y j. exact (io y (inr (inr' y j))).
    - intros y j. pose (jr := inr' y j). pose (iv_iv := fun w (i : InList w (x :: rest)) => snd (io w i)).
      destruct (cl y (inr jr)) as [e | k].
      + elim (fst nd (transport (fun w => InList w _) (ap iv e @ iv_iv y (inr jr))^ j)).
      + apply (inlist_select _ _ _ ix k). intro e.
        exact (fst h (transport (fun w => InList w rest)
                        ((iv_iv x (inl idpath))^ @ ap iv e @ iv_iv y (inr jr))^ jr)).
    - intros y j. exact (nf y (inr (inr' y j))).
  Defined.

  Theorem inverse_pairs_prod (l : list A) (io : IsInverseOn l) (h : list_nodup l)
    (cl : IsInverseClosed l) (nf : IsFixedPointFree l) : list_prod l = 1.
  Proof.
    pose (k := length l). assert (e : length l = k) by reflexivity. clearbody k.
    revert l e io h cl nf. induction k as [k IH] using nat_ind_strong.
    intros [| x rest] e io h cl nf; [reflexivity |].
    destruct (inverse_pairs_step x rest io h cl nf) as [r [[[[[lr pr] ior] hr] clr] nfr]].
    refine (pr @ IH (length r) _ r idpath ior hr clr nfr).
    rewrite <- e. change (length r < S (length rest))%nat. rewrite lr. exact _.
  Qed.

  (** * 2. Examples *)

  Example inverse_closed_nil : IsInverseClosed nil := fun y i => Empty_rec i.

  Example inverse_closed_pair (x : A) (e : iv (iv x) = x) : IsInverseClosed (x :: iv x :: nil).
  Proof.
    intros y [p | [p | []]]; destruct p.
    - exact (inr (inl idpath)).
    - exact (inl e^).
  Defined.

End InversePairs.
