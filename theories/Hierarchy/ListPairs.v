(** Lists of facts and two ways of building a list: [for_all] across
    implication, pairs, concatenation and [list_map], in both
    directions; [pairs_map f xs ys], all [f x y] for [x] in [xs] and
    [y] in [ys], with [for_all] across it; and [fin_list m f], the
    entries of a family [f : Fin m -> X], last first, with [for_all]
    and membership read back as statements about [f], and [list_map g]
    of it the list of [g o f] ([fin_list_map]).

    Original. One copy of the list helpers that Numbers/FourierMotzkin,
    Optimization/ListBounds, Optimization/Farkas, Combinatorics/ListConcat
    and Tensor/ExteriorWords each kept (known defect S14-5).

    Contents:
    1. Lists of facts
    2. Pairs
    3. The list of a finite family

    Layer: Hierarchy.
    Dependencies: Hierarchy List, ListTheory, FinSets; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List ListTheory FinSets.
Local Open Scope list_scope.

(** * 1. Lists of facts *)

Section ForAll.

  Lemma for_all_weaken {A : Type} (P Q : A -> Type) (k : forall x, P x -> Q x)
    (l : list A) : for_all P l -> for_all Q l.
  Proof.
    induction l as [| x l IH]; cbn; [exact idmap |].
    intros [p h]. exact (k x p, IH h).
  Qed.

  Lemma for_all_zip {A : Type} (P Q : A -> Type) (l : list A)
    : for_all P l -> for_all Q l -> for_all (fun x => prod (P x) (Q x)) l.
  Proof.
    induction l as [| x l IH]; cbn; [exact (fun _ _ => tt) |].
    intros [p h] [q h']. exact ((p, q), IH h h').
  Qed.

  Lemma for_all_app_split {A : Type} (P : A -> Type) (l l' : list A)
    : for_all P (l ++ l') -> for_all P l * for_all P l'.
  Proof.
    induction l as [| x l IH]; cbn; [exact (fun h => (tt, h)) |].
    intros [p h]. exact ((p, fst (IH h)), snd (IH h)).
  Qed.

  Lemma for_all_app {A : Type} (P : A -> Type) (l l' : list A)
    : for_all P l -> for_all P l' -> for_all P (l ++ l').
  Proof.
    induction l as [| x l IH]; cbn; [exact (fun _ h => h) |].
    intros [p h] h'. exact (p, IH h h').
  Qed.

  Lemma for_all_list_map_inv {A B : Type} (P : B -> Type) (f : A -> B) (l : list A)
    : for_all P (list_map f l) -> for_all (P o f) l.
  Proof.
    induction l as [| x l IH]; cbn; [exact idmap |].
    intros [p h]. exact (p, IH h).
  Qed.

End ForAll.

(** * 2. Pairs *)

(** All [f x y] for [x] in [xs] and [y] in [ys]. *)
Fixpoint pairs_map {A B C : Type} (f : A -> B -> C) (xs : list A) (ys : list B) : list C :=
  match xs with
  | nil => nil
  | x :: xs' => list_map (f x) ys ++ pairs_map f xs' ys
  end.

Example pairs_map_two {A B C : Type} (f : A -> B -> C) (x x' : A) (y : B)
  : pairs_map f (x :: x' :: nil) (y :: nil) = f x y :: f x' y :: nil := idpath.

Section Pairs.

  Lemma for_all_pairs_map {A B C : Type} (P : A -> Type) (Q : B -> Type) (R : C -> Type)
    (f : A -> B -> C) (k : forall x y, P x -> Q y -> R (f x y)) (xs : list A) (ys : list B)
    (hx : for_all P xs) (hy : for_all Q ys) : for_all R (pairs_map f xs ys).
  Proof.
    induction xs as [| x xs IH]; cbn; [exact tt |].
    destruct hx as [px hx]. apply for_all_app; [| exact (IH hx)].
    exact (for_all_list_map Q R (f x) (fun y => k x y px) ys hy).
  Qed.

  Lemma for_all_pairs_map_inv {A B C : Type} (R : C -> Type) (f : A -> B -> C)
    (xs : list A) (ys : list B) (h : for_all R (pairs_map f xs ys))
    : for_all (fun x => for_all (fun y => R (f x y)) ys) xs.
  Proof.
    induction xs as [| x xs IH]; cbn; [exact tt |].
    destruct (for_all_app_split R _ _ h) as [h1 h2].
    exact (for_all_list_map_inv R (f x) ys h1, IH h2).
  Qed.

End Pairs.

(** * 3. The list of a finite family *)

(** The list [f (m - 1), ..., f 0]. *)
Fixpoint fin_list {X : Type} (m : nat) : (Fin m -> X) -> list X :=
  match m with
  | O => fun _ => nil
  | S m => fun f => f (inr tt) :: fin_list m (fun k => f (inl k))
  end.

Example fin_list_two {X : Type} (f : Fin 2 -> X)
  : fin_list 2 f = f (inr tt) :: f (inl (inr tt)) :: nil := idpath.

Section FinList.

  Lemma for_all_fin_list {X : Type} (P : X -> Type) (m : nat) (f : Fin m -> X)
    (h : for_all P (fin_list m f)) (i : Fin m) : P (f i).
  Proof.
    induction m as [| m IH]; [destruct i |].
    destruct i as [i | []]; [exact (IH _ (snd h) i) | exact (fst h)].
  Qed.

  Lemma inlist_fin_list {X : Type} (m : nat) (f : Fin m -> X) (r : X)
    (h : InList r (fin_list m f)) : {i : Fin m & f i = r}.
  Proof.
    induction m as [| m IH]; [destruct h |].
    destruct h as [e | h]; [exact (inr tt; e) |].
    destruct (IH _ h) as [i e]. exact (inl i; e).
  Qed.

  Lemma fin_list_map {X Y : Type} (g : X -> Y) (m : nat) (f : Fin m -> X)
    : fin_list m (fun k => g (f k)) = list_map g (fin_list m f).
  Proof.
    induction m as [| m IH]; [reflexivity |].
    exact (ap (cons _) (IH (fun k => f (inl k)))).
  Qed.

End FinList.
