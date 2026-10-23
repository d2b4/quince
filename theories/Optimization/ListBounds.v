(** Lists for Fourier-Motzkin elimination: [pairs_map f xs ys], all
    [f x y] for [x] in [xs] and [y] in [ys]; [for_all] across
    implication, pairs, concatenation, [list_map] and [pairs_map], in
    both directions; and, over an ordered field, a point above every
    element of one list and below every element of another when each
    element of the first is below each element of the second, chosen
    by comparing, so computed from the field's trichotomy.

    Original, for Optimization/FourierMotzkinStep. Numbers/FourierMotzkin
    has its own list helpers, which this layer may not import.

    Contents:
    1. Pairs, and lists of facts
    2. A point between two lists of bounds

    Layer: Optimization.
    Dependencies: Numbers Linarith; Hierarchy Operations, Notations,
    Orders, OrderedRing, OrderedField; HoTT Basics, Types, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing OrderedField.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Pairs, and lists of facts *)

(** All [f x y] for [x] in [xs] and [y] in [ys]. *)
Fixpoint pairs_map {A B C : Type} (f : A -> B -> C) (xs : list A) (ys : list B) : list C :=
  match xs with
  | nil => nil
  | x :: xs' => list_map (f x) ys ++ pairs_map f xs' ys
  end.

Example pairs_map_cons {A B C : Type} (f : A -> B -> C) (x : A) (y : B)
  : pairs_map f (x :: nil) (y :: nil) = f x y :: nil := idpath.

Section ListLemmas.

  Definition for_all_impl {A : Type} (P Q : A -> Type) (f : forall x, P x -> Q x)
    (l : list A) : for_all P l -> for_all Q l.
  Proof.
    induction l as [| x l IH]; cbn; [exact idmap |].
    intros [p h]. exact (f x p, IH h).
  Qed.

  Definition for_all_zip {A : Type} (P Q : A -> Type) (l : list A)
    : for_all P l -> for_all Q l -> for_all (fun x => prod (P x) (Q x)) l.
  Proof.
    induction l as [| x l IH]; cbn; [exact (fun _ _ => tt) |].
    intros [p h] [q h']. exact ((p, q), IH h h').
  Qed.

  Definition for_all_app_split {A : Type} (P : A -> Type) (l l' : list A)
    : for_all P (l ++ l') -> for_all P l * for_all P l'.
  Proof.
    induction l as [| x l IH]; cbn; [exact (fun h => (tt, h)) |].
    intros [p h]. exact ((p, fst (IH h)), snd (IH h)).
  Qed.

  Definition for_all_app_join {A : Type} (P : A -> Type) (l l' : list A)
    : for_all P l -> for_all P l' -> for_all P (l ++ l').
  Proof.
    induction l as [| x l IH]; cbn; [exact (fun _ h => h) |].
    intros [p h] h'. exact (p, IH h h').
  Qed.

  Definition for_all_pairs_map {A B C : Type} (P : A -> Type) (Q : B -> Type) (R : C -> Type)
    (f : A -> B -> C) (k : forall x y, P x -> Q y -> R (f x y)) (xs : list A) (ys : list B)
    (hx : for_all P xs) (hy : for_all Q ys) : for_all R (pairs_map f xs ys).
  Proof.
    induction xs as [| x xs IH]; cbn; [exact tt |].
    destruct hx as [px hx]. apply for_all_app_join; [| exact (IH hx)].
    exact (for_all_list_map Q R (f x) (fun y => k x y px) ys hy).
  Qed.

  Definition for_all_list_map_inv {A B : Type} (P : B -> Type) (f : A -> B) (l : list A)
    : for_all P (list_map f l) -> for_all (P o f) l.
  Proof.
    induction l as [| x l IH]; cbn; [exact idmap |].
    intros [p h]. exact (p, IH h).
  Qed.

  Definition for_all_pairs_map_inv {A B C : Type} (R : C -> Type) (f : A -> B -> C)
    (xs : list A) (ys : list B) (h : for_all R (pairs_map f xs ys))
    : for_all (fun x => for_all (fun y => R (f x y)) ys) xs.
  Proof.
    induction xs as [| x xs IH]; cbn; [exact tt |].
    destruct (for_all_app_split R _ _ h) as [h1 h2].
    exact (for_all_list_map_inv R (f x) ys h1, IH h2).
  Qed.

End ListLemmas.

(** * 2. A point between two lists of bounds *)

Section Between.

  Context {F : Type} `{IsOrderedField F}.

  (** A point above every lower bound and below every upper bound, when
      each lower bound is below each upper bound. *)
  Lemma between_bounds (lows highs : list F)
    (h : for_all (fun u => for_all (fun l => l ≤ u) lows) highs)
    : {t : F & prod (for_all (fun l => l ≤ t) lows) (for_all (fun u => t ≤ u) highs)}.
  Proof.
    revert highs h. induction lows as [| l lows IH]; intros highs h.
    - induction highs as [| u highs IHh]; [exact (0; (tt, tt)) |].
      destruct (IHh (snd h)) as [t [_ ht]].
      destruct (le_lt_dec t u) as [k | k].
      + exact (t; (tt, (k, ht))).
      + refine (u; (tt, (_, _))); [linarith |].
        refine (for_all_impl (fun w => t ≤ w) (fun w => u ≤ w) _ highs ht). intros w q. linarith.
    - destruct (IH highs (for_all_impl _ _ (fun _ q => snd q) highs h)) as [t [hl hu]].
      pose proof (for_all_impl _ _ (fun _ q => fst q) highs h) as h1. cbn in h1.
      destruct (le_lt_dec l t) as [k | k].
      + exact (t; ((k, hl), hu)).
      + refine (l; ((_, for_all_impl (fun w => w ≤ t) (fun w => w ≤ l) _ lows hl), h1)).
        * linarith.
        * intros w q. linarith.
  Defined. (* computes: the point is chosen by comparing, so the example reduces *)

  Example between_bounds_nil : (between_bounds nil nil tt).1 = 0 := idpath.

End Between.
