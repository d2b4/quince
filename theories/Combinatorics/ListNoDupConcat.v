(** Lists without repetition built by [list_map], [++] and
    [list_concat]: the image under an injective map, two lists with no
    common member appended, and the concatenation of the lists
    [list_map (f a) lb], [a] in [la], for [f] injective in both
    arguments; membership of a concatenation; and the length of a
    concatenation of lists of one length.

    Written here; the statements are the usual ones about lists without
    repetition, with no source followed.

    Contents:
    1. Without repetition
    2. Length

    Layer: Combinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength.
From Quince.Combinatorics Require Import ListConcat ListNoDup.
Local Open Scope list_scope.

(** * 1. Without repetition *)

(** The image of a list without repetition under an injective map. *)
Lemma list_nodup_map {A B : Type} (f : A -> B)
    (hf : forall x y : A, f x = f y -> x = y) (l : list A)
  : list_nodup l -> list_nodup (list_map f l).
Proof.
  induction l as [| a l IH]; cbn.
  - exact idmap.
  - intros [ha hl]. refine (_, IH hl). intro h.
    destruct (inlist_map' f l (f a) h) as [y [e hy]].
    destruct (hf _ _ e). exact (ha hy).
Qed.

(** Two lists without repetition and with no common member append to
    one. *)
Lemma list_nodup_app {A : Type} (l l' : list A)
    (hd : forall x : A, InList x l -> InList x l' -> Empty)
  : list_nodup l -> list_nodup l' -> list_nodup (l ++ l').
Proof.
  induction l as [| a l IH]; cbn.
  - intros _ h. exact h.
  - intros [ha hl] hl'. refine (_, IH (fun x h => hd x (inr h)) hl hl').
    intro h. destruct ((equiv_inlist_app l l' a)^-1 h) as [h1 | h2].
    + exact (ha h1).
    + exact (hd a (inl idpath) h2).
Qed.

(** A member of the lists [f a b], [a] in [la] and [b] in [lb], is some
    [f a b]. *)
Lemma inlist_concat_map {A B C : Type} (f : A -> B -> C) (la : list A)
    (lb : list B) (x : C)
  : InList x (list_concat (list_map (fun a => list_map (f a) lb) la))
    -> {a : A & {b : B & InList a la * (f a b = x)}}.
Proof.
  induction la as [| a la IH]; cbn.
  - intros [].
  - intro h. destruct ((equiv_inlist_app _ _ x)^-1 h) as [h1 | h2].
    + destruct (inlist_map' (f a) lb x h1) as [b [e _]].
      exact (a; (b; (inl idpath, e))).
    + destruct (IH h2) as [a' [b [ha e]]]. exact (a'; (b; (inr ha, e))).
Qed.

(** The lists [f a b], [a] in [la] and [b] in [lb], concatenate to a
    list without repetition when [f] is injective in both arguments. *)
Lemma list_nodup_concat_map {A B C : Type} (f : A -> B -> C)
    (hf : forall a a' b b', f a b = f a' b' -> (a = a') * (b = b'))
    (la : list A) (lb : list B)
  : list_nodup la -> list_nodup lb
    -> list_nodup (list_concat (list_map (fun a => list_map (f a) lb) la)).
Proof.
  intros hla hlb. induction la as [| a la IH]; cbn.
  - exact tt.
  - destruct hla as [ha hla].
    refine (list_nodup_app _ _ _ (list_nodup_map (f a) _ lb hlb) (IH hla)).
    + intros x h1 h2.
      destruct (inlist_map' (f a) lb x h1) as [b [e _]].
      destruct (inlist_concat_map f la lb x h2) as [a' [b' [ha' e']]].
      destruct (fst (hf _ _ _ _ (e @ e'^))). exact (ha ha').
    + intros b b' e. exact (snd (hf _ _ _ _ e)).
Qed.

(** A member of a member of [ls] is a member of [list_concat ls]. *)
Lemma inlist_list_concat {A : Type} (ls : list (list A)) (l : list A)
    (x : A)
  : InList x l -> InList l ls -> InList x (list_concat ls).
Proof.
  intros hx. induction ls as [| l' ls IH]; cbn.
  - intros [].
  - intros [e | h]; apply (equiv_inlist_app _ _ x).
    + destruct e. exact (inl hx).
    + exact (inr (IH h)).
Qed.

(** * 2. Length *)

(** Concatenating lists all of length [c], one per member of [l]. *)
Lemma length_concat_map_const {A B : Type} (f : A -> list B) (c : nat)
    (hf : forall a : A, length (f a) = c) (l : list A)
  : length (list_concat (list_map f l)) = (length l * c)%nat.
Proof.
  induction l as [| a l IH]; cbn.
  - reflexivity.
  - rewrite length_app, hf, IH. reflexivity.
Qed.
