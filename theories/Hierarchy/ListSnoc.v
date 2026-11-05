(** Words read from their last letter. [last_split w] is the last
    letter of [w] with the word before it, or nothing for the empty
    word; it sends [w ++ [j]] to [(w, j)]. Every word is empty or of the
    form [v ++ [j]], and [w ++ [j]] is one letter longer than [w].
    [snoc_family f Q] is [f] at the empty word and [Q j v] at [v ++ [j]]:
    a family indexed by words built from families indexed by their last
    letter, as Differential/CkOn builds iterated partials. Examples: both
    definitions at a word of two letters.

    Original.

    Layer: Hierarchy.
    Dependencies: HoTT Basics, Types, Spaces.Nat.Core; Hierarchy List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.

Local Open Scope list_scope.

(** The last letter of a word and the word before it. *)
Fixpoint last_split {A : Type} (w : list A) : option (list A * A)
  := match w with
     | nil => None
     | a :: w' => match last_split w' with
                  | None => Some (nil, a)
                  | Some (v, j) => Some (a :: v, j)
                  end
     end.

Example last_split_two {A : Type} (i j : A) : last_split (i :: [j]) = Some ([i], j)
  := idpath.

Lemma last_split_snoc {A : Type} (w : list A) (j : A) : last_split (w ++ [j]) = Some (w, j).
Proof.
  induction w as [| a w IH]; [reflexivity|].
  cbn. rewrite IH. reflexivity.
Qed.

(** Every word is empty or ends in a letter. *)
Lemma nil_or_snoc {A : Type} (w : list A) : (w = nil) + {v : list A & {j : A & w = v ++ [j]}}.
Proof.
  induction w as [| a w IH]; [exact (inl idpath)|].
  right. destruct IH as [e | [v [j e]]].
  - exact (nil; (a; ap (cons a) e)).
  - exact (a :: v; (j; ap (cons a) e)).
Qed.

Lemma length_snoc {A : Type} (w : list A) (j : A) : length (w ++ [j]) = S (length w).
Proof. induction w as [| a w IH]; [reflexivity|]. exact (ap S IH). Qed.

(** The family that is [f] at the empty word and [Q j v] at [v ++ [j]]. *)
Definition snoc_family {A B : Type} (f : B) (Q : A -> list A -> B) (w : list A) : B
  := match last_split w with
     | None => f
     | Some (v, j) => Q j v
     end.

Lemma snoc_family_snoc {A B : Type} (f : B) (Q : A -> list A -> B) (w : list A) (j : A)
  : snoc_family f Q (w ++ [j]) = Q j w.
Proof. unfold snoc_family. rewrite last_split_snoc. reflexivity. Qed.

Example snoc_family_two {A B : Type} (f : B) (Q : A -> list A -> B) (i j : A)
  : snoc_family f Q (i :: [j]) = Q j [i]
  := idpath.
