(** The reversal of a list: its accumulator form, its length, its
    interaction with concatenation and [list_map], and that it is an
    involution.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.List.Theory, lines 242–328; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md).

    Contents:
    1. Reversal
    2. Examples

    Layer: Hierarchy. Dependencies: HoTT Basics, Types, Spaces.Nat.Core;
    Hierarchy List, ListLength.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.Overture Basics.Tactics Basics.PathGroupoids
  Basics.Trunc Basics.Equivalences Basics.Decidable Basics.Iff.
From HoTT Require Import Types.Paths Types.Unit Types.Prod Types.Sigma Types.Sum
  Types.Empty Types.Option Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength.

Local Set Universe Minimization ToSet.
Local Set Polymorphic Inductive Cumulativity.

Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Reversal *)

(** The length of [reverse_acc] is the sum of the lengths of the two lists. *)
Definition length_reverse_acc@{i|} {A : Type@{i}} (acc l : list A)
  : length (reverse_acc acc l) = length acc + length l.
Proof.
  symmetry.
  induction l as [|x l IHl] in acc |- * using list_ind@{i i}.
  - apply nat_add_zero_r.
  - rhs_V napply IHl.
    apply nat_add_succ_r.
Qed.

(** The length of [reverse] is the same as the length of the original list. *)
Definition length_reverse {A : Type} (l : list A)
  : length (reverse l) = length l.
Proof.
  rapply length_reverse_acc.
Qed.

(** The [list_map] of a [reverse_acc] is the [reverse_acc] of the [list_map] of the two lists. *)
Definition list_map_reverse_acc {A B : Type}
  (f : A -> B) (l l' : list A)
  : list_map f (reverse_acc l' l) = reverse_acc (list_map f l') (list_map f l).
Proof.
  revert l'; simple_list_induction l a l IHl; intro l'.
  1: reflexivity.
  apply IHl.
Qed.

(** The [list_map] of a reversed list is the reversed [list_map]. *)
Definition list_map_reverse {A B} (f : A -> B) (l : list A)
  : list_map f (reverse l) = reverse (list_map f l).
Proof.
  napply list_map_reverse_acc.
Qed.

(** [reverse_acc] is the same as concatenating the reversed list with the accumulator. *)
Definition reverse_acc_cons {A : Type} (l l' : list A)
  : reverse_acc l' l = reverse l ++ l'.
Proof.
  induction l as [|a l IHl] in l' |- *.
  1: reflexivity.
  lhs napply IHl.
  lhs napply (app_assoc _ [a]).
  f_ap; symmetry.
  apply IHl.
Qed.

(** The [reverse] of a [cons] is the concatenation of the [reverse] with the head. *)
Definition reverse_cons {A : Type} (a : A) (l : list A)
  : reverse (a :: l) = reverse l ++ [a].
Proof.
  induction l as [|b l IHl] in a |- *.
  1: reflexivity.
  rewrite IHl.
  rewrite <- app_assoc.
  cbn; apply reverse_acc_cons.
Qed.

(** The [reverse] of a concatenated list is the concatenation of the reversed lists in reverse order. *)
Definition reverse_app {A : Type} (l l' : list A)
  : reverse (l ++ l') = reverse l' ++ reverse l.
Proof.
  induction l as [|a l IHl] in l' |- *.
  1: symmetry; apply app_nil.
  simpl.
  lhs napply reverse_cons.
  rhs napply ap.
  2: napply reverse_cons.
  rhs napply app_assoc.
  napply (ap (fun l => l ++ [a])).
  exact (IHl l').
Qed.

(** [reverse] is involutive. *)
Definition reverse_reverse {A : Type} (l : list A)
  : reverse (reverse l) = l.
Proof.
  induction l.
  1: reflexivity.
  lhs napply ap.
  1: napply reverse_cons.
  lhs napply reverse_app.
  exact (ap _ IHl).
Qed.

(** * Examples *)

Example reverse_app_example
  : reverse ([1, 2] ++ [3]) = reverse [3] ++ reverse [1, 2] := idpath.
