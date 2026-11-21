(** The sequences [seq n] and [seq_rev n] of the naturals below [n]:
    their lengths, entries and members, and lists given by functions
    on their indices.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.List.Theory, lines 827–1022; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md).

    Contents:
    1. Sequences
    2. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Spaces.List.Theory (lines 827–1022:
    sequences); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 175 upstream
    lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.Overture Basics.Tactics Basics.PathGroupoids
  Basics.Trunc Basics.Equivalences Basics.Decidable.
From HoTT Require Import Types.Paths Types.Sigma Types.Sum
  Types.Empty Types.Option Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength ListReverse ListNth.

Local Set Universe Minimization ToSet.
Local Set Polymorphic Inductive Cumulativity.

Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Sequences *)

(** The length of a reverse sequence of [n] numbers is [n]. *)
Definition length_seq_rev@{} (n : nat)
  : length (seq_rev n) = n.
Proof.
  induction n as [|n IHn].
  1: reflexivity.
  cbn; f_ap.
Qed.

(** The length of a sequence of [n] numbers is [n]. *)
Definition length_seq@{} (n : nat)
  : length (seq n) = n.
Proof.
  lhs napply length_reverse.
  apply length_seq_rev.
Qed.

(** The reversed sequence of [n.+1] numbers is the [n] followed by the rest of the reversed sequence. *)
Definition seq_rev_cons@{} (n : nat)
  : seq_rev n.+1 = n :: seq_rev n
  := idpath.

(** The sequence of [n.+1] numbers is the sequence of [n] numbers concatenated with [[n]]. *)
Definition seq_succ@{} (n : nat)
  : seq n.+1 = seq n ++ [n].
Proof.
  apply reverse_cons.
Qed.

(** Alternate definition of [seq_rev] that keeps the proofs of the entries being [< n]. *)
Definition seq_rev'@{} (n : nat) : list {k : nat & k < n}.
Proof.
  transparent assert (f : (forall n, {k : nat & k < n}
    -> {k : nat & k < n.+1})).
  { intros m.
    snapply (functor_sigma idmap).
    intros k H.
    exact (leq_succ_r H). }
  induction n as [|n IHn].
  1: exact nil.
  nrefine ((n; _) :: list_map (f n) IHn).
  exact _.
Defined. (* data: it builds the sequence or list *)

(** Alternate definition of [seq] that keeps the proofs of the entries being [< n]. *)
Definition seq'@{} (n : nat) : list {k : nat & k < n}
  := reverse (seq_rev' n).

(** The length of [seq_rev' n] is [n]. *)
Definition length_seq_rev'@{} (n : nat)
  : length (seq_rev' n) = n.
Proof.
  induction n as [|n IHn].
  1: reflexivity.
  cbn; f_ap.
  lhs napply length_list_map.
  exact IHn.
Qed.

(** The length of [seq' n] is [n]. *)
Definition length_seq'@{} (n : nat)
  : length (seq' n) = n.
Proof.
  lhs napply length_reverse.
  apply length_seq_rev'.
Qed.

(** The [list_map] of first projections on [seq_rev' n] is [seq_rev n]. *)
Definition seq_rev_seq_rev'@{} (n : nat)
  : list_map pr1 (seq_rev' n) = seq_rev n.
Proof.
  induction n as [|n IHn].
  1: reflexivity.
  simpl; f_ap.
  lhs_V napply list_map_compose.
  exact IHn.
Qed.

(** The [list_map] of first projections on [seq' n] is [seq n]. *)
Definition seq_seq'@{} (n : nat)
  : list_map pr1 (seq' n) = seq n.
Proof.
  lhs napply list_map_reverse_acc.
  apply (ap reverse).
  apply seq_rev_seq_rev'.
Qed.

(** The [nth] element of a [seq_rev] is [n - i.+1]. *)
Definition nth_seq_rev@{} {n i} (H : i < n)
  : nth (seq_rev n) i = Some (n - i.+1).
Proof.
  induction i as [|i IHi] in n, H |- *.
  - induction n.
    1: destruct (not_lt_zero_r _ H).
    cbn; by rewrite nat_sub_zero_r.
  - induction n as [|n IHn].
    1: destruct (not_lt_zero_r _ H).
    by apply IHi, leq_pred'.
Qed.

(** The [nth] element of a [seq] is [i]. *)
Definition nth_seq@{} {n i} (H : i < n)
  : nth (seq n) i = Some i.
Proof.
  induction n.
  1: destruct (not_lt_zero_r _ H).
  rewrite seq_succ.
  destruct (dec (i < n)) as [H'|H'].
  - lhs napply nth_app.
    1: by rewrite length_seq.
    by apply IHn.
  - apply geq_iff_not_lt in H'.
    apply leq_pred' in H.
    destruct (leq_antisym H H').
    lhs napply nth_last.
    { rewrite length_app.
      rewrite nat_add_comm.
      apply length_seq. }
    napply last_app.
Qed.

(** The [nth'] element of a [seq'] is [i]. *)
Definition nth'_seq'@{} (n i : nat) (H : i < length (seq' n))
  : (nth' (seq' n) i H).1 = i.
Proof.
  unshelve lhs_V napply nth'_list_map.
  1: by rewrite length_list_map.
  unshelve lhs napply (ap011D (fun x y => nth' x _ y) _ idpath).
  2: apply seq_seq'.
  apply isinj_some.
  lhs_V napply nth_nth'.
  apply nth_seq.
  by rewrite length_seq' in H.
Qed.

Definition inlist_seq@{} (n : nat) x
  : InList x (seq n) <~> (x < n).
Proof.
  simple_induction n n IHn.
  { symmetry; apply equiv_to_empty.
    apply not_lt_zero_r. }
  refine (_ oE equiv_transport _ (seq_succ _)).
  nrefine (_ oE (equiv_inlist_app _ _ _)^-1).
  nrefine (_ oE equiv_functor_sum' (B':=x = n) IHn _).
  2: { simpl.
       exact (equiv_path_inverse _ _ oE sum_empty_r@{Set} _). }
  nrefine (_ oE equiv_leq_lt_or_eq^-1).
  rapply equiv_iff_hprop.
Qed.

(** Turning a finite sequence into a list. *)
Definition Build_list {A : Type} (n : nat)
  (f : forall (i : nat), (i < n) -> A)
  : list A
  := list_map (fun '(i; Hi) => f i Hi) (seq' n).

Definition length_Build_list {A : Type} (n : nat)
  (f : forall (i : nat), (i < n) -> A)
  : length (Build_list n f) = n.
Proof.
  lhs napply length_list_map.
  apply length_seq'.
Qed.

Definition nth'_Build_list {A : Type} {n : nat}
  (f : forall (i : nat), (i < n) -> A) {i : nat} (Hi : i < n)
  (Hi' : i < length (Build_list n f))
  : nth' (Build_list n f) i Hi' = f i Hi.
Proof.
  unshelve lhs snrefine (nth'_list_map _ _ _ (_^ # Hi) _).
  1: napply length_seq'.
  snapply ap011D.
  1: napply nth'_seq'.
  rapply path_ishprop.
Qed.

(** Restriction of an infinite sequence to a list of specified length. *)
Definition list_restrict {A : Type} (s : nat -> A) (n : nat) : list A
  := Build_list n (fun m _ => s m).

Definition length_list_restrict {A : Type} (s : nat -> A) (n : nat)
  : length (list_restrict s n) = n
  := length_Build_list _ _.

(** [nth'] of the restriction of a sequence is the corresponding term of the sequence. *)
Definition nth'_list_restrict {A : Type} (s : nat -> A) {n : nat}
  {i : nat} (Hi : i < length (list_restrict s n))
  : nth' (list_restrict s n) i Hi = s i.
Proof.
  unshelve lhs snapply nth'_list_map.
  - exact ((length_list_restrict _ _ @ (length_seq' n)^) # Hi).
  - exact (ap s (nth'_seq' _ _ _)).
Qed.

(** * Examples *)

Example seq_rev'_example : list_map pr1 (seq_rev' 3) = [2, 1, 0] := idpath.
Example seq'_example : list_map pr1 (seq' 3) = [0, 1, 2] := idpath.
Example Build_list_example : Build_list 3 (fun i _ => i * i) = [0, 1, 4] := idpath.
Example list_restrict_example : list_restrict S 3 = [1, 2, 3] := idpath.
