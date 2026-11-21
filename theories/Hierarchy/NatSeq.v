(** Sequences [nat -> X]: tail and cons, and agreement of two
    sequences below [n], by a bound ([seq_agree_lt]) and inductively
    ([seq_agree_inductive]), the two forms logically equivalent.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.NatSeq.Core; the Coq-HoTT contributors. The module is outside
    the closed core of Coq-HoTT (docs/standards/kernel.md).

    Contents:
    1. Operations on sequences
    2. Equivalence relations on sequences
    3. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Spaces.NatSeq.Core; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 59 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.

Local Open Scope nat_scope.
Local Open Scope type_scope.

(** ** Operations on sequences *)

(** Shift of a sequence by 1 to the left. *)
Definition seq_tail {X : Type} (u : nat -> X) : (nat -> X) := u o S.

(** Add a term to the start of a sequence. *)
Definition seq_cons {X : Type} : X -> (nat -> X) -> (nat -> X).
Proof.
  intros x u [|n].
  - exact x.
  - exact (u n).
Defined. (* data: it builds the sequence or list *)

Definition seq_cons_head_tail {X : Type} (u : nat -> X)
  : seq_cons (u 0) (seq_tail u) == u.
Proof.
  by intros [|n].
Qed.

Definition tail_cons {X : Type} (u : nat -> X) {x : X} : seq_tail (seq_cons x u) == u
  := fun _ => idpath.

(** ** Equivalence relations on sequences.  *)

(** For every [n : nat], we define a relation between two sequences that holds if and only if their first [n] terms are equal. *)
Definition seq_agree_lt {X : Type} (n : nat) (s t : nat -> X) : Type
  := forall (m : nat), m < n -> s m = t m.

(** [seq_agree_lt] has an equivalent inductive definition. We don't use this equivalence, but include it in case it is useful in future work. *)
Definition seq_agree_inductive {X : Type} (n : nat) (s t : nat -> X) : Type.
Proof.
  induction n in s, t |- *.
  - exact Unit.
  - exact ((s 0 = t 0) * (IHn (seq_tail s) (seq_tail t))).
Defined. (* data: the type of agreement, by recursion on n *)

Definition seq_agree_inductive_seq_agree_lt {X : Type} {n : nat}
  {s t : nat -> X} (h : seq_agree_lt n s t)
  : seq_agree_inductive n s t.
Proof.
  induction n in s, t, h |- *.
  - exact tt.
  - simpl.
    exact (h 0 _, IHn _ _ (fun m hm => h m.+1 (_ hm))).
Defined. (* data: membership and for_all are proof-relevant, and the witness is the result *)

Definition seq_agree_lt_seq_agree_inductive {X : Type} {n : nat}
  {s t : nat -> X} (h : seq_agree_inductive n s t)
  : seq_agree_lt n s t.
Proof.
  intros m hm.
  induction m in n, s, t, h, hm |- *.
  - revert n hm h; napply gt_zero_ind; intros n h.
    exact (fst h).
  - induction n.
    + contradiction (not_lt_zero_r _ hm).
    + exact (IHm _ (seq_tail s) (seq_tail t) (snd h) _).
Defined. (* data: membership and for_all are proof-relevant, and the witness is the result *)

Definition seq_agree_lt_iff_seq_agree_inductive
  {X : Type} {n : nat} {s t : nat -> X}
  : seq_agree_lt n s t <-> seq_agree_inductive n s t
  := (fun h => seq_agree_inductive_seq_agree_lt h,
      fun h => seq_agree_lt_seq_agree_inductive h).

(** * Examples *)

Example seq_tail_example : seq_tail (fun n => n.+1) 2 = 4 := idpath.
Example seq_cons_example : (seq_cons 7 idmap 0, seq_cons 7 idmap 3) = (7, 2) := idpath.
Example seq_agree_lt_example : seq_agree_lt 0 (fun _ => 0) (fun _ => 1)
  := fun m H => Empty_rec (not_lt_zero_r m H).
Example seq_agree_inductive_example
  : seq_agree_inductive 2 idmap (fun n => n)
  := (idpath, (idpath, tt)).
