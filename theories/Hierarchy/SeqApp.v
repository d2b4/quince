(** Joining two sequences end to end: [seq_app N D E] is
    [D 0, ..., D (N - 1), E 0, E 1, ...]. Its terms are those of [D]
    below [N] and those of [E] from [N] on ([seq_app_cases],
    [seq_app_left], [seq_app_right]). Measure/SemialgebraAlgebra joins
    finite disjoint unions with it.

    Original.

    Contents:
    1. Joining two sequences end to end

    Layer: Hierarchy.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core.

(** * 1. Joining two sequences end to end *)

(** [D 0, ..., D (N - 1), E 0, E 1, ...]. *)
Fixpoint seq_app {Y : Type} (N : nat) (D E : nat -> Y) : nat -> Y
  := match N with
     | O => E
     | S N' => fun k => match k with
                        | O => D O
                        | S k' => seq_app N' (fun i => D (S i)) E k'
                        end
     end.

Example seq_app_two_three : seq_app 2 (fun i => i) (fun j => (10 + j)%nat) 3 = 11%nat
  := idpath.

(** A term of [seq_app N D E] is a term of [D] below [N], and one of [E] from [N] on. *)
Lemma seq_app_cases {Y : Type} (N : nat) (D E : nat -> Y) (k : nat)
  : (((k < N)%nat * (seq_app N D E k = D k))
     + {j : nat & (((N + j)%nat = k) * (seq_app N D E k = E j))})%type.
Proof.
  revert D k. induction N as [| N IH]; intros D k.
  - right. exact (k; (idpath, idpath)).
  - destruct k as [| k].
    + left. exact (_, idpath).
    + destruct (IH (fun i => D (S i)) k) as [[l p] | [j [q p]]].
      * left. exact (leq_succ l, p).
      * right. exact (j; (ap S q, p)).
Qed.

Lemma seq_app_left {Y : Type} (N : nat) (D E : nat -> Y) (k : nat) (l : (k < N)%nat)
  : seq_app N D E k = D k.
Proof.
  destruct (seq_app_cases N D E k) as [[_ p] | [j [q _]]]; [exact p |].
  destruct q. destruct (lt_irrefl _ (leq_trans (leq_succ (leq_add_r N j)) l)).
Qed.

Lemma seq_app_right {Y : Type} (N : nat) (D E : nat -> Y) (j : nat)
  : seq_app N D E (N + j)%nat = E j.
Proof.
  revert D. induction N as [| N IH]; intro D; [reflexivity | exact (IH _)].
Qed.
