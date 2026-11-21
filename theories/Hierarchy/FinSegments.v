(** Initial segments of [nat] in the canonical finite sets: the number
    [nat_fin n k] below [n] that [k : Fin n] names and its complement,
    the successor modulo [n] and the modulo map [fin_nat]; Sperner's
    lemma in one dimension, a discrete intermediate value theorem.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Finite.Fin, lines 369–439; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); the proofs are upstream's, over the
    kernel's Spaces.Nat.Core and Quince's Hierarchy/Fin.

    Contents:
    1. Initial segments of nat
    2. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Spaces.Finite.Fin (lines 369–439:
    nat_fin to sperners_lemma_1d); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 64 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin.

Local Set Universe Minimization ToSet.

Local Open Scope path_scope.
Local Open Scope nat_scope.

(** * 1. Initial segments of nat *)

Definition nat_fin (n : nat) (k : Fin n) : nat.
Proof.
  simple_induction n n nf; intro k.
  - contradiction.
  - destruct k as [k|_].
    + exact (nf k).
    + exact n.
Defined. (* data: the number below n, which Examples compute *)

Definition nat_fin_inl (n : nat) (k : Fin n)
  : nat_fin n.+1 (inl k) = nat_fin n k
  := 1.

Definition nat_fin_compl (n : nat) (k : Fin n) : nat.
Proof.
  simple_induction n n nfc; intro k.
  - contradiction.
  - destruct k as [k|_].
    + exact (nfc k).+1.
    + exact 0.
Defined. (* data: the complement, which Examples compute *)

Definition nat_fin_compl_compl n k
  : (nat_fin n k + nat_fin_compl n k).+1 = n.
Proof.
  simple_induction n n IHn; intro k.
  - contradiction.
  - destruct k as [k|?]; simpl.
    + rewrite nat_add_comm.
      specialize (IHn k).
      rewrite nat_add_comm in IHn.
      exact (ap S IHn).
    + rewrite nat_add_comm; reflexivity.
Qed.

(** [fsucc_mod] is the successor function mod n *)
Definition fsucc_mod@{} {n : nat} : Fin n -> Fin n.
Proof.
  destruct n.
  1: exact idmap.
  intros [x|].
  - exact (fsucc x).
  - exact fin_zero.
Defined. (* data: the successor map, which fin_nat iterates *)

(** [fin_nat] allows us to convert a natural number into an element of a finite set. This can be thought of as the modulo map. *)
Fixpoint fin_nat {n : nat} (m : nat) : Fin n.+1
  := match m with
      | 0 => fin_zero
      | S m => fsucc_mod (fin_nat m)
     end.

(** The 1-dimensional version of Sperner's lemma says that given any finite sequence of decidable types, where the sequence starts with true and ends with false, we can find a point in the sequence where the sequence changes from true to false. This is like a discrete intermediate value theorem. *)
Fixpoint sperners_lemma_1d {n} :
  forall (f : Fin (n.+2) -> Type)
         {dprop : forall i, Decidable (f i)}
         (left_true : f fin_zero)
         (right_false : ~ f fin_last),
    {k : Fin n.+1 & f (fin_incl k) /\ ~ f (fsucc k)}.
Proof.
  intros ???.
  destruct n as [|n].
  - exists fin_zero. split; assumption.
  - destruct (dec (f (fin_incl fin_last))) as [prev_true|prev_false].
    + exists fin_last. split; assumption.
    + destruct (sperners_lemma_1d _ (f o fin_incl) _ left_true prev_false) as [k' [fleft fright]].
      exists (fin_incl k').
      split; assumption.
Defined. (* data: the point of change, which an Example computes *)

(** * 2. Examples *)

Example nat_fin_example
  : nat_fin 3 (fsucc (@fin_zero 1)) = 1 /\
    nat_fin_compl 3 (fsucc (@fin_zero 1)) = 1.
Proof. split; reflexivity. Qed.

Example fin_nat_example
  : fin_to_nat (@fin_nat 2 4) = 1 /\ fin_to_nat (fsucc_mod (@fin_last 2)) = 0.
Proof. split; reflexivity. Qed.

Example sperners_lemma_1d_example
  : fin_to_nat (sperners_lemma_1d (n := 2)
      (fun i => fin_to_nat i < 2) (dprop := fun _ => _) (_ : 0 < 2)
      (fun h : 3 < 2 => not_lt_zero_r 1 (leq_pred' (leq_pred' h)))).1 = 1.
Proof. reflexivity. Qed.
