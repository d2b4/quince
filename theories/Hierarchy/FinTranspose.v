(** Transpositions of the canonical finite sets: the swap of the last
    two elements of [Fin n.+2], and the swap of the last element of
    [Fin n.+1] with any [k], with its values on [k], on the last
    element and elsewhere, and its being an involution.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Finite.Fin, lines 127–243; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); the proofs are upstream's, over the
    kernel's Spaces.Nat.Core and Quince's Hierarchy/Fin.

    Contents:
    1. Swapping the last two elements
    2. Swapping the last element with another
    3. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Spaces.Finite.Fin (lines 127–243:
    fin_transpose_last_two to fin_transpose_last_with_invol); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 101 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Fin.

Local Set Universe Minimization ToSet.

Local Open Scope path_scope.
Local Open Scope nat_scope.

(** These automorphisms of the canonical finite sets prove the basic
    facts about them in Hierarchy/FinEquiv. *)

(** * 1. Swapping the last two elements *)

Definition fin_transpose_last_two (n : nat)
  : Fin n.+2 <~> Fin n.+2
  := ((equiv_sum_assoc _ _ _)^-1)
       oE (1 +E (equiv_sum_symm _ _))
       oE (equiv_sum_assoc _ _ _).

Arguments fin_transpose_last_two : simpl nomatch.

Definition fin_transpose_last_two_last (n : nat)
  : fin_transpose_last_two n (inr tt) = (inl (inr tt))
  := 1.

Definition fin_transpose_last_two_nextlast (n : nat)
  : fin_transpose_last_two n (inl (inr tt)) = (inr tt)
  := 1.

Definition fin_transpose_last_two_rest (n : nat) (k : Fin n)
  : fin_transpose_last_two n (inl (inl k)) = (inl (inl k))
  := 1.

(** * 2. Swapping the last element with another *)

Fixpoint fin_transpose_last_with (n : nat) (k : Fin n.+1)
  : Fin n.+1 <~> Fin n.+1.
Proof.
  destruct k as [k|].
  - destruct n as [|n].
    + elim k.
    + destruct k as [k|].
      * refine ((fin_transpose_last_two n)
                  oE _
                  oE (fin_transpose_last_two n)).
        exact ((fin_transpose_last_with n (inl k)) +E 1).
      * apply fin_transpose_last_two.
  - exact (equiv_idmap _).
Defined. (* data: the equivalence, which Examples apply *)

Arguments fin_transpose_last_with : simpl nomatch.

Definition fin_transpose_last_with_last@{} (n : nat) (k : Fin n.+1)
  : fin_transpose_last_with n k (inr tt) = k.
Proof.
  destruct k as [k|].
  - simple_induction n n IHn; intro k; simpl.
    + elim k.
    + destruct k as [k|].
      * simpl. rewrite IHn; reflexivity.
      * simpl. apply ap, ap, path_contr.
  - (** We have to destruct [n] since fixpoints don't reduce unless their argument is a constructor. *)
    destruct n; simpl.
    all:apply ap, path_contr.
Qed.

Definition fin_transpose_last_with_with@{} (n : nat) (k : Fin n.+1)
  : fin_transpose_last_with n k k = inr tt.
Proof.
  destruct k as [k|].
  - simple_induction n n IHn; intro k; simpl.
    + elim k.
    + destruct k as [|k]; simpl.
      * rewrite IHn; reflexivity.
      * apply ap, path_contr.
  - destruct n; simpl.
    all:apply ap, path_contr.
Qed.

Definition fin_transpose_last_with_rest@{} (n : nat)
  (k : Fin n.+1) (l : Fin n)
  (notk : k <> inl l)
  : fin_transpose_last_with n k (inl l) = (inl l).
Proof.
  destruct k as [k|].
  - simple_induction n n IHn; intros k l notk; simpl.
    1: elim k.
    destruct k as [k|]; simpl.
    { destruct l as [l|]; simpl.
      - rewrite IHn.
        + reflexivity.
        + exact (fun p => notk (ap inl p)).
      - reflexivity. }
    { destruct l as [l|]; simpl.
      - reflexivity.
      - elim (notk (ap inl (ap inr (path_unit _ _)))). }
  - destruct n; reflexivity.
Qed.

Definition fin_transpose_last_with_last_other (n : nat) (k : Fin n.+1)
  : fin_transpose_last_with n (inr tt) k = k.
Proof.
  destruct n; reflexivity.
Qed.

Definition fin_transpose_last_with_invol (n : nat) (k : Fin n.+1)
  : fin_transpose_last_with n k o fin_transpose_last_with n k == idmap.
Proof.
  intros l.
  destruct l as [l|[]].
  - destruct k as [k|[]].
    { destruct (dec_paths k l) as [p|p].
      - rewrite p.
        rewrite fin_transpose_last_with_with.
        apply fin_transpose_last_with_last.
      - rewrite fin_transpose_last_with_rest;
          try apply fin_transpose_last_with_rest;
          exact (fun q => p (path_sum_inl _ q)). }
    + rewrite fin_transpose_last_with_last_other.
      apply fin_transpose_last_with_last_other.
  - rewrite fin_transpose_last_with_last.
    apply fin_transpose_last_with_with.
Qed.

(** * 3. Examples *)

Example fin_transpose_last_two_example
  : fin_to_nat (fin_transpose_last_two 1 fin_last) = 1.
Proof. reflexivity. Qed.

Example fin_transpose_last_with_example
  : fin_to_nat (fin_transpose_last_with 2 fin_zero fin_last) = 0 /\
    fin_to_nat (fin_transpose_last_with 2 fin_zero fin_zero) = 2 /\
    fin_to_nat (fin_transpose_last_with 2 fin_zero (fsucc fin_zero)) = 1.
Proof. split; [|split]; reflexivity. Qed.
