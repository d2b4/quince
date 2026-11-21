(** The canonical finite sets: [Fin n], defined by recursion as [Empty]
    with [n] copies of [Unit] added, the map [fin_to_nat] into
    [nat] (its bound is FinNat's), decidable paths, the first and last elements,
    the inclusion [fin_incl] and the successor [fsucc], an embedding;
    the tactics [FinIndOn] and [FinInd], which split a goal over the
    elements of [Fin n].

    Re-proved from Coq-HoTT (commit fd312335), modules
    Spaces.Finite.Fin, lines 1–126, and Spaces.Finite.Tactics; the
    Coq-HoTT contributors. The modules are outside the closed core of
    Coq-HoTT (docs/standards/kernel.md); the proofs are upstream's, over
    the kernel's Spaces.Nat.Core. Hierarchy/FinTranspose, FinEquiv and
    FinSegments hold the rest of Spaces.Finite.Fin.

    Contents:
    1. Canonical finite sets
    2. Tactics
    3. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Spaces.Finite.Fin (lines 1–126: Fin to
    path_nat_fin_last), HoTT.Spaces.Finite.Tactics; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 104, 12 upstream lines;
    mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.HSet.

(** Upstream's setting: with [simple_induction] in place of [induction],
    no declaration of this file has a universe variable. *)
Local Set Universe Minimization ToSet.

Local Open Scope path_scope.
Local Open Scope nat_scope.

(** * 1. Canonical finite sets *)

(** A finite set is a type merely equivalent to [Fin n] for some [n].
    [{k : nat & k < n}] would do as well (Hierarchy/FinNat); [Fin] is
    recursive instead. *)
Fixpoint Fin (n : nat) : Type0
  := match n with
       | 0 => Empty
       | S n => Fin n + Unit
     end.

Fixpoint fin_to_nat {n} : Fin n -> nat
  := match n with
     | 0 => Empty_rec
     | S n' =>
       fun k =>
         match k with
         | inl k' => fin_to_nat k'
         | inr tt => n'
         end
     end.

Instance decidable_fin (n : nat)
: Decidable (Fin n).
Proof.
  destruct n as [|n]; try exact _.
  exact (inl (inr tt)).
Defined. (* data: the decision, an element when there is one *)

Instance decidablepaths_fin@{} (n : nat)
: DecidablePaths (Fin n).
Proof.
  simple_induction n n IHn; simpl; exact _.
Defined. (* data: the decision procedure, which Examples run *)

Instance contr_fin1 : Contr (Fin 1).
Proof.
  exact (contr_equiv' Unit (sum_empty_l Unit)^-1).
Defined. (* data: the centre of Fin 1 *)

Definition fin_empty (n : nat) (f : Fin n -> Empty) : n = 0.
Proof.
  destruct n; [ reflexivity | ].
  elim (f (inr tt)).
Qed.

(** The zeroth element of a non-empty finite set is the leftmost one,
    and the largest as a term. *)
Fixpoint fin_zero {n : nat} : Fin n.+1 :=
  match n with
  | O => inr tt
  | S _ => inl fin_zero
  end.

(** [fin_last] is the last element of [Fin n.+1]. *)
Definition fin_last {n : nat} : Fin (S n) := inr tt.

(** The inclusion of [Fin n] in [Fin n.+1], the [k]th element to the
    [k]th. *)
Definition fin_incl {n : nat} (k : Fin n) : Fin (S n) := inl k.

(** The successor, the [k]th element of [Fin n] to the [(k+1)]th of
    [Fin n.+1]. *)
Fixpoint fsucc {n : nat} : Fin n -> Fin n.+1 :=
  match n with
  | O => Empty_rec
  | S n' =>
    fun i : Fin (S n') =>
      match i with
      | inl i' => inl (fsucc i')
      | inr tt => inr tt
      end
  end.

(** The successor is an embedding. *)
Lemma isembedding_fsucc@{} {n : nat} : IsEmbedding (@fsucc n).
Proof.
  apply isembedding_isinj_hset.
  simple_induction n n IHn.
  - intro i. elim i.
  - intros [] []; intro p.
    + f_ap. apply IHn. eapply path_sum_inl. exact p.
    + destruct u. elim (inl_ne_inr _ _ p).
    + destruct u. elim (inr_ne_inl _ _ p).
    + destruct u, u0; reflexivity.
Qed.

Lemma path_fin_fsucc_incl {n : nat}
  : forall k : Fin n, fsucc (fin_incl k) = fin_incl (fsucc k).
Proof.
  trivial.
Qed.

Definition path_nat_fin_incl {n : nat} (k : Fin n)
  : fin_to_nat (fin_incl k) = fin_to_nat k
  := 1.

Lemma path_nat_fsucc@{} {n : nat}
  : forall k : Fin n, fin_to_nat (fsucc k) = S (fin_to_nat k).
Proof.
  simple_induction n n IHn.
  - intros [].
  - intros [k'|[]].
    + rewrite path_fin_fsucc_incl, path_nat_fin_incl.
      apply IHn.
    + reflexivity.
Qed.

Lemma path_nat_fin_zero@{} {n} : fin_to_nat (@fin_zero n) = 0.
Proof.
  simple_induction n n IHn.
  - reflexivity.
  - trivial.
Qed.

Definition path_nat_fin_last {n} : fin_to_nat (@fin_last n) = n
  := 1.

(** * 2. Tactics *)

(** [FinIndOn X] splits [X : Fin n] for a numeral [n] into its [n]
    cases. *)
Ltac FinIndOn X := repeat
  match type of X with
  | Fin 0 => destruct X
  | Empty => destruct X
  | Unit => destruct X
  | Fin ?n => destruct X as [X|X]
  | ?L + Unit => destruct X as [X|X]
  end.

(** [FinInd] gives the [n] cases of a goal [forall (x : Fin n), _]. *)
Ltac FinInd := let X := fresh "X" in intro X; FinIndOn X.

(** * 3. Examples *)

Example fin_to_nat_example : fin_to_nat (@fin_zero 2) = 0 /\
  fin_to_nat (@fin_last 2) = 2 /\ fin_to_nat (fsucc (@fin_zero 1)) = 1.
Proof. split; [|split]; reflexivity. Qed.

Example fin_incl_example : fin_to_nat (fin_incl (@fin_last 1)) = 1.
Proof. reflexivity. Qed.

Example decidablepaths_fin_example
  : (if dec_paths (@fin_zero 2) fin_last then 1 else 0) = 0.
Proof. reflexivity. Qed.

Example fin_three_example (P : Fin 3 -> Type)
  (p0 : P fin_zero) (p1 : P (fsucc fin_zero)) (p2 : P fin_last)
  : forall x, P x.
Proof. FinInd; assumption. Qed.
