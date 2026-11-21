(** Induction on the canonical finite sets: [fin_ind] over [fin_zero]
    and [fsucc], through [FinNat]'s induction, with its computation
    rules as paths; the non-dependent [fin_rec].

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Finite.FinInduction; the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md); the
    proofs are upstream's, over the kernel's Universes.HSet and
    Spaces.Nat.Core and Quince's Hierarchy/Fin and FinNat.

    Contents:
    1. Induction on Fin
    2. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Spaces.Finite.FinInduction; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 71 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Universes.HSet.
From Quince.Hierarchy Require Import Fin FinNat.

Local Open Scope nat_scope.

(** * 1. Induction on Fin *)


Definition fin_ind (P : forall n : nat, Fin n -> Type)
  (z : forall n : nat, P n.+1 fin_zero)
  (s : forall (n : nat) (k : Fin n), P n k -> P n.+1 (fsucc k))
  {n : nat} (k : Fin n)
  : P n k.
Proof.
  refine (transport (P n) (path_fin_to_finnat_to_fin k) _).
  refine (finnat_ind (fun n u => P n (finnat_to_fin u)) _ _ _).
  - intro. apply z.
  - intros n' u c.
    refine ((path_finnat_to_fin_succ _)^ # _).
    by apply s.
Defined. (* data: the induction principle, which fin_ind_example runs *)

Lemma fin_ind_beta_zero (P : forall n : nat, Fin n -> Type)
  (z : forall n : nat, P n.+1 fin_zero)
  (s : forall (n : nat) (k : Fin n), P n k -> P n.+1 (fsucc k)) (n : nat)
  : fin_ind P z s fin_zero = z n.
Proof.
  unfold fin_ind.
  generalize (path_fin_to_finnat_to_fin (@fin_zero n)).
  induction (path_fin_to_finnat_fin_zero n)^.
  intro p.
  destruct (hset_path2 1 p).
  lhs napply transport_1.
  napply finnat_ind_beta_zero.
Qed.

Lemma fin_ind_beta_fsucc (P : forall n : nat, Fin n -> Type)
  (z : forall n : nat, P n.+1 fin_zero)
  (s : forall (n : nat) (k : Fin n), P n k -> P n.+1 (fsucc k))
  {n : nat} (k : Fin n)
  : fin_ind P z s (fsucc k) = s n k (fin_ind P z s k).
Proof.
  unfold fin_ind.
  generalize (path_fin_to_finnat_to_fin (fsucc k)).
  induction (path_fin_to_finnat_fsucc k)^.
  intro p.
  refine (ap (transport (P n.+1) p) (finnat_ind_beta_succ _ _ _ _) @ _).
  generalize dependent p.
  induction (path_fin_to_finnat_to_fin k).
  induction (path_fin_to_finnat_to_fin k)^.
  intro p.
  induction (hset_path2 p (path_finnat_to_fin_succ (fin_to_finnat k))).
  apply transport_pV.
Qed.

Definition fin_rec (B : nat -> Type)
  : (forall n : nat, B n.+1) -> (forall (n : nat), Fin n -> B n -> B n.+1) ->
    forall {n : nat}, Fin n -> B n
  := fin_ind (fun n _ => B n).

Lemma fin_rec_beta_zero (B : nat -> Type)
  (z : forall n : nat, B n.+1)
  (s : forall (n : nat) (k : Fin n), B n -> B n.+1) (n : nat)
  : fin_rec B z s fin_zero = z n.
Proof.
  apply (fin_ind_beta_zero (fun n _ => B n)).
Qed.

Lemma fin_rec_beta_fsucc (B : nat -> Type)
  (z : forall n : nat, B n.+1)
  (s : forall (n : nat) (k : Fin n), B n -> B n.+1)
  {n : nat} (k : Fin n)
  : fin_rec B z s (fsucc k) = s n k (fin_rec B z s k).
Proof.
  apply (fin_ind_beta_fsucc (fun n _ => B n)).
Qed.


(** * 2. Examples *)

(** [fin_rec] computes [fin_to_nat] from [fin_zero] and [fsucc]. *)
Example fin_rec_example
  : fin_rec (fun _ => nat) (fun _ => 0) (fun _ _ k => k.+1) (@fin_last 2) = 2.
Proof. reflexivity. Qed.

Example fin_ind_example
  : fin_ind (fun n _ => nat) (fun n => n) (fun _ _ k => k)
      (fsucc (@fin_zero 1)) = 1.
Proof. reflexivity. Qed.
