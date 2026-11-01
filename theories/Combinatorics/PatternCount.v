(** Sets of patterns on [m] points and their count. A pattern is a
    map [Fin m -> Bool] and a set of patterns a boolean test on them.
    The number of patterns in a set is counted by splitting on the
    last point, and is the [fcard] of the set; two sets count together
    as their union and their intersection. Whether all patterns, or
    some pattern, pass a test is decided by the same splitting, and a
    pattern that passes is found.

    Original, following Shalev-Shwartz and Ben-David, Understanding
    Machine Learning (2014), authors' online copy: the sets [H_C] of
    Definition 6.2 (p. 69) and the counts in the proof of Lemma 6.10
    (pp. 74-75); Shattering states the lemma.

    Contents:
    1. Counting patterns
    2. Testing all patterns and some pattern

    Layer: Combinatorics.
    Dependencies: SimpleGraph, FiniteType, FiniteClosure, FiniteSubset,
    FiniteSumTypes, Hierarchy FinSets, FinSnoc, Operations, Notations;
    HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations.
From Quince.Combinatorics Require Import SimpleGraph FiniteType FiniteClosure
  FiniteSubset FiniteSumTypes.

(** The natural numbers as the carrier of the sums, as in
    [FinSubsets]. *)
#[local] Instance plus_nat_pattern_count : Plus nat := nat_add.
#[local] Instance zero_nat_pattern_count : Zero nat := O.

Local Open Scope nat_scope.

(** * 1. Counting patterns *)

(** The number of patterns [u] with [A u = true]: those with the last
    point labelled [false], then those with it labelled [true]. *)
Fixpoint npatterns (m : nat) : ((Fin m -> Bool) -> Bool) -> nat
  := match m with
     | O => fun A => bool_nat (A (fun x => Empty_rec x))
     | S m => fun A => npatterns m (fun w => A (fin_snoc w false))
                      + npatterns m (fun w => A (fin_snoc w true))
     end.

Example npatterns_values
  : (npatterns 3 (fun _ => true), npatterns 3 (fun u => u (inr tt)))
    = (8, 4)
  := idpath.

Lemma bool_nat_le (a b : Bool) (h : a = true -> b = true)
  : bool_nat a <= bool_nat b.
Proof.
  destruct a, b; cbn; try exact _.
  elim (false_ne_true (h idpath)).
Qed.

Lemma npatterns_le (m : nat) (A A' : (Fin m -> Bool) -> Bool)
  (h : forall u, A u = true -> A' u = true)
  : npatterns m A <= npatterns m A'.
Proof.
  induction m as [| m IH].
  - exact (bool_nat_le _ _ (h _)).
  - exact (nat_add_monotone (IH _ _ (fun w => h _)) (IH _ _ (fun w => h _))).
Qed.

Lemma npatterns_ext (m : nat) (A A' : (Fin m -> Bool) -> Bool)
  (h : forall u, A u = A' u)
  : npatterns m A = npatterns m A'.
Proof.
  induction m as [| m IH].
  - exact (ap bool_nat (h _)).
  - exact (ap011 nat_add (IH _ _ (fun w => h _)) (IH _ _ (fun w => h _))).
Qed.

Lemma npatterns_false (m : nat) : npatterns m (fun _ => false) = 0.
Proof.
  induction m as [| m IH]; [reflexivity |].
  exact (ap011 nat_add IH IH).
Qed.

Lemma nat_add_swap_middle (a b c d : nat)
  : (a + b) + (c + d) = (a + c) + (b + d).
Proof.
  rewrite <- !nat_add_assoc. apply ap. rewrite !nat_add_assoc.
  apply (ap (fun x => x + d)). apply nat_add_comm.
Qed.

(** Two sets together count as their union and their intersection. *)
Lemma npatterns_or_and (m : nat) (A A' : (Fin m -> Bool) -> Bool)
  : npatterns m A + npatterns m A'
    = npatterns m (fun u => orb (A u) (A' u))
      + npatterns m (fun u => andb (A u) (A' u)).
Proof.
  induction m as [| m IH].
  - cbn. destruct (A _), (A' _); reflexivity.
  - refine (nat_add_swap_middle _ _ _ _ @ _ @ (nat_add_swap_middle _ _ _ _)^).
    exact (ap011 nat_add (IH _ _) (IH _ _)).
Qed.

(** The count is the cardinality of the set. *)
Definition equiv_sigma_bool (P : Bool -> Type)
  : {b : Bool & P b} <~> P false + P true.
Proof.
  snapply equiv_adjointify.
  - intros [[|] x]; [exact (inr x) | exact (inl x)].
  - intros [x | x]; [exact (false; x) | exact (true; x)].
  - intros [x | x]; reflexivity.
  - intros [[|] x]; reflexivity.
Defined. (* data: its value is computed with *)

Lemma fcard_bool_path (b : Bool) `{Finite (b = true)}
  : fcard (b = true) = bool_nat b.
Proof.
  destruct b.
  - refine (fcard_equiv' equiv_contr_unit @ _); [| reflexivity].
    exact (contr_inhabited_hprop _ idpath).
  - exact (fcard_equiv' (equiv_to_empty false_ne_true)).
Qed.

Lemma npatterns_fcard `{Funext} (m : nat) (A : (Fin m -> Bool) -> Bool)
  : npatterns m A = fcard {u : Fin m -> Bool & A u = true}.
Proof.
  induction m as [| m IH].
  - pose (c := Build_Contr (Fin 0 -> Bool) (fun x => Empty_rec x)
                 (fun f => path_forall _ _ (fun x => Empty_rec x))).
    refine (_ @ (fcard_equiv' (equiv_contr_sigma _))^).
    exact (fcard_bool_path _)^.
  - refine (ap011 nat_add (IH _) (IH _) @ (fcard_sum _ _)^ @ _).
    symmetry. refine (fcard_equiv' _).
    exact (equiv_sigma_bool (fun b => {w : Fin m -> Bool & A (fin_snoc w b) = true})
           oE equiv_sigma_symm (fun w b => A (fin_snoc w b) = true)
           oE (equiv_sigma_prod (fun p => A (fin_snoc (fst p) (snd p)) = true))^-1
           oE (equiv_functor_sigma_pb (Q := fun u => A u = true)
                 (equiv_fun_succ m Bool))^-1).
Qed.
(** * 2. Testing all patterns and some pattern *)

Fixpoint pattern_all (m : nat) : ((Fin m -> Bool) -> Bool) -> Bool
  := match m with
     | O => fun p => p (fun x => Empty_rec x)
     | S m => fun p => andb (pattern_all m (fun w => p (fin_snoc w false)))
                           (pattern_all m (fun w => p (fin_snoc w true)))
     end.

Fixpoint pattern_any (m : nat) : ((Fin m -> Bool) -> Bool) -> Bool
  := match m with
     | O => fun p => p (fun x => Empty_rec x)
     | S m => fun p => orb (pattern_any m (fun w => p (fin_snoc w false)))
                          (pattern_any m (fun w => p (fin_snoc w true)))
     end.

Example pattern_all_any_values
  : (pattern_all 2 (fun u => u (inr tt)), pattern_any 2 (fun u => u (inr tt)))
    = (false, true)
  := idpath.

Lemma andb_true_split (a b : Bool) (h : andb a b = true)
  : (a = true) * (b = true).
Proof.
  destruct a, b; try exact (idpath, idpath); elim (false_ne_true h).
Qed.

Definition orb_true_split (a b : Bool) (h : orb a b = true)
  : (a = true) + (b = true).
Proof.
  destruct a; [exact (inl idpath) | exact (inr h)].
Defined. (* data: which side holds *)

Lemma pattern_all_intro (m : nat) (p : (Fin m -> Bool) -> Bool)
  (h : forall v, p v = true)
  : pattern_all m p = true.
Proof.
  induction m as [| m IH]; [exact (h _) |].
  exact (ap011 andb (IH _ (fun w => h _)) (IH _ (fun w => h _))).
Qed.

Lemma pattern_all_elim `{Funext} (m : nat) (p : (Fin m -> Bool) -> Bool)
  (h : pattern_all m p = true) (v : Fin m -> Bool)
  : p v = true.
Proof.
  induction m as [| m IH].
  - refine (ap p _ @ h). apply path_forall. intros [].
  - refine ((ap p (fin_snoc_eta v))^ @ _).
    destruct (andb_true_split _ _ h) as [h0 h1].
    destruct (v (inr tt)); [exact (IH _ h1 _) | exact (IH _ h0 _)].
Qed.

Definition pattern_any_witness (m : nat) (p : (Fin m -> Bool) -> Bool)
  (h : pattern_any m p = true)
  : {v : Fin m -> Bool & p v = true}.
Proof.
  induction m as [| m IH]; [exact (_; h) |].
  destruct (orb_true_split _ _ h) as [h0 | h1].
  - exact (fin_snoc (IH _ h0).1 false; (IH _ h0).2).
  - exact (fin_snoc (IH _ h1).1 true; (IH _ h1).2).
Defined. (* data: the pattern found *)

Lemma pattern_any_intro `{Funext} (m : nat) (p : (Fin m -> Bool) -> Bool)
  (v : Fin m -> Bool) (h : p v = true)
  : pattern_any m p = true.
Proof.
  induction m as [| m IH].
  - refine (ap p _ @ h). apply path_forall. intros [].
  - pose (h' := ap p (fin_snoc_eta v) @ h). clearbody h'.
    destruct (v (inr tt)).
    + change (orb (pattern_any m (fun w => p (fin_snoc w false)))
                  (pattern_any m (fun w => p (fin_snoc w true))) = true).
      rewrite (IH _ _ h'). destruct (pattern_any m _); reflexivity.
    + exact (ap (fun b => orb b _) (IH _ _ h')).
Qed.
