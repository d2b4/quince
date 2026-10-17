(** Counting on the kernel's finite types: the cardinality of [Fin n]
    is n; the cardinality of a sigma over [Fin n] is the [sum_fin] of
    the fibres' cardinalities, so the kernel's [finadd] over [Fin n] is
    [sum_fin]; the sum of a constant; a decidable proposition has
    cardinality its truth value, so the cardinality of a decidable
    subset of [Fin n] is the [sum_fin] of its [indicator].

    Original. The kernel's Spaces.Finite supplies [Finite], [fcard],
    [finadd] and the closure lemmas (sums, sigmas, decidable
    propositions); the statement shapes are Mathlib's
    [Fintype.card_sigma] and [Finset.card_eq_sum_ones]; nothing is
    copied.

    Contents:
    1. The cardinality of a sigma over [Fin n]
    2. Indicators and decidable subsets
    3. Examples

    Layer: Combinatorics.
    Dependencies: ListSum, Hierarchy Operations, Notations, HoTT Basics,
    Types, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin
  Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import ListSum.
Local Open Scope hierarchy_scope.

(** The natural numbers as the carrier of the sums; Numbers/Nat
    registers the same operations globally, one layer up. *)
#[local] Instance plus_nat_counting : Plus nat := nat_add.
#[local] Instance zero_nat_counting : Zero nat := O.

(** * 1. The cardinality of a sigma over [Fin n] *)

Definition fcard_fin (n : nat) : fcard (Fin n) = n := idpath.

Lemma fcard_sigma_fin (n : nat) (Y : Fin n -> Type) `{forall k, Finite (Y k)}
  : fcard {k : Fin n & Y k} = sum_fin n (fun k => fcard (Y k)).
Proof.
  induction n as [| n IH].
  - exact (@fcard_equiv' _ Empty
             (Build_Equiv _ _ pr1 (isequiv_adjointify pr1 Empty_rec
                                     (fun e => Empty_rec e) (fun p => Empty_rec p.1)))
             _ finite_empty).
  - refine (fcard_equiv' (equiv_sigma_sum (Fin n) Unit Y) @ fcard_sum _ _ @ _).
    refine (ap011 plus (IH (fun k => Y (inl k)) _) _).
    exact (fcard_equiv' (equiv_contr_sigma _) @ ap (fun u => fcard (Y (inr u))) (contr tt)).
Qed.

(** The kernel's sum of a family over [Fin n] is [sum_fin]. *)
Definition finadd_fin (n : nat) (f : Fin n -> nat) : finadd f = sum_fin n f
  := fcard_sigma_fin n (fun k => Fin (f k)).

Lemma sum_fin_const_nat (n c : nat) : sum_fin n (fun _ => c) = (n * c)%nat.
Proof.
  exact ((finadd_fin n (fun _ => c))^ @ finadd_const (Fin n) c).
Qed.

(** * 2. Indicators and decidable subsets *)

Definition indicator {X : Type} (P : X -> Type) `{forall x, Decidable (P x)} (x : X) : nat
  := if dec (P x) then 1%nat else 0%nat.

(** A decidable proposition has one element or none. *)
Lemma fcard_decidable_hprop (X : Type) `{IsHProp X} `{Decidable X} {fX : Finite X}
  : fcard X = if dec X then 1%nat else 0%nat.
Proof.
  refine (ap (@fcard X) (path_ishprop fX (finite_decidable_hprop X)) @ _).
  unfold finite_decidable_hprop.
  destruct (dec X); reflexivity.
Qed.

Lemma fcard_subset_fin (n : nat) (P : Fin n -> Type)
  `{forall k, IsHProp (P k)} `{forall k, Decidable (P k)}
  : fcard {k : Fin n & P k} = sum_fin n (indicator P).
Proof.
  refine (fcard_sigma_fin n P @ _).
  apply sum_fin_ext. intro k.
  exact (fcard_decidable_hprop (P k)).
Qed.

(** * 3. Examples *)

Example fcard_fin_three : fcard_fin 3 = idpath := idpath.

Example indicator_example
  : indicator (fun k : Fin 4 => (fin_to_nat k < 2)%nat) (inl (inr tt)) = 1 := idpath.

Example sum_fin_indicator_example
  : sum_fin 4 (indicator (fun k : Fin 4 => (fin_to_nat k < 2)%nat)) = 2 := idpath.

Example sum_fin_const_example : sum_fin 3 (fun _ => 5%nat) = 15%nat := idpath.
