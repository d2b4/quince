(** Arithmetic of the canonical finite types: [Fin n + Fin m] is
    equivalent to [Fin (n + m)], [Fin n * Fin m] to [Fin (n * m)], and
    a sigma over [Fin n] of [Fin (J k)] to [Fin] of the [sum_fin] of
    [J]. Each equivalence is built by induction on [n] from the kernel's
    rearrangements of sums and products, so it computes.

    Original. The statements are UniMath's [weqfromcoprodofstn],
    [weqfromprodofstn] and [weqstnsum1]
    (UniMath.Combinatorics.StandardFiniteSets), which KFiniteTypes.v
    uses; the proofs are new, since Hierarchy/Fin's [Fin n.+1] is
    [Fin n + Unit] where upstream's is a subtype of the naturals.

    Contents:
    1. Sums
    2. Products
    3. Sigmas over [Fin n]
    4. Examples

    Layer: Combinatorics.
    Dependencies: ListSum, HoTT Basics, Types, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Combinatorics Require Import ListSum.
Local Open Scope nat_scope.

(** * 1. Sums *)

Fixpoint equiv_fin_add (n m : nat) : Fin n + Fin m <~> Fin (n + m)
  := match n with
     | O => sum_empty_l (Fin m)
     | S n =>
         equiv_functor_sum' (equiv_fin_add n m) (equiv_idmap Unit)
         oE (equiv_sum_assoc (Fin n) (Fin m) Unit)^-1
         oE equiv_functor_sum' (equiv_idmap (Fin n)) (equiv_sum_symm Unit (Fin m))
         oE equiv_sum_assoc (Fin n) Unit (Fin m)
     end.

(** * 2. Products *)

Fixpoint equiv_fin_mul (n m : nat) : Fin n * Fin m <~> Fin (n * m)
  := match n with
     | O => prod_empty_l (Fin m)
     | S n =>
         equiv_fin_add m (n * m)
         oE equiv_sum_symm (Fin (n * m)) (Fin m)
         oE equiv_functor_sum' (equiv_fin_mul n m) (prod_unit_l (Fin m))
         oE sum_distrib_r (Fin m) (Fin n) Unit
     end.

(** * 3. Sigmas over [Fin n] *)

(** The sum of the cardinalities, in the kernel's addition. *)
Definition fin_card_sum (n : nat) (J : Fin n -> nat) : nat
  := @sum_fin nat nat_add O n J.

Fixpoint equiv_fin_sigma (n : nat) : forall J : Fin n -> nat,
  { k : Fin n & Fin (J k) } <~> Fin (fin_card_sum n J)
  := match n with
     | O => fun J => Build_Equiv _ _ (fun s => Empty_rec s.1)
                       (isequiv_adjointify _ Empty_rec (fun e => Empty_rec e)
                          (fun s => Empty_rec s.1))
     | S n => fun J =>
         equiv_fin_add _ _
         oE equiv_functor_sum' (equiv_fin_sigma n (fun k => J (inl k)))
              (equiv_contr_sigma (fun u => Fin (J (inr u))))
         oE equiv_sigma_sum (Fin n) Unit (fun k => Fin (J k))
     end.

(** * 4. Examples *)

Example fin_card_sum_example : fin_card_sum 3 (fun k => S (fin_to_nat k)) = 6
  := idpath.

(** The elements of [Fin m] come first, those of [Fin n] after them. *)
Example equiv_fin_add_inr : fin_to_nat (equiv_fin_add 2 3 (inr fin_zero)) = 0
  := idpath.

Example equiv_fin_add_inl : fin_to_nat (equiv_fin_add 2 3 (inl fin_zero)) = 3
  := idpath.

Example equiv_fin_mul_last
  : fin_to_nat (equiv_fin_mul 2 3 (fin_last, fin_last)) = 5 := idpath.

Example equiv_fin_sigma_last
  : fin_to_nat (equiv_fin_sigma 2 (fun _ => 2) (@fin_last 1; @fin_last 1)) = 1
  := idpath.
