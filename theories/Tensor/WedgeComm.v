(** Graded commutativity of the wedge of [Tensor/Wedge]. Reading the
    family through the block exchange [fin_add_swap] exchanges the two
    factors, since reindexing the sum by conjugation with the exchange
    keeps every sign; the order-preserving comparison of [k + l] with
    [l + k] differs from the exchange by [fin_add_block], of sign
    [(-1)^(k l)] ([Tensor/BlockSign]), which gives
    [b ∧ a = (-1)^(k l) a ∧ b].

    Original. Sjamaar, *Manifolds and Differential Forms*, revised
    edition (2017), Proposition 2.1 (p. 19), read in the rendered page.

    Contents:
    1. Exchanging the two blocks
    2. Graded commutativity
    3. Examples

    Layer: Tensor.
    Dependencies: Wedge, BlockSign; LinearAlgebra PermSum; Analysis
    TaylorPoly; Algebra SymmetricGroup, Sign; Combinatorics FiniteTypes,
    FiniteSum, FiniteSumTypes, FinArith; Reals Axioms, Ring, Pow;
    Hierarchy Operations, Notations, Monoid, Ring, FinSets; HoTT Basics,
    Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring.
From Quince.Reals Require Import Axioms Ring Pow.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumTypes FinArith.
From Quince.Algebra Require Import SymmetricGroup Sign.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Analysis Require Import TaylorPoly.
From Quince.Tensor Require Import Wedge BlockSign.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

(** Sums of reals use the ring's commutative monoid, as in [Wedge]. *)
#[local] Hint Extern 0 (@IsCommutativeMonoid R _ _) =>
  exact (@iscommutativemonoid_isabgroup R _ _ _ ring_plus_group) : typeclass_instances.

(** * 1. Exchanging the two blocks *)

Section Exchange.

  Context `{Funext} {V : Type}.

  (** Reading [v] through the block exchange exchanges the factors: the
      sums agree term by term after reindexing by conjugation. *)
  Lemma wedge_alt_swap {k l : nat} (a : (Fin k -> V) -> R) (b : (Fin l -> V) -> R)
    (v : Fin (l + k)%nat -> V)
    : wedge_alt b a (fun i => v (fin_add_swap k l i)) = wedge_alt a b v.
  Proof.
    unfold wedge_alt.
    rewrite <- (fsum_equiv (equiv_conj (fin_add_swap k l))).
    rewrite (cring_mult_comm (Rfact l)). apply ap. apply fsum_ext. intro t.
    rewrite (sign_ring_conj (nat_add_comm k l)).
    change (equiv_conj (fin_add_swap k l) t ?x)
      with (fin_add_swap k l (t ((fin_add_swap k l)^-1 x))).
    set (G := fin_add_swap k l).
    assert (pa : (fun i => v (G (t (G^-1 (equiv_fin_add l k (inr i))))))
                 = fun i => v (G (t (equiv_fin_add k l (inl i)))))
      by (apply path_forall; intro i; unfold G; rewrite fin_add_swap_inv_inr; reflexivity).
    assert (pb : (fun j => v (G (t (G^-1 (equiv_fin_add l k (inl j))))))
                 = fun j => v (G (t (equiv_fin_add k l (inr j)))))
      by (apply path_forall; intro j; unfold G; rewrite fin_add_swap_inv_inl; reflexivity).
    rewrite pa, pb. apply ap. apply cring_mult_comm.
  Qed.

End Exchange.

(** * 2. Graded commutativity *)

Section Commutativity.

  Context `{Funext} {V : Type}.

  (** Graded commutativity, Sjamaar's Proposition 2.1: the family [v] of
      [l + k] vectors, read in [Fin (k + l)] by the order-preserving
      comparison, gives [b ∧ a = (-1)^(k l) a ∧ b]. *)
  Theorem wedge_alt_comm {k l : nat} (a : (Fin k -> V) -> R) (b : (Fin l -> V) -> R)
    (v : Fin (l + k)%nat -> V)
    : wedge_alt b a (fun i => v (transport Fin (nat_add_comm k l) i))
      = pow (- 1) (k * l)%nat * wedge_alt a b v.
  Proof.
    set (s := fin_add_block k l).
    assert (q : (fun i => v (transport Fin (nat_add_comm k l) i))
                = fun i => v (fin_add_swap k l (perm_inv s i))).
    { apply path_forall. intro i. unfold s, fin_add_block. apply ap. symmetry.
      exact (eisretr (fin_add_swap k l) _). }
    rewrite q.
    refine (wedge_alt_perm b a (fun j => v (fin_add_swap k l j)) (perm_inv s) @ _).
    rewrite sign_ring_inv, wedge_alt_swap. unfold s. rewrite sign_ring_fin_add_block.
    reflexivity.
  Qed.

End Commutativity.

(** * 3. Examples *)

Section Examples.

  Context `{Funext}.

  (** Two maps on single vectors anticommute. *)
  Example wedge_alt_comm_1_1 {V : Type} (a b : (Fin 1 -> V) -> R) (v : Fin 2 -> V)
    : wedge_alt b a (fun i => v (transport Fin (nat_add_comm 1 1) i)) = - wedge_alt a b v.
  Proof. rewrite wedge_alt_comm. cbn. ring_paths. Qed.

End Examples.
