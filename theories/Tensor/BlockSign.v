(** The sign of the block exchange. [fin_add_swap k l] carries the
    places of [Fin (k + l)] to [Fin (l + k)] with the two blocks
    exchanged, each kept in order. Read back in [Fin (k + l)] through the
    order-preserving comparison [transport Fin (nat_add_comm k l)], it is
    a permutation [fin_add_block k l] whose inversions are exactly the
    [k l] pairs of places across the two blocks, so its sign in a ring
    is [(-1)^(k l)]. Conjugating a permutation by an equivalence between
    two [Fin]s of equal size keeps its sign.

    Original, over [Algebra/Sign] (the sign as the parity of the
    inversions) and [LinearAlgebra/PermSum].

    Contents:
    1. The block exchange and conjugation
    2. The inversions of the block exchange
    3. Examples

    Layer: Tensor.
    Dependencies: Algebra Sign, PairSums, SymmetricGroup; LinearAlgebra
    PermSum; Combinatorics FiniteTypes, ListSum, FiniteSum, FiniteSumTypes, FinArith;
    Reals Axioms, Ring, Pow; Hierarchy Operations, Notations, Monoid,
    Ring, FinSets, Power; HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring Power.
From Quince.Reals Require Import Axioms Ring Pow.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum FiniteSumTypes FinArith.
From Quince.Algebra Require Import SymmetricGroup Sign PairSums.
From Quince.LinearAlgebra Require Import PermSum.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

(** * 1. The block exchange and conjugation *)

Section Exchange.

  Context `{Funext}.

  (** The places of [Fin (k + l)] carried to [Fin (l + k)] with the two
      blocks exchanged: the [l] low places go to the high ones, in order,
      and the [k] high places to the low ones. *)
  Definition fin_add_swap (k l : nat) : Fin (k + l)%nat <~> Fin (l + k)%nat
    := equiv_fin_add l k oE equiv_sum_symm (Fin k) (Fin l) oE (equiv_fin_add k l)^-1.

  Lemma fin_add_swap_inv_inr (k l : nat) (i : Fin k)
    : (fin_add_swap k l)^-1 (equiv_fin_add l k (inr i)) = equiv_fin_add k l (inl i).
  Proof.
    apply (equiv_inj (fin_add_swap k l)). rewrite eisretr. cbn.
    rewrite eissect. reflexivity.
  Qed.

  Lemma fin_add_swap_inv_inl (k l : nat) (j : Fin l)
    : (fin_add_swap k l)^-1 (equiv_fin_add l k (inl j)) = equiv_fin_add k l (inr j).
  Proof.
    apply (equiv_inj (fin_add_swap k l)). rewrite eisretr. cbn.
    rewrite eissect. reflexivity.
  Qed.

  (** Conjugating by an equivalence between two finite types of the same
      size keeps the sign. *)
  Definition equiv_conj {X Y : Type} (G : X <~> Y) : (X <~> X) <~> (Y <~> Y).
  Proof.
    refine (equiv_adjointify (fun t => G oE t oE G^-1) (fun s => G^-1 oE s oE G) _ _);
      intro t; apply path_equiv; apply path_forall; intro x; cbn.
    - rewrite !eisretr. reflexivity.
    - rewrite !eissect. reflexivity.
  Defined. (* computes: [equiv_conj_swap_id] evaluates it *)

  Lemma sign_ring_conj {m n : nat} (p : m = n) (G : Fin m <~> Fin n) (t : perm (Fin m))
    : sign_ring (R := R) (equiv_conj G t) = sign_ring t.
  Proof.
    destruct p.
    change (equiv_conj G t) with (perm_op (perm_op G t) (perm_inv G)).
    rewrite !sign_ring_compose, sign_ring_inv.
    transitivity ((sign_ring G * sign_ring G) * sign_ring t); [ring_paths |].
    rewrite sign_ring_sq. ring_paths.
  Qed.

End Exchange.

(** * 2. The inversions of the block exchange *)

(** The sign of a permutation is a sum in the two-element group, as in
    [Algebra/Sign]. *)
#[local] Existing Instances Sign.plus_bool_sign Sign.zero_bool_sign
  Sign.iscommutativemonoid_xorb_sign.

Section Block.

  Lemma fin_to_nat_transport {m n : nat} (p : m = n) (x : Fin m)
    : fin_to_nat (transport Fin p x) = fin_to_nat x.
  Proof. destruct p. reflexivity. Qed.

  Lemma fin_to_nat_fin_add_inl (n m : nat) (i : Fin n)
    : fin_to_nat (equiv_fin_add n m (inl i)) = nat_add m (fin_to_nat i).
  Proof.
    induction n as [| n IH].
    - destruct i.
    - destruct i as [i | []]; cbn.
      + exact (IH i).
      + exact (nat_add_comm n m).
  Qed.

  Lemma fin_to_nat_fin_add_inr (n m : nat) (j : Fin m)
    : fin_to_nat (equiv_fin_add n m (inr j)) = fin_to_nat j.
  Proof.
    induction n as [| n IH].
    - reflexivity.
    - cbn. exact IH.
  Qed.

  Lemma nat_ltb_add_l (m a b : nat) : nat_ltb (nat_add m a) (nat_add m b) = nat_ltb a b.
  Proof. induction m as [| m IH]; [reflexivity | exact IH]. Qed.

  Lemma nat_ltb_add_r (a m b : nat) (h : nat_ltb a m = true) : nat_ltb a (nat_add m b) = true.
  Proof.
    revert a h. induction m as [| m IH]; intros a h.
    - destruct a; exact (Empty_rec (false_ne_true h)).
    - destruct a as [| a]; [reflexivity | exact (IH a h)].
  Qed.

  Lemma nat_ltb_add_false (a m b : nat) (h : nat_ltb a m = true)
    : nat_ltb (nat_add m b) a = false.
  Proof.
    revert a h. induction m as [| m IH]; intros a h.
    - destruct a; exact (Empty_rec (false_ne_true h)).
    - destruct a as [| a]; [reflexivity | exact (IH a h)].
  Qed.

  Context `{Funext}.

  (** The block exchange read back in [Fin (k + l)] by the
      order-preserving comparison of [k + l] with [l + k]. *)
  Definition fin_add_block (k l : nat) : perm (Fin (k + l)%nat)
    := (equiv_transport Fin (nat_add_comm k l))^-1 oE fin_add_swap k l.

  Lemma fin_add_block_inl (k l : nat) (i : Fin k)
    : fin_to_nat (fin_add_block k l (equiv_fin_add k l (inl i))) = fin_to_nat i.
  Proof.
    unfold fin_add_block, fin_add_swap. cbn. rewrite eissect. cbn.
    rewrite fin_to_nat_transport. exact (fin_to_nat_fin_add_inr l k i).
  Qed.

  Lemma fin_add_block_inr (k l : nat) (j : Fin l)
    : fin_to_nat (fin_add_block k l (equiv_fin_add k l (inr j))) = nat_add k (fin_to_nat j).
  Proof.
    unfold fin_add_block, fin_add_swap. cbn. rewrite eissect. cbn.
    rewrite fin_to_nat_transport. exact (fin_to_nat_fin_add_inl l k j).
  Qed.

  Lemma sum_fin_fin_add (k l : nat) (f : Fin (k + l)%nat -> Bool)
    : sum_fin (k + l)%nat f
      = sum_fin k (fun i => f (equiv_fin_add k l (inl i)))
        + sum_fin l (fun j => f (equiv_fin_add k l (inr j))).
  Proof.
    rewrite <- !fsum_fin, <- (fsum_equiv (equiv_fin_add k l) f), fsum_sum.
    reflexivity.
  Qed.

  (** A place of the high block precedes no place it is exchanged past;
      a place [j] of the low block is inverted with every place of the
      high block, and with none of its own. *)
  Lemma block_row_l (k l : nat) (i : Fin k)
    : sum_fin (k + l)%nat (fun y => inversion (fin_add_block k l) (equiv_fin_add k l (inl i)) y)
      = false.
  Proof.
    rewrite sum_fin_fin_add.
    rewrite (sum_fin_ext _ _ (fun _ => false)), (sum_fin_ext l _ (fun _ => false)).
    - rewrite !sum_fin_zero. reflexivity.
    - intro j. unfold inversion, fin_ltb.
      rewrite fin_to_nat_fin_add_inl, fin_to_nat_fin_add_inr.
      rewrite (nat_ltb_add_false _ _ _ (fin_to_nat_bound j)). reflexivity.
    - intro i'. unfold inversion, fin_ltb.
      rewrite !fin_to_nat_fin_add_inl, !fin_add_block_inl, nat_ltb_add_l.
      exact (andb_ltb_asym _ _).
  Qed.

  Lemma block_row_r (k l : nat) (j : Fin l)
    : sum_fin (k + l)%nat (fun y => inversion (fin_add_block k l) (equiv_fin_add k l (inr j)) y)
      = sum_fin k (fun _ => true).
  Proof.
    rewrite sum_fin_fin_add.
    rewrite (sum_fin_ext _ _ (fun _ => true)), (sum_fin_ext l _ (fun _ => false)).
    - rewrite sum_fin_zero. exact (monoid_unit_r (op := plus) _).
    - intro j'. unfold inversion, fin_ltb.
      rewrite !fin_to_nat_fin_add_inr, !fin_add_block_inr, nat_ltb_add_l.
      exact (andb_ltb_asym _ _).
    - intro i. unfold inversion, fin_ltb.
      rewrite fin_to_nat_fin_add_inl, fin_to_nat_fin_add_inr, fin_add_block_inl,
        fin_add_block_inr.
      rewrite (nat_ltb_add_r _ _ _ (fin_to_nat_bound j)),
        (nat_ltb_add_r _ _ _ (fin_to_nat_bound i)).
      reflexivity.
  Qed.

  Lemma sign_fin_add_block (k l : nat)
    : sign (fin_add_block k l) = sum_fin l (fun _ => sum_fin k (fun _ => true)).
  Proof.
    unfold sign. rewrite sum_fin_fin_add.
    rewrite (sum_fin_ext _ _ (fun _ => false) (block_row_l k l)),
      (sum_fin_ext _ _ _ (block_row_r k l)), sum_fin_zero.
    exact (monoid_unit_l (op := plus) _).
  Qed.

  Lemma sign_npow (b : Bool) (n : nat)
    : (if @npow Bool plus zero b n then - (1 : R) else 1) = pow (if b then - 1 else 1) n.
  Proof.
    induction n as [| n IH]; [reflexivity |].
    rewrite pow_S, <- IH. cbn. destruct b, (@npow Bool plus zero _ n); cbn; ring_paths.
  Qed.

  Lemma sign_ring_fin_add_block (k l : nat)
    : sign_ring (R := R) (fin_add_block k l) = pow (- 1) (k * l)%nat.
  Proof.
    unfold sign_ring. rewrite sign_fin_add_block, !sum_fin_const_npow, !sign_npow.
    rewrite (nat_mul_comm k l), pow_mult. reflexivity.
  Qed.

End Block.

(** * 3. Examples *)

Section Examples.

  Context `{Funext}.

  (** In [Fin (2 + 1)] the one low place goes to the top of [Fin (1 + 2)],
      and the high places [1, 2] to [0, 1]. *)
  Example fin_add_swap_2_1_low : fin_to_nat (fin_add_swap 2 1 fin_zero) = 2%nat := idpath.
  Example fin_add_swap_2_1_top : fin_to_nat (fin_add_swap 2 1 fin_last) = 1%nat := idpath.

  (** Conjugation, computed. *)
  Example equiv_conj_swap_id
    : fin_to_nat (equiv_conj (fin_add_swap 2 1) perm_id fin_zero) = 0%nat := idpath.

  (** Exchanging blocks of sizes [1] and [1] is a transposition, odd;
      of sizes [2] and [3], it has six inversions, even. *)
  Example sign_fin_add_block_1_1 : sign (fin_add_block 1 1) = true := idpath.
  Example sign_fin_add_block_2_3 : sign (fin_add_block 2 3) = false := idpath.

End Examples.
