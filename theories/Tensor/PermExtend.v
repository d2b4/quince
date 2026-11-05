(** A permutation of one block of places, extended by the identity on
    the other. [Fin (q + p)] splits by [equiv_fin_add q p] into the [p]
    low places and the [q] high ones; [perm_ext_r q p t] permutes the low
    block by [t] and [perm_ext_l q p t] the high block. Neither moves a
    place across the blocks, and within its block it keeps the order of
    [t]'s places, so its inversions are those of [t] and its sign is the
    sign of [t]. The permutations of [Fin n] number [n!], so a sum of a
    constant over them is [n!] times it.

    Original, over [Tensor/BlockSign] (positions of [equiv_fin_add] and
    sums over [Fin (k + l)]), [Algebra/Sign] and
    [Combinatorics/FiniteClosure] ([fcard_aut]).

    Contents:
    1. Extending a permutation of one block
    2. The sign of an extension
    3. Sums over the permutations
    4. Examples

    Layer: Tensor.
    Dependencies: BlockSign; LinearAlgebra PermSum; Analysis TaylorPoly;
    Algebra SymmetricGroup, Sign, PairSums; Combinatorics FiniteTypes,
    ListSum, FiniteSum, FiniteSumRing, FiniteClosure, FinArith; Reals
    Axioms, Ring; Hierarchy Operations, Notations, Monoid, Ring, FinSets;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring.
From Quince.Reals Require Import Axioms Ring.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum FiniteSumRing
  FiniteClosure FinArith.
From Quince.Algebra Require Import SymmetricGroup Sign PairSums.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Analysis Require Import TaylorPoly.
From Quince.Tensor Require Import BlockSign.

Local Open Scope hierarchy_scope.

(** * 1. Extending a permutation of one block *)

Section Extend.

  Context `{Funext}.

  Definition perm_ext_r (q p : nat) (t : perm (Fin p)) : perm (Fin (q + p)%nat)
    := equiv_fin_add q p oE (1 +E t) oE (equiv_fin_add q p)^-1.

  Definition perm_ext_l (q p : nat) (t : perm (Fin q)) : perm (Fin (q + p)%nat)
    := equiv_fin_add q p oE (t +E 1) oE (equiv_fin_add q p)^-1.

  Lemma perm_ext_r_inr (q p : nat) (t : perm (Fin p)) (x : Fin p)
    : perm_ext_r q p t (equiv_fin_add q p (inr x)) = equiv_fin_add q p (inr (t x)).
  Proof. unfold perm_ext_r. cbn. rewrite eissect. reflexivity. Qed.

  Lemma perm_ext_r_inl (q p : nat) (t : perm (Fin p)) (y : Fin q)
    : perm_ext_r q p t (equiv_fin_add q p (inl y)) = equiv_fin_add q p (inl y).
  Proof. unfold perm_ext_r. cbn. rewrite eissect. reflexivity. Qed.

  Lemma perm_ext_l_inl (q p : nat) (t : perm (Fin q)) (y : Fin q)
    : perm_ext_l q p t (equiv_fin_add q p (inl y)) = equiv_fin_add q p (inl (t y)).
  Proof. unfold perm_ext_l. cbn. rewrite eissect. reflexivity. Qed.

  Lemma perm_ext_l_inr (q p : nat) (t : perm (Fin q)) (x : Fin p)
    : perm_ext_l q p t (equiv_fin_add q p (inr x)) = equiv_fin_add q p (inr x).
  Proof. unfold perm_ext_l. cbn. rewrite eissect. reflexivity. Qed.

End Extend.

(** * 2. The sign of an extension *)

(** The sign of a permutation is a sum in the two-element group, as in
    [Algebra/Sign]. *)
#[local] Existing Instances Sign.plus_bool_sign Sign.zero_bool_sign
  Sign.iscommutativemonoid_xorb_sign.

Section ExtendSign.

  Context `{Funext}.

  Lemma sign_perm_ext_r (q p : nat) (t : perm (Fin p)) : sign (perm_ext_r q p t) = sign t.
  Proof.
    unfold sign. rewrite sum_fin_fin_add.
    rewrite (sum_fin_ext q _ (fun _ => false)), (sum_fin_ext p _ (fun x => sum_fin p (inversion t x))).
    - rewrite sum_fin_zero. exact (monoid_unit_l (op := plus) _).
    - intro x. rewrite sum_fin_fin_add.
      rewrite (sum_fin_ext q _ (fun _ => false)), (sum_fin_ext p _ (inversion t x)).
      + rewrite sum_fin_zero. exact (monoid_unit_l (op := plus) _).
      + intro x'. unfold inversion, fin_ltb.
        rewrite !perm_ext_r_inr, !fin_to_nat_fin_add_inr. reflexivity.
      + intro y. unfold inversion, fin_ltb.
        rewrite perm_ext_r_inr, perm_ext_r_inl, fin_to_nat_fin_add_inl, !fin_to_nat_fin_add_inr.
        rewrite (nat_ltb_add_r _ _ _ (fin_to_nat_bound x)),
          (nat_ltb_add_false _ _ _ (fin_to_nat_bound (t x))).
        reflexivity.
    - intro y. rewrite sum_fin_fin_add.
      rewrite (sum_fin_ext q _ (fun _ => false)), (sum_fin_ext p _ (fun _ => false)).
      + rewrite !sum_fin_zero. reflexivity.
      + intro x. unfold inversion, fin_ltb.
        rewrite fin_to_nat_fin_add_inl, fin_to_nat_fin_add_inr.
        rewrite (nat_ltb_add_false _ _ _ (fin_to_nat_bound x)). reflexivity.
      + intro y'. unfold inversion, fin_ltb.
        rewrite !perm_ext_r_inl, !fin_to_nat_fin_add_inl, nat_ltb_add_l, nat_ltb_add_l.
        exact (andb_ltb_asym _ _).
  Qed.

  Lemma sign_perm_ext_l (q p : nat) (t : perm (Fin q)) : sign (perm_ext_l q p t) = sign t.
  Proof.
    unfold sign. rewrite sum_fin_fin_add.
    rewrite (sum_fin_ext q _ (fun y => sum_fin q (inversion t y))), (sum_fin_ext p _ (fun _ => false)).
    - rewrite sum_fin_zero. exact (monoid_unit_r (op := plus) _).
    - intro x. rewrite sum_fin_fin_add.
      rewrite (sum_fin_ext q _ (fun _ => false)), (sum_fin_ext p _ (fun _ => false)).
      + rewrite !sum_fin_zero. reflexivity.
      + intro x'. unfold inversion, fin_ltb.
        rewrite !perm_ext_l_inr, !fin_to_nat_fin_add_inr. exact (andb_ltb_asym _ _).
      + intro y. unfold inversion, fin_ltb.
        rewrite perm_ext_l_inr, perm_ext_l_inl, !fin_to_nat_fin_add_inl, fin_to_nat_fin_add_inr.
        rewrite (nat_ltb_add_r _ _ _ (fin_to_nat_bound x)),
          (nat_ltb_add_false _ _ _ (fin_to_nat_bound x)).
        reflexivity.
    - intro y. rewrite sum_fin_fin_add.
      rewrite (sum_fin_ext q _ (inversion t y)), (sum_fin_ext p _ (fun _ => false)).
      + rewrite sum_fin_zero. exact (monoid_unit_r (op := plus) _).
      + intro x. unfold inversion, fin_ltb.
        rewrite fin_to_nat_fin_add_inl, fin_to_nat_fin_add_inr.
        rewrite (nat_ltb_add_false _ _ _ (fin_to_nat_bound x)). reflexivity.
      + intro y'. unfold inversion, fin_ltb.
        rewrite !perm_ext_l_inl, !fin_to_nat_fin_add_inl, !nat_ltb_add_l. reflexivity.
  Qed.

  Lemma sign_ring_perm_ext_r {R : Type} `{IsCommutativeRing R} (q p : nat) (t : perm (Fin p))
    : sign_ring (R := R) (perm_ext_r q p t) = sign_ring t.
  Proof. unfold sign_ring. rewrite sign_perm_ext_r. reflexivity. Qed.

  Lemma sign_ring_perm_ext_l {R : Type} `{IsCommutativeRing R} (q p : nat) (t : perm (Fin q))
    : sign_ring (R := R) (perm_ext_l q p t) = sign_ring t.
  Proof. unfold sign_ring. rewrite sign_perm_ext_l. reflexivity. Qed.

End ExtendSign.

(** * 3. Sums over the permutations *)

Section PermCount.

  Context `{Funext}.

  Lemma fsum_perm_const (n : nat) (c : R)
    : fsum (fun _ : perm (Fin n) => c) = Rfact n * c.
  Proof.
    rewrite fsum_const, fcard_aut, <- INR_of_nat. reflexivity.
  Qed.

End PermCount.

(** * 4. Examples *)

Section Examples.

  Context `{Funext}.

  (** In [Fin (2 + 3)], extending the transposition of the two low
      places of [Fin 3] exchanges places [0] and [2] and fixes the high
      ones. *)
  Example perm_ext_r_swap
    : fin_to_nat (perm_ext_r 2 3 (swap (X := Fin 3) fin_zero fin_last) fin_zero) = 2%nat
    := idpath.
  Example perm_ext_r_swap_high
    : fin_to_nat (perm_ext_r 2 3 (swap (X := Fin 3) fin_zero fin_last) fin_last) = 4%nat
    := idpath.
  Example perm_ext_l_swap
    : fin_to_nat (perm_ext_l 2 3 (swap (X := Fin 2) fin_zero fin_last) fin_last) = 3%nat
    := idpath.

  (** The extension of a transposition is odd. *)
  Example sign_perm_ext_l_swap
    : sign (perm_ext_l 2 3 (swap (X := Fin 2) fin_zero fin_last)) = true := idpath.

End Examples.
