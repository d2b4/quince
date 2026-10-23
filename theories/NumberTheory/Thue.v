(** Thue's lemma. Let [p] be a prime, [m = ⌊√p⌋] and [x] an integer.
    There are integers [u] and [v], not both [0], with [|u|, |v| ≤ m]
    and [u ≡ xv (mod p)]. The [(m + 1)²] pairs [(a, b)] with
    [0 ≤ a, b ≤ m] outnumber the [p] residues, so two distinct pairs
    leave the same residue of [a − xb]; their difference is [(u, v)].

    Original. The lemma is Thue's, in the form used for
    Fermat's two-squares theorem; Mathlib proves that theorem through the
    Gaussian integers instead ([Nat.Prime.sq_add_sq],
    NumberTheory.SumTwoSquares, read at [56a00585]); nothing is copied.

    Contents:
    1. The pigeonhole
    2. Thue's lemma

    Layer: NumberTheory.
    Dependencies: NatSqrt, IntResidue; Combinatorics FinInjective,
    FinArith; Algebra Divisibility, PairSums, CRingTactic; Numbers Nat,
    Int, IntAbs; Hierarchy Operations, Notations, Ring; HoTT Basics,
    Types, Spaces.Nat, Spaces.Int, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int
  Spaces.Finite.Fin Spaces.Finite.FinNat Spaces.Finite.Finite Universes.HSet.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Ring.
From Quince.Combinatorics Require Import FinInjective FinArith.
From Quince.Numbers Require Import Nat Int IntAbs.
From Quince.Algebra Require Import IdealGenerated Divisibility PairSums CRingTactic.
From Quince.NumberTheory Require Import IntResidue NatSqrt.

Local Open Scope hierarchy_scope.

(** * 1. The pigeonhole *)

(** A map from [Fin n] to [Fin k] with [k < n] sends two distinct
    places to one. *)
Lemma fin_pigeonhole {n k : nat} (f : Fin n -> Fin k) (l : (k < n)%nat)
  : {i : Fin n & {j : Fin n & ((f i = f j) * (i <> j))%type}}.
Proof.
  destruct (fin_injective_dec f) as [inj | c]; [| exact c].
  change (fcard (Fin k) < fcard (Fin n))%nat in l.
  elim (lt_irrefl _ (lt_leq_lt_trans (leq_inj_finite f (isembedding_isinj_hset f inj)) l)).
Qed.

(** * 2. Thue's lemma *)

Section Thue.
  Context (p : Prime) (x : Int).

  Local Notation P := (int_of_nat (nat_of_prime p)).
  Local Notation m := (nat_sqrt (nat_of_prime p)).
  Local Notation val a b := (int_of_nat a - x * int_of_nat b).

  (** The residue of [a − xb], as a place of [Fin p]. *)
  Local Notation res ab
    := (finnat_to_fin (int_residue p (val (fin_to_nat (fst ab)) (fin_to_nat (snd ab)));
                       int_residue_lt p (lt_zero_prime p) _) : Fin p).

  Lemma lt_succ_sub_abs (a a' : Fin (S m))
    : (int_abs ((int_of_nat (fin_to_nat a) - int_of_nat (fin_to_nat a'))%hierarchy) <= m)%nat.
  Proof.
    exact (leq_pred' (int_abs_sub_lt (S m) _ _ (is_bounded_fin_to_nat a)
                        (is_bounded_fin_to_nat a'))).
  Qed.

  Lemma sub_nonzero (a a' : Fin (S m)) (ne : a <> a')
    : int_of_nat (fin_to_nat a) - int_of_nat (fin_to_nat a') <> 0.
  Proof.
    intro z. apply ne, fin_to_nat_inj.
    refine ((int_abs_of_nat _)^ @ ap int_abs _ @ int_abs_of_nat _).
    refine ((int_add_0_r _)^ @ ap (fun w => _ + w) (int_add_neg_l _)^ @ _).
    refine (int_add_assoc _ _ _ @ ap (fun w => w + _) z @ int_add_0_l _).
  Qed.

  (** Thue's lemma: [u ≡ xv (mod p)] with [|u|, |v| ≤ ⌊√p⌋], not both
      [0]. *)
  Theorem thue_lemma
    : {u : Int & {v : Int & ((u <> 0) + (v <> 0))
        * ((int_abs u <= m)%nat * ((int_abs v <= m)%nat * multiples_of P (u - x * v)))}}%type.
  Proof.
    destruct (fin_pigeonhole (fun i => res ((equiv_fin_mul (S m) (S m))^-1 i))
                (lt_succ_nat_sqrt p)) as [i [j [e ne]]].
    set (E := equiv_fin_mul (S m) (S m)) in e.
    set (ab := E^-1 i) in e. set (ab' := E^-1 j) in e.
    exists (int_of_nat (fin_to_nat (fst ab)) - int_of_nat (fin_to_nat (fst ab'))),
      (int_of_nat (fin_to_nat (snd ab)) - int_of_nat (fin_to_nat (snd ab'))).
    refine (_, (lt_succ_sub_abs _ _, (lt_succ_sub_abs _ _, _))).
    - destruct (dec_paths (fst ab) (fst ab')) as [ea | na]; [| exact (inl (sub_nonzero _ _ na))].
      destruct (dec_paths (snd ab) (snd ab')) as [eb | nb]; [| exact (inr (sub_nonzero _ _ nb))].
      elim ne. refine ((eisretr E i)^ @ ap E _ @ eisretr E j). exact (path_prod' ea eb).
    - pose proof ((ap pr1 (path_finnat_to_fin_to_finnat _))^ @ ap fin_to_nat e
                    @ ap pr1 (path_finnat_to_fin_to_finnat _)) as r.
      cbn [pr1] in r.
      pose proof (int_residue_spec p (lt_zero_prime p)
                    (val (fin_to_nat (fst ab)) (fin_to_nat (snd ab)))) as s.
      pose proof (int_residue_spec p (lt_zero_prime p)
                    (val (fin_to_nat (fst ab')) (fin_to_nat (snd ab')))) as s'.
      rewrite <- r in s'.
      refine (transport (multiples_of P) _ (multiples_of_minus _ _ _ s s')). cring_paths.
  Qed.

End Thue.
