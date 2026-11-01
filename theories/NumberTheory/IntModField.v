(** The integers modulo a prime form a field. The inverse of the class
    of [x] is the class of a Bézout coefficient [a] with
    [a x + b p = 1] when [p] does not divide [x], and zero otherwise;
    it is well defined because divisibility by [p] is constant on a
    class and inverses are unique. With it [zmod p] is a decidable
    field, and so, for the apartness [x <> y], a field.

    Original, with Mathlib [ZMod] ([ZMod.instField] for a prime modulus)
    and Rocq Stdlib ZArith.Znumtheory ([prime_rel_prime]) as the
    statement list only.

    Contents:
    1. The inverse
    2. The field

    Layer: NumberTheory.
    Dependencies: IntDivides, IntGcd, IntBezout, PrimeDivides, IntMod,
    IntModUnits; Algebra QuotientGroup, IdealGenerated, QuotientRing,
    Divisibility, CRingTactic, RingUnits; Combinatorics
    PrimeDividesPrime; Numbers Int; Hierarchy
    Operations, Notations, Monoid, Ring, Apartness, Field; HoTT Basics,
    Types, Truncations, Colimits.Quotient, Spaces.Nat, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Nat.Core
 Spaces.Int.
From Quince.Combinatorics Require Import NatDivision PrimeDividesPrime.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Apartness Field.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import QuotientGroup IdealGenerated QuotientRing Divisibility
  CRingTactic RingUnits.
From Quince.NumberTheory Require Import IntDivides IntGcd IntBezout PrimeDivides IntMod
  IntModUnits.

Local Open Scope hierarchy_scope.

Section Field.

  Context (p : Prime).

  Local Notation P := (int_of_nat (nat_of_prime p)).

  (** * 1. The inverse *)

  Definition zmod_inv_rep (x : Int) : Int
    := if dec (multiples_of P x) then 0 else (int_bezout x P).1.

  Lemma zmod_inv_rep_zero (x : Int) (d : multiples_of P x) : zmod_inv_rep x = 0.
  Proof.
    unfold zmod_inv_rep. destruct (dec (multiples_of P x)) as [_ | nd]; [reflexivity | elim (nd d)].
  Qed.

  Lemma zmod_inv_rep_spec (x : Int) (nd : ~ multiples_of P x)
    : zmod_class P (zmod_inv_rep x) * zmod_class P x = 1.
  Proof.
    unfold zmod_inv_rep. destruct (dec (multiples_of P x)) as [d | _]; [elim (nd d) |].
    destruct (int_bezout x P) as [a [b e]].
    exact (zmod_bezout_inverse P x a b (e @ int_coprime_comm _ _ (snd (int_coprime_prime p x) nd))).
  Qed.

  Global Instance inv_zmod : Inv (zmod P).
  Proof.
    srapply (Quotient_rec (qrel (op := plus) (inv := neg) (multiples_of P)) (zmod P)
               (fun x => zmod_class P (zmod_inv_rep x))).
    intros x x' r. change (multiples_of P (- x + x')) in r.
    destruct (dec (multiples_of P x)) as [d | nd].
    - assert (d' : multiples_of P x').
      { refine (transport _ _ (multiples_of_plus P _ _ d r)). cring_paths. }
      exact (ap (zmod_class P) (zmod_inv_rep_zero x d @ (zmod_inv_rep_zero x' d')^)).
    - assert (nd' : ~ multiples_of P x').
      { intro d'. apply nd. refine (transport _ _ (multiples_of_minus P _ _ d' r)). cring_paths. }
      refine (cring_inverse_unique (zmod_class P x) _ _ (zmod_inv_rep_spec x nd) _).
      exact (ap (fun q => _ * q) (@qglue _ (qrel (op := plus) (inv := neg) (multiples_of P)) x x' r)
             @ zmod_inv_rep_spec x' nd').
  Defined. (* data: an instance whose fields are computed with *)

  Example zmod_inv_class (x : Int) : / zmod_class P x = zmod_class P (zmod_inv_rep x) := idpath.

  (** * 2. The field *)

  Lemma zmod_nontrivial : (1 : zmod P) <> 0.
  Proof.
    intro e. apply (prime_not_divides_one p).
    exact (fst (multiples_of_nat_iff p 1) (fst (zmod_zero_iff P 1) e)).
  Qed.

  Lemma zmod_inv_zero : (/ 0 : zmod P) = 0.
  Proof. exact (ap (zmod_class P) (zmod_inv_rep_zero 0 (multiples_of_zero_r P))). Qed.

  Lemma zmod_mult_inv (q : zmod P) (nq : q <> 0) : q / q = 1.
  Proof.
    pose proof (zmod_class_surj P q) as h. strip_truncations.
    destruct h as [x px]. revert nq. destruct px. intro nq.
    refine (cring_mult_comm _ _ @ zmod_inv_rep_spec x _).
    exact (fun d => nq (snd (zmod_zero_iff P x) d)).
  Qed.

  (** Built from its fields, so that its ring is the ring of [zmod P] by
      computation. *)
  Global Instance isdecfield_zmod : IsDecField (zmod P)
    := Build_IsDecField _ _ _ _ _ _ _ _ zmod_nontrivial zmod_inv_zero zmod_mult_inv.

  Definition isfield_zmod `{Funext} : @IsField (zmod P) _ _ _ _ _ apart_decidable recip_of_inv
    := isfield_isdecfield.

End Field.

Example zmod_inv_3_mod_7
  : zmod_eqb 7%int (/ zmod_class (int_of_nat (nat_of_prime (7%nat; isprime_7))) 3%int)
      (zmod_class 7%int 5%int) = true
  := idpath.
