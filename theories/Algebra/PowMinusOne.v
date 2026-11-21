(** The polynomial [xᵐ − 1] and the powers of an element as a list, the
    two tools of the counting argument that a finite group of units is
    cyclic ([Algebra.DomainCyclic], [Algebra.CyclicUnits]). [xᵐ − 1]
    evaluates to [xᵐ − 1], has degree below [m + 1], and is non-zero
    for [m > 0] over a non-trivial ring. The list [cⁿ⁻¹, …, c⁰] has
    length [n], its members are the powers [cᵏ] with [k < n], membership
    is decidable when paths are, and it has no repetition when the
    powers below [n] are distinct.

    Original. Moved unchanged from [Algebra.CyclicUnits], sections 1
    and 2, so that [DomainCyclic] and [CyclicUnits] share them.

    Contents:
    1. The polynomial [xᵐ − 1]
    2. The powers of an element as a list

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Operations Notations Monoid Group Ring Power.
From Quince.Algebra Require Import Polynomial PolyRing PolyDegree PolyDivision PolyEval PolyRoots.
From Quince.Combinatorics Require Import ListNoDup.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The polynomial [xᵐ − 1] *)

Section PowMinusOne.
  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Local Notation P := (poly (R := R)).

  Definition pow_minus_one (m : nat) : P := npow var m + const (- 1).

  Example pow_minus_one_zero : pow_minus_one 0 = 1 + const (- 1) := idpath.

  Lemma eval_pow_minus_one (m : nat) (x : R) : eval (pow_minus_one m) x = npow x m - 1.
  Proof.
    refine (eval_plus _ _ x @ ap011 plus _ (eval_const _ x)).
    pose proof (npow_map (fun F => eval F x) (fun F G => eval_mult F G x) (eval_const 1 x) var m)
      as q.
    exact (q @ ap (fun y => npow y m) (peval_var idmap x)).
  Qed.

  Lemma deg_lt_pow_minus_one (m : nat) : deg_lt (pow_minus_one m) (S m).
  Proof.
    apply deg_lt_plus.
    - intro k.
      refine (ap (fun F => pcoeff F _) (monoid_unit_r (op := mult) (unit := one) _)^ @ _).
      exact (ap (pcoeff _) (nat_add_succ_r m k)^ @ pcoeff_npow_var m (S k) one).
    - exact (deg_lt_mono (const (- one)) 1 m (deg_lt_class [- one])).
  Qed.

  Lemma pow_minus_one_nonzero (m : nat) (nt : (1 : R) <> 0) (hm : (0 < m)%nat)
    : pow_minus_one m <> 0.
  Proof.
    intro z. apply nt. destruct m as [| m]. 1: destruct (lt_irrefl _ hm).
    refine (_ @ ap (fun F => pcoeff F (S m)) z). unfold pow_minus_one.
    refine (_ @ (pcoeff_plus _ _ _)^).
    refine (_ @ (monoid_unit_r (op := plus) (unit := zero) _)^).
    refine (_ @ ap (fun F => pcoeff F _) (monoid_unit_r (op := mult) (unit := one) (npow var _))).
    exact ((pcoeff_npow_var (S m) 0 one)^ @ ap (pcoeff _) (nat_add_zero_r _)).
  Qed.
End PowMinusOne.

(** * 2. The powers of an element as a list *)

Section PowList.
  Context {A : Type} `{Mult A, One A}.

  (** [cⁿ⁻¹, …, c⁰]. *)
  Fixpoint pow_list (c : A) (n : nat) : list A
    := match n with O => nil | S n => npow c n :: pow_list c n end.

  Example pow_list_two (c : A) : pow_list c 2 = [c * 1, 1] := idpath.

  Lemma length_pow_list (c : A) (n : nat) : length (pow_list c n) = n.
  Proof. induction n as [| n IH]; [reflexivity | exact (ap S IH)]. Qed.

  Lemma inlist_pow_list (c y : A) (n : nat) (i : InList y (pow_list c n))
    : {k : nat & ((k < n)%nat * (npow c k = y))%type}.
  Proof.
    induction n as [| n IH]. 1: destruct i.
    destruct i as [p | i]. 1: exact (n; (_, p)).
    destruct (IH i) as [k [l p]]. exact (k; (lt_succ_r l, p)).
  Qed.

  Lemma pow_list_dec `{DecidablePaths A} (c y : A) (n : nat)
    : {k : nat & ((k < n)%nat * (npow c k = y))%type} + ~ InList y (pow_list c n).
  Proof.
    induction n as [| n IH]. 1: exact (inr idmap).
    destruct (dec_paths (npow c n) y) as [p | np]. 1: exact (inl (n; (_, p))).
    destruct IH as [[k [l p]] | ni]. 1: exact (inl (k; (lt_succ_r l, p))).
    right. intros [p | i]; [exact (np p) | exact (ni i)].
  Defined. (* data: which side it takes is used *)

  Lemma nodup_pow_list (c : A) (n : nat)
    (d : forall i j, (i < j)%nat -> (j < n)%nat -> npow c i <> npow c j)
    : list_nodup (pow_list c n).
  Proof.
    induction n as [| n IH]. 1: exact tt. split.
    - intro i. destruct (inlist_pow_list c _ n i) as [k [l p]]. exact (d k n l _ p).
    - apply IH. intros i j l lj. exact (d i j l (lt_succ_r lj)).
  Qed.
End PowList.
