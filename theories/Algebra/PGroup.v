(** Finite [p]-groups. For a prime [p], a finite group is a [p]-group
    when its order is a power of [p]. A divisor of [pⁿ] is [1] or a
    multiple of [p], so every orbit of a [p]-group acting on a finite
    set has one point or a multiple of [p] points; hence the set and its
    fixed points have cardinalities congruent modulo [p]. Acting by
    conjugation, a non-trivial [p]-group has a centre whose order [p]
    divides, so its centre is non-trivial.

    Original. The statement shapes are Mathlib's [IsPGroup.iff_card],
    [IsPGroup.card_modEq_card_fixedPoints] and
    [IsPGroup.center_nontrivial] (GroupTheory.PGroup), with the
    cardinality form of [IsPGroup] for a finite group; nothing is
    copied. Differences: the congruence is stated as the cardinality
    of the set being that of its fixed points plus [k p]; a
    non-trivial [p]-group is one whose order has a positive exponent,
    Mathlib's [Nontrivial] read through [IsPGroup.nontrivial_iff_card],
    and its centre non-trivial as [1 < |Z(G)|]; sections 2 and 3
    assume [Univalence], which Mathlib does not.

    Contents:
    1. Divisors of a prime power
    2. Fixed points of a [p]-group action
    3. The centre of a [p]-group

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient
  Spaces.Nat.Core.
From Quince.Combinatorics Require Import FiniteTypes NatDivision.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid
  AlgebraStructures.
From Quince.Combinatorics Require Import ClassCount.
From Quince.Algebra Require Import Subgroup NormalClosure GroupAction OrbitStabiliser
  OrbitCount ClassEquation.

Local Open Scope nat_scope.

(** * 1. Divisors of a prime power *)

Lemma prime_power_divisor (p : Prime) (n a : nat)
  : (a | nat_pow p n) -> (a = 1) + (p | a).
Proof.
  revert a. induction n as [|n IH]; intros a [b hb].
  - left. exact (nat_divides_antisym a 1 (b; hb) (nat_divides_one_l a)).
  - destruct (nat_divides_prime_l p b a (nat_pow p n; nat_mul_comm _ _ @ hb^)) as [[k hk]|d].
    2: exact (inr d).
    apply IH. exists k.
    refine ((nat_div_mul_cancel_r _ p _)^ @ _ @ nat_div_mul_cancel_r _ p _).
    apply (ap (fun m => m / p)).
    refine ((nat_mul_assoc k a p)^ @ ap (nat_mul k) (nat_mul_comm a p) @ _).
    exact (nat_mul_assoc k p a @ ap (fun m => m * a) hk @ hb @ nat_mul_comm _ _).
Qed.

Example prime_power_divisor_8 : (4 | nat_pow 2 3) := (2; idpath).

(** A finite group of order a power of [p]. *)
Definition IsPGroup (p : nat) (A : Type) `{Finite A} : Type := {n : nat & fcard A = nat_pow p n}.

Example ispgroup_fin_four : IsPGroup 2 (Fin 4) := (2; idpath).

(** * 2. Fixed points of a [p]-group action *)

Section FixedPoints.
  Context `{Univalence} {A X : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} (act : A -> X -> X) `{!IsAction op e act} `{Finite A} `{Finite X}
    (p : Prime) (hA : IsPGroup p A).

  Lemma pgroup_orbit_card (z : Quotient (orbit act))
    : orbit_card act z <> 1 -> (p | orbit_card act z).
  Proof.
    revert z. srapply Quotient_ind_hprop. intros x c.
    pose proof (orbit_card_divides act x) as d. rewrite hA.2 in d.
    destruct (prime_power_divisor p hA.1 _ d) as [c1|m].
    - exact (Empty_rec (c c1)).
    - exact m.
  Qed.

  (** The set and its fixed points are congruent modulo [p]. *)
  Theorem pgroup_fixed_congruence
    : {k : nat & fcard X = fcard {x : X & fixed act x} + k * p}.
  Proof.
    destruct (divides_finadd p
                (fun u : {z : Quotient (orbit act) & orbit_card act z <> 1} => orbit_card act u.1)
                (fun u => pgroup_orbit_card u.1 u.2)) as [k hk].
    exists k. refine (fcard_orbits act @ ap011 nat_add _ _).
    - exact (ap (fun fY => @fcard _ fY) (path_ishprop _ _)).
    - exact (ap (fun fY => @finadd _ fY _) (path_ishprop _ _) @ hk^).
  Qed.

  Corollary pgroup_fixed_divides : (p | fcard X) <-> (p | fcard {x : X & fixed act x}).
  Proof.
    destruct pgroup_fixed_congruence as [k hk]. rewrite hk.
    split.
    - intro m. exact (nat_divides_add_l _ _ _ (nat_divides_mul_r' k p) m).
    - intro m. exact (nat_divides_add _ _ _ m (nat_divides_mul_r' k p)).
  Qed.
End FixedPoints.

(** * 3. The centre of a [p]-group *)

Section Centre.
  Context `{Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{Finite A} (p : Prime) (hA : IsPGroup p A) (n0 : 0 < hA.1).

  Local Notation conj := (conj_by (op := op) (inv := inv)).

  Theorem pgroup_centre_divides : (p | fcard (subgroup_carrier (centre (op := op)))).
  Proof.
    refine (transport (fun m => (p | m))
              (fcard_equiv' (equiv_fixed_centre (op := op) (e := e) (inv := inv))) _).
    apply (fst (pgroup_fixed_divides conj p hA)).
    rewrite hA.2. destruct hA.1 as [|n].
    - exact (Empty_rec (not_lt_zero_r _ n0)).
    - exact (nat_divides_mul_l' p (nat_pow p n)).
  Qed.

  (** A non-trivial [p]-group has a centre of more than one element. *)
  Corollary pgroup_centre_nontrivial : 1 < fcard (subgroup_carrier (centre (op := op))).
  Proof.
    refine (lt_lt_leq_trans (gt_one_isprime (n := p)) _).
    exact (leq_divides _ _ (fcard_pos (e; centre_unit)) pgroup_centre_divides).
  Qed.
End Centre.
