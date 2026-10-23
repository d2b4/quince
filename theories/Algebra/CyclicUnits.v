(** The units of a finite field are cyclic. In the finite abelian group
    of units there is a [c] whose order [m] every order divides
    ([OrderProduct]), so every unit is a root of [xᵐ − 1]. The powers
    [c⁰, …, c^(m-1)] are [m] distinct roots of it; a unit [y] that were
    not among them would make [m + 1] distinct roots of a non-zero
    polynomial of degree [m], against [PolyRoots]. So every unit is a
    power of [c], and [m] is the number of units.

    Original. The statements are Mathlib's instance [IsCyclic Rˣ] for a
    finite group of units of a domain (RingTheory.IntegralDomain) and
    [IsCyclic.exists_generator] (GroupTheory.SpecificGroups.Cyclic);
    the proof through an element of maximal order is the classical one;
    nothing is copied.

    Contents:
    1. The polynomial [xᵐ − 1]
    2. The powers of an element as a list
    3. The units are cyclic
    4. A generator of the non-zero elements

    Layer: Algebra.
    Dependencies: ElementOrder, OrderProduct, RingUnits, Polynomial,
    PolyRing, PolyDegree, PolyDivision, PolyEval, PolyRoots;
    Combinatorics ListNoDup; Hierarchy Operations, Notations, Monoid,
    Group, Ring, Field, Power; HoTT Basics, Types, Truncations,
    Spaces.Nat, Spaces.List, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Spaces.List.Core
  Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Field Power.
From Quince.Algebra Require Import ElementOrder OrderProduct RingUnits Polynomial PolyRing
  PolyDegree PolyDivision PolyEval PolyRoots.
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

(** * 3. The units are cyclic *)

Section CyclicUnits.
  Context `{Funext} {K : Type} `{IsDecField K} `{DecidablePaths K} `{Finite K}.

  Local Notation G := (ring_units (A := K)).
  Local Notation upow := (@npow G units_mult units_one).
  Local Notation uord := (elem_order (op := units_mult) (e := units_one) (inv := units_inv)).

  Local Instance finite_units : Finite G := _.

  Context (c : G) (hc : forall x : G, upow x (uord c) = units_one).

  (** Every unit is a root of [x^(ord c) − 1]. *)
  Lemma unit_root (x : G) : eval (pow_minus_one (uord c)) x.1 = 0.
  Proof.
    refine (eval_pow_minus_one _ _ @ _).
    refine (ap (fun w => w - 1) ((ring_units_npow_pr1 x _)^ @ ap pr1 (hc x)) @ _).
    exact (group_inv_r (op := plus) _).
  Qed.

  Lemma units_power (y : G) : {i : nat & ((i < uord c)%nat * (upow c i = y))%type}.
  Proof.
    destruct (pow_list_dec c.1 y.1 (uord c)) as [[k [l p]] | ni].
    - exists k. split; [exact l |]. apply path_ring_units. exact (ring_units_npow_pr1 c k @ p).
    - apply Empty_rec, (lt_irrefl (uord c)).
      refine (transport (fun w => (S w <= uord c)%nat) (length_pow_list c.1 (uord c)) _).
      refine (roots_in_length_decfield (y.1 :: pow_list c.1 (uord c)) (ni, _) (uord c)
                (pow_minus_one (uord c)) (deg_lt_pow_minus_one _)
                (pow_minus_one_nonzero _ decfield_nontrivial (elem_order_pos c)) _).
      + apply nodup_pow_list. intros i j l lj q. apply (pow_lt_order_inj c i j l lj).
        exact (path_ring_units _ _ (ring_units_npow_pr1 c i @ q @ (ring_units_npow_pr1 c j)^)).
      + intros x [p | i]. 1: destruct p; exact (unit_root y).
        destruct (inlist_pow_list c.1 x _ i) as [k [_ p]]. destruct p.
        exact (ap (eval _) (ring_units_npow_pr1 c k)^ @ unit_root (upow c k)).
  Qed.
End CyclicUnits.

Section Cyclic.
  Context `{Funext} {K : Type} `{IsDecField K} `{DecidablePaths K} `{Finite K}.

  Local Notation G := (ring_units (A := K)).
  Local Notation upow := (@npow G units_mult units_one).
  Local Notation uord := (elem_order (op := units_mult) (e := units_one) (inv := units_inv)).

  (** Some unit [c] has every unit as a power [cⁱ] with [i] below its
      order, and that order is the number of units. *)
  Theorem units_cyclic
    : merely {c : G & ((forall y : G, {i : nat & ((i < uord c)%nat * (upow c i = y))%type})
                       * (uord c = fcard G))%type}.
  Proof.
    pose proof (pow_exponent_element (op := units_mult) (e := units_one) (inv := units_inv)) as m.
    strip_truncations. destruct m as [c hc]. apply tr. exists c.
    exact (units_power c hc, elem_order_generator c (units_power c hc)).
  Qed.

  (** * 4. A generator of the non-zero elements *)

  (** A non-zero element of a decidable field is a unit. *)
  Definition unit_of_nonzero (x : K) (nx : x <> 0) : G
    := (x; (/ x; cring_mult_comm _ _ @ decfield_mult_inv x nx)).

  Example unit_of_nonzero_pr1 (x : K) (nx : x <> 0) : (unit_of_nonzero x nx).1 = x := idpath.

  (** Some [g] has every non-zero element as a power. *)
  Corollary field_generator : merely {g : K & forall x : K, x <> 0 -> {i : nat & npow g i = x}}.
  Proof.
    pose proof units_cyclic as m. strip_truncations. destruct m as [c [h _]]. apply tr.
    exists c.1. intros x nx. destruct (h (unit_of_nonzero x nx)) as [i [_ p]].
    exact (i; (ring_units_npow_pr1 c i)^ @ ap pr1 p).
  Qed.

End Cyclic.
