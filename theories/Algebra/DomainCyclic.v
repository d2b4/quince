(** Finite groups of units of an integral domain are cyclic. Let [G] be a
    finite group with an injective map [f] into an integral domain [R]
    that takes products to products and the unit to [1]. Then [G] is
    abelian, since [R] is commutative and [f] injective. So some [c] has
    an order [m] that every order divides ([OrderProduct]), and each
    [f x] is a root of [xᵐ − 1]. The images of [c⁰, …, c^(m-1)] are [m]
    distinct roots; an element [y] that were not a power of [c] would
    add a root [f y], giving [m + 1] distinct roots of a non-zero
    polynomial of degree [m] over the domain, against [PolyRoots]. So
    every element is a power of [c], and [m] is the number of elements.
    The units of an integral domain, when finite, and any finite
    subgroup of them, are such groups through the first projection.

    Original. The statements are Mathlib's
    [isCyclic_of_injective_ringHom] (line 131), the instance
    [IsCyclic Rˣ] for finite [Rˣ] (line 142) and
    [isCyclic_subgroup_units] (line 150) in
    RingTheory/IntegralDomain.lean, read at [56a00585], with "cyclic"
    stated as an element whose powers below its order are every element
    and whose order is the number of elements; the proof through an
    element of maximal order is the classical one, and
    [Algebra.CyclicUnits] is its case of a finite field; nothing is
    copied.

    Contents:
    1. A finite group in an integral domain
    2. The units of an integral domain
    3. Finite subgroups of the units

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Operations Notations Monoid Group Ring Power.
From Quince.Algebra Require Import ElementOrder OrderProduct RingUnits Subgroup PolyEval
  PolyRoots PowMinusOne.
From Quince.Combinatorics Require Import FiniteTypes FiniteDecidable ListNoDup.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. A finite group in an integral domain *)

Section Embedding.
  Context `{Funext} {R : Type} `{IsIntegralDomain R}
    {G : Type} {op : G -> G -> G} {e : G} {inv : G -> G} `{!IsGroup op e inv} `{Finite G}
    (f : G -> R) (f_op : forall x y, f (op x y) = f x * f y) (f_e : f e = 1)
    (f_inj : forall x y, f x = f y -> x = y).

  Local Instance mult_embedded : Mult G := op.
  Local Instance one_embedded : One G := e.
  Local Notation pow := (@npow G op e).
  Local Notation ord := (elem_order (op := op) (e := e) (inv := inv)).

  (** [G] is abelian. *)
  Local Instance isabgroup_embedded : IsAbGroup op e inv
    := Build_IsAbGroup _ _ _ _ _
         (fun x y => f_inj _ _ (f_op x y @ cring_mult_comm _ _ @ (f_op y x)^)).

  Lemma embedded_pow (x : G) (k : nat) : f (pow x k) = npow (f x) k.
  Proof. exact (npow_map f f_op f_e x k). Qed.

  (** A power [cᵏ] with [k < n] is in the list of the first [n] powers. *)
  Lemma inlist_pow_list_lt (c : G) (k n : nat) (l : (k < n)%nat) : InList (pow c k) (pow_list c n).
  Proof.
    induction n as [| n IH]. 1: destruct (not_lt_zero_r k l).
    destruct (equiv_leq_lt_or_eq (leq_pred' l)) as [l' | p].
    - exact (inr (IH l')).
    - destruct p. exact (inl idpath).
  Qed.

  Lemma embedded_root (c : G) (hc : forall x : G, pow x (ord c) = e) (x : G)
    : eval (pow_minus_one (ord c)) (f x) = 0.
  Proof.
    refine (eval_pow_minus_one _ _ @ _).
    refine (ap (fun w => w - 1) ((embedded_pow x _)^ @ ap f (hc x) @ f_e) @ _).
    exact (group_inv_r (op := plus) _).
  Qed.

  Lemma embedded_power (c : G) (hc : forall x : G, pow x (ord c) = e) (y : G)
    : {i : nat & ((i < ord c)%nat * (pow c i = y))%type}.
  Proof.
    destruct (pow_list_dec c y (ord c)) as [s | ni]. 1: exact s.
    apply Empty_rec, (lt_irrefl (ord c)).
    refine (transport (fun w => (S w <= ord c)%nat) (length_pow_list (f c) (ord c)) _).
    refine (roots_in_length (f y :: pow_list (f c) (ord c)) (_, _) (ord c)
              (pow_minus_one (ord c)) (deg_lt_pow_minus_one _)
              (pow_minus_one_nonzero _ intdom_nontrivial (elem_order_pos c)) _).
    - intro i. destruct (inlist_pow_list (f c) (f y) _ i) as [k [lk p]]. apply ni.
      destruct (f_inj _ _ (embedded_pow c k @ p)). exact (inlist_pow_list_lt c k _ lk).
    - apply nodup_pow_list. intros i j l lj q. apply (pow_lt_order_inj c i j l lj).
      exact (f_inj _ _ (embedded_pow c i @ q @ (embedded_pow c j)^)).
    - intros x [p | i]. 1: destruct p; exact (embedded_root c hc y).
      destruct (inlist_pow_list (f c) x _ i) as [k [_ p]]. destruct p.
      exact (ap (eval _) (embedded_pow c k)^ @ embedded_root c hc (pow c k)).
  Qed.

  (** Mathlib's [isCyclic_of_injective_ringHom]: some [c] has every
      element as a power [cⁱ] with [i] below its order, and that order
      is the number of elements. *)
  Theorem cyclic_of_injective_hom
    : merely {c : G & ((forall y : G, {i : nat & ((i < ord c)%nat * (pow c i = y))%type})
                       * (ord c = fcard G))%type}.
  Proof.
    pose proof (pow_exponent_element (op := op) (e := e) (inv := inv)) as m.
    strip_truncations. destruct m as [c hc]. apply tr. exists c.
    exact (embedded_power c hc, elem_order_generator c (embedded_power c hc)).
  Qed.

End Embedding.

(** * 2. The units of an integral domain *)

Section DomainUnits.
  Context `{Funext} {R : Type} `{IsIntegralDomain R}.

  Local Notation G := (ring_units (A := R)).
  Local Notation upow := (@npow G units_mult units_one).
  Local Notation uord := (elem_order (op := units_mult) (e := units_one) (inv := units_inv)).

  (** Mathlib's instance [IsCyclic Rˣ] for finite [Rˣ]. *)
  Theorem domain_units_cyclic `{Finite G}
    : merely {c : G & ((forall y : G, {i : nat & ((i < uord c)%nat * (upow c i = y))%type})
                       * (uord c = fcard G))%type}.
  Proof.
    exact (cyclic_of_injective_hom (G := G) pr1 (fun _ _ => idpath) idpath path_ring_units).
  Qed.

  (** * 3. Finite subgroups of the units *)

  Context (P : G -> Type) `{!IsSubgroup units_mult units_one units_inv P}
    `{Finite (subgroup_carrier P)}.

  Local Notation S := (subgroup_carrier P).
  Local Notation spow := (@npow S (subgroup_mul P) (subgroup_one P)).
  Local Notation sord := (elem_order (op := subgroup_mul P) (e := subgroup_one P)
                            (inv := subgroup_neg P)).

  (** Mathlib's [isCyclic_subgroup_units]. *)
  Theorem subgroup_units_cyclic
    : merely {c : S & ((forall y : S, {i : nat & ((i < sord c)%nat * (spow c i = y))%type})
                       * (sord c = fcard S))%type}.
  Proof.
    refine (cyclic_of_injective_hom (G := S) (fun s => s.1.1) (fun _ _ => idpath) idpath _).
    intros s t p. exact (path_sigma_hprop s t (path_ring_units s.1 t.1 p)).
  Qed.

End DomainUnits.
