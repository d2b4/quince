(** The exponent of a monoid. A number [n] is the exponent when the [j]
    with [gʲ = e] for every [g] are exactly the multiples of [n]; at
    most one [n] is. It is [0] exactly when no positive power is the
    unit for every element at once, and a least positive such power is
    the exponent. Under excluded middle every monoid has an exponent,
    Mathlib's [Monoid.exponent], and every order divides it. In a
    commutative monoid with a positive exponent [n], some element has
    order [n]: start from the unit, of order [1]; while some order does
    not divide the order [a] of the current element, two orders divide
    a third ([Algebra/CommuteOrder]), which is above [a] and divides
    [n]; this stops within [n] steps, and then every [gᵃ = e], so [n]
    divides [a].

    Original. The statements are Mathlib's [Monoid.ExponentExists]
    (line 63), [Monoid.exponent] (line 72), [Monoid.order_dvd_exponent]
    (line 197) and [Monoid.exists_orderOf_eq_exponent] (line 441) in
    GroupTheory/Exponent.lean, read at [56a00585]; there the exponent
    is defined by classical choice, here from the hypothesis
    [ExcludedMiddle], with the relation [IsExponent] needing no choice;
    nothing is copied.

    Contents:
    1. The exponent as a relation
    2. The exponent under excluded middle
    3. An element whose order is the exponent

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Combinatorics Require Import NatDivision BoundedSearch.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Power.
From Quince.Algebra Require Import ElementOrder MonoidOrder CommuteOrder.

Local Open Scope nat_scope.

Section MonoidExponent.
  Context {A : Type} {op : A -> A -> A} {e : A} `{!IsMonoid op e}.

  Local Notation pow := (@npow A op e).
  Local Notation IsOrderOf := (@MonoidOrder.IsOrderOf A op e).

  (** * 1. The exponent as a relation *)

  (** [n] is the exponent: [gʲ = e] for every [g] exactly when [n | j]. *)
  Definition IsExponent (n : nat) : Type := forall j, (forall g, pow g j = e) <-> (n | j).

  (** Some positive power is the unit for every element at once. *)
  Definition ExponentExists : Type := hexists (fun n => ((0 < n) * (forall g, pow g n = e))%type).

  Lemma pow_isexponent (n : nat) (h : IsExponent n) (g : A) : pow g n = e.
  Proof. exact (snd (h n) (nat_divides_refl n) g). Qed.

  Theorem isexponent_unique (m n : nat) (hm : IsExponent m) (hn : IsExponent n) : m = n.
  Proof.
    apply nat_divides_antisym.
    - exact (fst (hm n) (pow_isexponent n hn)).
    - exact (fst (hn m) (pow_isexponent m hm)).
  Qed.

  (** Every order divides the exponent. *)
  Theorem isorderof_divides_isexponent (g : A) (a n : nat) (ha : IsOrderOf g a)
    (hn : IsExponent n) : (a | n).
  Proof. exact (fst (ha n) (pow_isexponent n hn g)). Qed.

  (** A positive [n], below every positive [k] with [gᵏ = e] for all
      [g], is the exponent. *)
  Theorem isexponent_minimal (n : nat) (l : 0 < n) (q : forall g, pow g n = e)
    (m : forall k, 0 < k -> (forall g, pow g k = e) -> n <= k) : IsExponent n.
  Proof.
    intro j. split.
    - intro r. apply (fst (nat_mod_iff_divides _ _)).
      pose proof (fun g => (pow_mod_period g n j (q g))^ @ r g) as pm.
      pose proof (nat_mod_lt_r j n l) as lt.
      destruct (j mod n) as [| s]. 1: reflexivity.
      destruct (lt_irrefl _ (lt_leq_lt_trans (m s.+1 _ pm) lt)).
    - intros [k hk] g. destruct hk. exact (pow_unit_mul g k n (q g)).
  Qed.

  Theorem isexponent_zero (h : ~ ExponentExists) : IsExponent 0.
  Proof.
    intro j. split.
    - intro r. destruct j as [| j]. 1: exact (nat_divides_refl 0).
      destruct (h (tr (j.+1; (_, r)))).
    - intros [k hk] g. rewrite <- hk, nat_mul_zero_r. reflexivity.
  Qed.

  (** * 2. The exponent under excluded middle *)

  Context `{Funext} `{ExcludedMiddle}.

  Local Definition IsUniformPower (n : nat) : Type := ((0 < n) * (forall g, pow g n = e))%type.

  Definition isexponent_exists : {n : nat & IsExponent n}.
  Proof.
    destruct (LEM ExponentExists _) as [h | h].
    - pose (s := minimal_n IsUniformPower (fun n => LEM _ _) h).
      exists s.1. apply (isexponent_minimal s.1 (fst s.2) (snd s.2)). intros k lk qk.
      pose proof (minimal_n_is_minimal IsUniformPower (fun n => LEM _ _) h) as mm.
      strip_truncations. exact (mm k (lk, qk)).
    - exact (0; isexponent_zero h).
  Defined. (* data: the exponent is its first component *)

  (** Mathlib's [Monoid.exponent]: [0] when no positive power is the
      unit for every element. *)
  Definition exponent : nat := isexponent_exists.1.

  Lemma isexponent_exponent : IsExponent exponent.
  Proof. exact isexponent_exists.2. Qed.

  Theorem exponent_eq (n : nat) (h : IsExponent n) : exponent = n.
  Proof. exact (isexponent_unique _ _ isexponent_exponent h). Qed.

  Theorem pow_exponent (g : A) : pow g exponent = e.
  Proof. exact (pow_isexponent _ isexponent_exponent g). Qed.

  (** Mathlib's [Monoid.order_dvd_exponent]. *)
  Theorem order_of_divides_exponent (g : A) : (order_of (op := op) (e := e) g | exponent).
  Proof. exact (isorderof_divides_isexponent g _ _ (isorderof_order_of g) isexponent_exponent). Qed.

End MonoidExponent.

(** In the trivial monoid the exponent is [1]. *)
Example exponent_tt `{Funext} `{ExcludedMiddle}
  : exponent (op := fun _ _ : Unit => tt) (e := tt) = 1.
Proof.
  refine (exponent_eq (op := fun _ _ : Unit => tt) (e := tt) 1 _).
  intro j. split; intros _; [exact (nat_divides_one_l j) |].
  intros []. exact (npow_one_l j).
Qed.

Section CommExponent.
  Context `{Funext} `{ExcludedMiddle}
    {A : Type} {op : A -> A -> A} {e : A} `{!IsCommutativeMonoid op e}.

  Local Notation pow := (@npow A op e).
  Local Notation IsOrderOf := (@MonoidOrder.IsOrderOf A op e).
  Local Notation ord := (order_of (op := op) (e := e)).

  (** * 3. An element whose order is the exponent *)

  (** If every order divides [a], the order of [t], then [a] is the
      exponent [n]. *)
  Lemma isorderof_isexponent_all (n : nat) (hn : IsExponent (op := op) (e := e) n) (t : A)
    (a : nat) (ht : IsOrderOf t a) (all : forall g, (ord g | a)) : IsOrderOf t n.
  Proof.
    refine (transport (IsOrderOf t) _ ht). apply nat_divides_antisym.
    - exact (isorderof_divides_isexponent t a n ht hn).
    - apply (fst (hn a)). intro g. exact (fst (order_of_divides_iff g a) (all g)).
  Qed.

  (** The search: [t] has positive order [a] dividing [n], and [n ≤ a + d]. *)
  Lemma isorderof_isexponent_search (n : nat) (hn : IsExponent (op := op) (e := e) n)
    (n0 : 0 < n) (d : nat)
    : forall (t : A) (a : nat), IsOrderOf t a -> 0 < a -> (n <= a + d)
      -> merely {g : A & IsOrderOf g n}.
  Proof.
    induction d as [| d IH]; intros t a ht a0 nd.
    - apply tr. exists t. refine (transport (IsOrderOf t) _ ht).
      apply leq_antisym. 2: exact (nat_add_zero_r a # nd).
      exact (leq_divides a n n0 (isorderof_divides_isexponent t a n ht hn)).
    - destruct (LEM (hexists (fun g => ~ (ord g | a))) _) as [h | h].
      + strip_truncations. destruct h as [g ng].
        pose proof (isorderof_order_of (op := op) (e := e) g) as og.
        pose proof (gt_zero_divides _ _ (isorderof_divides_isexponent g _ n og hn) n0) as g0.
        destruct (common_multiple_order t a ht a0 g _ og g0) as [z [c [[[hz c0] ac] gc]]].
        apply (IH z c hz c0). refine (leq_trans _ (nat_add_r_monotone d (_ : a < c))).
        1: exact (nat_add_succ_r a d # nd).
        apply lt_iff_not_geq. intro ca.
        pose proof (leq_antisym (leq_divides a c c0 ac) ca) as q. destruct q.
        exact (ng gc).
      + apply tr. exists t. apply (isorderof_isexponent_all n hn t a ht). intro g.
        destruct (dec (ord g | a)) as [y | nn]; [exact y | destruct (h (tr (g; nn)))].
  Qed.

  (** With a positive exponent [n], some element has order [n]. *)
  Theorem isorderof_isexponent (n : nat) (hn : IsExponent (op := op) (e := e) n) (n0 : 0 < n)
    : merely {g : A & IsOrderOf g n}.
  Proof.
    exact (isorderof_isexponent_search n hn n0 n e 1 isorderof_unit _
             (leq_succ_r (leq_refl n))).
  Qed.

  (** Mathlib's [Monoid.exists_orderOf_eq_exponent]. *)
  Theorem exists_order_of_eq_exponent (h : ExponentExists (op := op) (e := e))
    : merely {g : A & ord g = exponent (op := op) (e := e)}.
  Proof.
    pose proof (isexponent_exponent (op := op) (e := e)) as he.
    assert (n0 : 0 < exponent (op := op) (e := e)).
    { strip_truncations. destruct h as [m [m0 qm]].
      exact (gt_zero_divides _ _ (fst (he m) qm) m0). }
    pose proof (isorderof_isexponent _ he n0) as g. strip_truncations. destruct g as [g hg].
    exact (tr (g; order_of_eq g _ hg)).
  Qed.

End CommExponent.
