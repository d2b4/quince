(** The order of an element of any monoid. A number [n] is the order of
    [g] when the powers [gʲ] that are the unit are exactly those with
    [n | j]; at most one [n] is, since two such numbers divide each
    other. The order is [0] exactly when no positive power is the unit,
    and a positive [n] with [gⁿ = e] below every other positive such
    power is the order, by division with remainder. Under excluded
    middle every element has an order: either some positive power is
    the unit, and the least one is found by bounded search, or none is,
    and the order is [0]. This gives [order_of], Mathlib's [orderOf].
    For [n > 0] the power [gⁿ] has order [m / gcd m n] when [g] has
    order [m]. In a finite group the order is (a2)'s [elem_order].

    Original. The statements are Mathlib's [orderOf] (line 181),
    [orderOf_eq_zero_iff'] (line 214), [orderOf_one] (line 257),
    [orderOf_dvd_iff_pow_eq_one] (line 276) and [orderOf_pow'] (line
    416) in GroupTheory/OrderOfElement.lean, read at [56a00585]; there
    [orderOf] is defined by classical choice, here from the hypothesis
    [ExcludedMiddle], and the relation [IsOrderOf] needs no choice;
    nothing is copied.

    Contents:
    1. The order as a relation
    2. Order zero and positive orders
    3. The order of a power
    4. The order under excluded middle
    5. Finite groups

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Combinatorics Require Import NatDivision NatCoprime BoundedSearch FiniteTypes.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Power.
From Quince.Algebra Require Import ElementOrder.

Local Open Scope nat_scope.

(** [a g | c g] with [g > 0] gives [a | c]. *)
Lemma nat_divides_mul_cancel_r (a c g : nat) (hg : 0 < g) (d : (a * g | c * g)) : (a | c).
Proof.
  destruct d as [t ht]. exists t. apply (isinj_nat_mul_r g hg).
  exact ((nat_mul_assoc _ _ _)^ @ ht).
Qed.

Section MonoidOrder.
  Context {A : Type} {op : A -> A -> A} {e : A} `{!IsMonoid op e}.

  Local Notation pow := (@npow A op e).

  (** * 1. The order as a relation *)

  (** [n] is the order of [g]: the powers [gʲ] equal to the unit are
      exactly those with [n | j]. *)
  Definition IsOrderOf (g : A) (n : nat) : Type := forall j, pow g j = e <-> (n | j).

  Lemma pow_isorderof (g : A) (n : nat) (h : IsOrderOf g n) : pow g n = e.
  Proof. exact (snd (h n) (nat_divides_refl n)). Qed.

  Theorem isorderof_unique (g : A) (m n : nat) (hm : IsOrderOf g m) (hn : IsOrderOf g n) : m = n.
  Proof.
    apply nat_divides_antisym.
    - exact (fst (hm n) (pow_isorderof g n hn)).
    - exact (fst (hn m) (pow_isorderof g m hm)).
  Qed.

  Lemma isorderof_unit : IsOrderOf e 1.
  Proof. intro j. split; intros _; [exact (nat_divides_one_l j) | exact (npow_one_l j)]. Qed.

  (** A multiple of a power that is the unit is a power that is the unit. *)
  Lemma pow_unit_mul (g : A) (k n : nat) (q : pow g n = e) : pow g (k * n) = e.
  Proof. exact (npow_mul g k n @ ap (fun y => pow y k) q @ npow_one_l k). Qed.

  (** * 2. Order zero and positive orders *)

  Theorem isorderof_zero_iff (g : A) : IsOrderOf g 0 <-> (forall n, 0 < n -> pow g n <> e).
  Proof.
    split.
    - intros h n l q. destruct (fst (h n) q) as [k hk].
      rewrite <- hk, nat_mul_zero_r in l. exact (lt_irrefl 0 l).
    - intros h j. split.
      + intro q. destruct j as [| j]. 1: exact (nat_divides_refl 0).
        destruct (h j.+1 _ q).
      + intros [k hk]. rewrite <- hk, nat_mul_zero_r. reflexivity.
  Qed.

  (** A positive [n] with [gⁿ = e], below every positive [k] with
      [gᵏ = e], is the order. *)
  Theorem isorderof_minimal (g : A) (n : nat) (l : 0 < n) (q : pow g n = e)
    (m : forall k, 0 < k -> pow g k = e -> n <= k) : IsOrderOf g n.
  Proof.
    intro j. split.
    - intro r. apply (fst (nat_mod_iff_divides _ _)).
      pose proof (pow_mod_period g n j q) as pm.
      pose proof (nat_mod_lt_r j n l) as lt.
      destruct (j mod n) as [| s]. 1: reflexivity.
      destruct (lt_irrefl _ (lt_leq_lt_trans (m s.+1 _ (pm^ @ r)) lt)).
    - intros [k hk]. destruct hk. exact (pow_unit_mul g k n q).
  Qed.

  (** * 3. The order of a power *)

  (** For [n > 0], if [g] has order [m] then [gⁿ] has order [m / gcd m n]. *)
  Theorem isorderof_pow (g : A) (m n : nat) (h : IsOrderOf g m) (hn : 0 < n)
    : IsOrderOf (pow g n) (m / nat_gcd m n).
  Proof.
    pose proof (gt_zero_divides _ _ (divides_l_nat_gcd_r m n) hn) as hg.
    destruct (nat_divides_l_gcd_l m n) as [a ha], (divides_l_nat_gcd_r m n) as [b hb].
    pose proof (nat_coprime_cofactors m n a b hg ha hb) as c.
    rewrite (ap (fun w => w / nat_gcd m n) ha^ @ nat_div_mul_cancel_r a _ hg).
    revert hg ha hb. generalize (nat_gcd m n). intros d hg ha hb. destruct ha, hb.
    intro j. split.
    - intro r. apply (nat_coprime_divides_mul a b j c), (nat_divides_mul_cancel_r _ _ d hg).
      refine (transport (fun w => (_ | w)) _ (fst (h (j * (b * d))) (npow_mul g j _ @ r))).
      exact (nat_mul_assoc j b d @ ap (fun w => w * d) (nat_mul_comm j b)).
    - intros [k hk]. destruct hk. exact ((npow_mul g _ _)^ @ snd (h _) _).
  Qed.

  (** If [g] has order [d q] with [d > 0], then [gᵈ] has order [q]
      (Mathlib's [orderOf_pow_of_dvd]). *)
  Theorem isorderof_pow_divisor (g : A) (d q : nat) (hd : 0 < d) (h : IsOrderOf g (d * q))
    : IsOrderOf (pow g d) q.
  Proof.
    intro j. split.
    - intro r. apply (nat_divides_mul_cancel_r _ _ d hd).
      refine (transport (fun w => (w | _)) (nat_mul_comm d q) _).
      exact (fst (h (j * d)) (npow_mul g j d @ r)).
    - intros [k hk]. destruct hk. refine ((npow_mul g _ _)^ @ snd (h _) _).
      exists k. exact (ap (nat_mul k) (nat_mul_comm d q) @ nat_mul_assoc k q d).
  Qed.

  (** * 4. The order under excluded middle *)

  Context `{ExcludedMiddle}.

  Local Definition IsPositivePower (g : A) (n : nat) : Type := (0 < n) * (pow g n = e).

  Definition isorderof_exists (g : A) : {n : nat & IsOrderOf g n}.
  Proof.
    destruct (LEM (hexists (IsPositivePower g)) _) as [h | h].
    - pose (s := minimal_n (IsPositivePower g) (fun n => LEM _ _) h).
      exists s.1. apply (isorderof_minimal g s.1 (fst s.2) (snd s.2)). intros k lk qk.
      pose proof (minimal_n_is_minimal (IsPositivePower g) (fun n => LEM _ _) h) as mm.
      strip_truncations. exact (mm k (lk, qk)).
    - exists 0. apply (snd (isorderof_zero_iff g)). intros n l q. exact (h (tr (n; (l, q)))).
  Defined. (* data: the order is its first component *)

  (** Mathlib's [orderOf]: [0] when no positive power is the unit. *)
  Definition order_of (g : A) : nat := (isorderof_exists g).1.

  Lemma isorderof_order_of (g : A) : IsOrderOf g (order_of g).
  Proof. exact (isorderof_exists g).2. Qed.

  Theorem order_of_eq (g : A) (n : nat) (h : IsOrderOf g n) : order_of g = n.
  Proof. exact (isorderof_unique g _ _ (isorderof_order_of g) h). Qed.

  Theorem order_of_divides_iff (g : A) (j : nat) : (order_of g | j) <-> pow g j = e.
  Proof.
    split; [exact (snd (isorderof_order_of g j)) | exact (fst (isorderof_order_of g j))].
  Qed.

  Theorem pow_order_of (g : A) : pow g (order_of g) = e.
  Proof. exact (pow_isorderof g _ (isorderof_order_of g)). Qed.

  Theorem order_of_eq_zero_iff (g : A) : order_of g = 0 <-> (forall n, 0 < n -> pow g n <> e).
  Proof.
    split.
    - intro z. apply (fst (isorderof_zero_iff g)). rewrite <- z. exact (isorderof_order_of g).
    - intro h. exact (order_of_eq g 0 (snd (isorderof_zero_iff g) h)).
  Qed.

  Theorem order_of_unit : order_of e = 1.
  Proof. exact (order_of_eq e 1 isorderof_unit). Qed.

  (** Mathlib's [orderOf_pow']. *)
  Theorem order_of_pow (g : A) (n : nat) (hn : 0 < n)
    : order_of (pow g n) = order_of g / nat_gcd (order_of g) n.
  Proof. exact (order_of_eq _ _ (isorderof_pow g _ n (isorderof_order_of g) hn)). Qed.

End MonoidOrder.

Section FiniteGroup.
  Context `{Funext} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    `{Finite A}.

  (** * 5. Finite groups *)

  Theorem isorderof_elem_order (g : A) : IsOrderOf (op := op) (e := e) g (elem_order (inv := inv) g).
  Proof. intro j. exact (pow_unit_iff_divides g j). Qed.

  Theorem order_of_elem_order `{ExcludedMiddle} (g : A)
    : order_of (op := op) (e := e) g = elem_order (inv := inv) g.
  Proof. exact (order_of_eq g _ (isorderof_elem_order g)). Qed.

End FiniteGroup.

(** In the trivial monoid the unit has order [1], with or without
    excluded middle. *)
Example isorderof_tt : IsOrderOf (op := fun _ _ : Unit => tt) (e := tt) tt 1 := isorderof_unit.

Example order_of_tt `{ExcludedMiddle} : order_of (op := fun _ _ : Unit => tt) (e := tt) tt = 1
  := order_of_unit.
