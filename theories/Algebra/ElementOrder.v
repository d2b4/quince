(** The order of an element of a finite group. In any monoid,
    [gⁱ = g^(i mod n)] when [gⁿ = e]. Of the [N + 1] powers
    [g⁰, …, gᴺ] of an element of a group with [N] elements two agree, so
    some positive power of [g] is [e]; the least one is the order of
    [g], found by bounded search since the group's paths are decidable.
    A power [gʲ] is [e] exactly when the order divides [j] (divide [j]
    by the order: the remainder is a smaller power that is [e], so it is
    [0]), and a number with that property is the order. So for [d]
    dividing the order [d q], the power [gᵈ] has order [q]. The powers
    below the order are distinct, so an element whose powers below its
    order are every element has order the size of the group.

    Original. The statements are Mathlib's [orderOf],
    [pow_orderOf_eq_one], [orderOf_pos], [orderOf_dvd_iff_pow_eq_one]
    and [orderOf_pow_of_dvd] (GroupTheory.OrderOfElement); nothing is
    copied.

    Contents:
    1. Powers modulo a period
    2. A positive power is the unit
    3. The order
    4. Powers equal to the unit
    5. The order of a power
    6. Generators

    Layer: Algebra.
    Dependencies: PairSums; Combinatorics BoundedSearch, FinInjective,
    FiniteTypes; Hierarchy Operations, Notations, Monoid, Group, Power,
    FinNat, FinSets; HoTT Basics, Types, Truncations, Universes.HSet,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet
  Spaces.Nat.Core.
From Quince.Combinatorics Require Import FiniteTypes NatDivision.
From Quince.Hierarchy Require Import FinSets FinNat Operations Notations
  Monoid Group Power.
From Quince.Combinatorics Require Import BoundedSearch FinInjective.
From Quince.Algebra Require Import PairSums.

Local Open Scope nat_scope.

Section PowerMod.
  Context {A : Type} {op : A -> A -> A} {e : A} `{!IsMonoid op e}.

  Local Notation pow := (@npow A op e).

  (** * 1. Powers modulo a period *)

  (** [gⁱ = g^(i mod n)] when [gⁿ = e]; a monoid suffices. *)
  Lemma pow_mod_period (g : A) (n i : nat) (p : pow g n = e) : pow g i = pow g (i mod n).
  Proof.
    refine (ap (pow g) (nat_div_mod_spec i n) @ npow_add g _ _ @ _).
    refine (ap (fun y => op y _) (ap (pow g) (nat_mul_comm n (i / n)) @ npow_mul g _ _) @ _).
    refine (ap (fun y => op (pow y (i / n)) _) p @ _).
    exact (ap (fun y => op y _) (npow_one_l _) @ monoid_unit_l _).
  Qed.

  Example pow_mod_period_unit (n i : nat) : pow e i = pow e (i mod n)
    := pow_mod_period e n i (npow_one_l n).

End PowerMod.

Section ElementOrder.
  Context `{Funext} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    `{Finite A}.

  Local Notation pow := (@npow A op e).

  (** * 2. A positive power is the unit *)

  (** [n] is a period of [g]: positive, with [gⁿ = e]. *)
  Definition IsPeriod (g : A) (n : nat) : Type := (0 < n) * (pow g n = e).

  Example isperiod_unit : IsPeriod e 1 := (_, monoid_unit_r e).

  Global Instance ishprop_isperiod (g : A) (n : nat) : IsHProp (IsPeriod g n) := _.

  Global Instance decidable_isperiod (g : A) (n : nat) : Decidable (IsPeriod g n) := _.

  (** If [gⁱ = g^(i + j)] then [gʲ = e]. *)
  Lemma pow_cancel_l (g : A) (i j : nat) (q : pow g i = pow g (i + j)) : pow g j = e.
  Proof.
    apply (group_cancel_l (pow g i)). refine (_ @ (monoid_unit_r _)^).
    exact ((npow_add g i j)^ @ q^).
  Qed.

  Lemma period_exists (g : A) : hexists (IsPeriod g).
  Proof.
    pose proof (merely_equiv_fin A) as m. strip_truncations. rename m into f.
    set (h := fun i : Fin (S (fcard A)) => f (pow g (fin_to_nat i))).
    destruct (fin_injective_dec h) as [inj | [x [y [q nxy]]]].
    - apply Empty_rec. refine (lt_irrefl (fcard A) (leq_inj_finite h _)).
      apply isembedding_isinj_hset. exact inj.
    - pose proof (equiv_inj f q) as q'.
      destruct (nat_trichotomy (fin_to_nat x) (fin_to_nat y)) as [[l | r] | l].
      + refine (tr (fin_to_nat y - fin_to_nat x; (equiv_lt_lt_sub _ _ l, _))).
        apply (pow_cancel_l g (fin_to_nat x)). refine (q' @ ap (pow g) _).
        exact (nat_add_sub_r_cancel (leq_succ_l l))^.
      + destruct (nxy (fin_to_nat_inj x y r)).
      + refine (tr (fin_to_nat x - fin_to_nat y; (equiv_lt_lt_sub _ _ l, _))).
        apply (pow_cancel_l g (fin_to_nat y)). refine (q'^ @ ap (pow g) _).
        exact (nat_add_sub_r_cancel (leq_succ_l l))^.
  Qed.

  (** * 3. The order *)

  Definition elem_order (g : A) : nat := (minimal_n (IsPeriod g) _ (period_exists g)).1.

  Lemma isperiod_elem_order (g : A) : IsPeriod g (elem_order g).
  Proof. exact (minimal_n (IsPeriod g) _ (period_exists g)).2. Qed.

  Lemma elem_order_pos (g : A) : 0 < elem_order g.
  Proof. exact (fst (isperiod_elem_order g)). Qed.

  Lemma pow_elem_order (g : A) : pow g (elem_order g) = e.
  Proof. exact (snd (isperiod_elem_order g)). Qed.

  Lemma elem_order_minimal (g : A) (n : nat) (p : IsPeriod g n) : elem_order g <= n.
  Proof.
    pose proof (minimal_n_is_minimal (IsPeriod g) _ (period_exists g)) as m.
    strip_truncations. exact (m n p).
  Qed.

  (** * 4. Powers equal to the unit *)

  Theorem pow_unit_iff_divides (g : A) (j : nat) : pow g j = e <-> (elem_order g | j).
  Proof.
    split.
    - intro q. apply (fst (nat_mod_iff_divides _ _)).
      pose proof (elem_order_pos g) as l0.
      pose proof (pow_mod_period g _ j (pow_elem_order g)) as pm.
      pose proof (nat_mod_lt_r j _ l0) as lt.
      destruct (j mod elem_order g) as [| r]. 1: reflexivity.
      apply Empty_rec.
      refine (lt_irrefl _ (lt_leq_lt_trans (elem_order_minimal g (S r) (_, pm^ @ q)) lt)).
    - intros [k hk]. destruct hk.
      exact (npow_mul g k _ @ ap (fun y => pow y k) (pow_elem_order g) @ npow_one_l k).
  Qed.

  (** A period dividing every period is the order. *)
  Theorem elem_order_unique (g : A) (n : nat) (p : pow g n = e)
    (h : forall j, pow g j = e -> (n | j)) : elem_order g = n.
  Proof.
    apply nat_divides_antisym.
    - exact (fst (pow_unit_iff_divides g n) p).
    - exact (h _ (pow_elem_order g)).
  Qed.

  (** * 5. The order of a power *)

  Theorem elem_order_pow (g : A) (d q : nat) (hq : elem_order g = d * q) : elem_order (pow g d) = q.
  Proof.
    apply elem_order_unique.
    - refine ((npow_mul g q d)^ @ ap (pow g) (nat_mul_comm q d @ hq^) @ pow_elem_order g).
    - intros j r.
      pose proof (fst (pow_unit_iff_divides g (j * d)) (npow_mul g j d @ r)) as [k hk].
      exists k. pose proof (elem_order_pos g) as l. rewrite hq in l, hk.
      destruct d as [| d]. 1: destruct (lt_irrefl _ l).
      apply (isinj_nat_mul_r (S d) _). refine (_ @ hk).
      exact ((nat_mul_assoc _ _ _)^ @ ap (nat_mul k) (nat_mul_comm _ _)).
  Qed.

  (** * 6. Generators *)

  (** The powers [gⁱ] with [i] below the order are distinct. *)
  Lemma pow_lt_order_inj (g : A) (i j : nat) (l : i < j) (lj : j < elem_order g)
    (q : pow g i = pow g j) : Empty.
  Proof.
    refine (lt_irrefl _ (lt_leq_lt_trans (elem_order_minimal g (j - i) (equiv_lt_lt_sub _ _ l, _))
                           (lt_leq_lt_trans (leq_sub_l j i) lj))).
    apply (pow_cancel_l g i). exact (q @ ap (pow g) (nat_add_sub_r_cancel (leq_succ_l l))^).
  Qed.

  Local Instance finite_finnat (n : nat) : Finite (FinNat n)
    := finite_equiv' _ (equiv_fin_finnat n) _.

  (** If every element is a power [gⁱ] with [i] below the order of [g],
      the order is the number of elements. *)
  Theorem elem_order_generator (g : A)
    (h : forall y, {i : nat & ((i < elem_order g) * (pow g i = y))%type}) : elem_order g = fcard A.
  Proof.
    pose (f := fun i : FinNat (elem_order g) => pow g i.1).
    assert (c : fcard (FinNat (elem_order g)) = elem_order g)
      by exact (fcard_equiv' (equiv_fin_finnat _))^.
    apply leq_antisym; rewrite <- c.
    - apply (leq_inj_finite f), isembedding_isinj_hset. intros [i li] [j lj] q.
      apply path_sigma_hprop. destruct (nat_trichotomy i j) as [[l | r] | l]; [| exact r |].
      + destruct (pow_lt_order_inj g i j l lj q).
      + destruct (pow_lt_order_inj g j i l li q^).
    - apply (geq_surj_finite f), BuildIsSurjection. intro y.
      exact (tr ((( h y).1; fst (h y).2); snd (h y).2)).
  Qed.

End ElementOrder.

(** In the trivial group the unit has order [1]. *)
Example elem_order_unit `{Funext}
  : elem_order (op := fun _ _ : Unit => tt) (e := tt) (inv := fun _ => tt) tt = 1.
Proof. apply elem_order_unique; [reflexivity | intros j _; exact (nat_divides_one_l j)]. Qed.
