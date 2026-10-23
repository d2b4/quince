(** The powers of an element of prime order. In a group, the powers
    [cⁱ] of an element [c] form a subgroup when [cᵖ = e] for some [p > 0],
    and [cⁱ = c^(i mod p)]. When moreover [p] is prime and [c ≠ e], the
    powers [c⁰, …, c^(p-1)] are distinct: a repeat gives [cᵈ = e] for some
    [0 < d < p], and Bézout's identity [a d = 1 + b p] then gives [c = e].
    So the subgroup has exactly [p] elements.

    Original. The statement shapes are Mathlib's [Subgroup.zpowers],
    [orderOf_eq_prime] and [Nat.card_zpowers] (GroupTheory.OrderOfElement),
    with [cᵖ = e] and [c ≠ e] in place of [orderOf c = p]; nothing is
    copied.

    Contents:
    1. The powers of an element
    2. Powers modulo [p]
    3. [p] distinct powers

    Layer: Algebra.
    Dependencies: Subgroup; Hierarchy Operations,
    Notations, Monoid, Group, Power, AlgebraStructures; HoTT Basics, Types,
    Truncations, Universes.HSet, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet Spaces.Nat.Core
  Spaces.Finite.FinNat Spaces.Finite.Finite.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Power AlgebraStructures.
From Quince.Algebra Require Import Subgroup.

Local Open Scope nat_scope.

Section PrimeCyclic.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Local Notation pow := (@npow A op e).

  (** * 1. The powers of an element *)

  Definition powers (c x : A) : Type := merely {i : nat & pow c i = x}.

  Example powers_unit (c : A) : powers c e := tr (0; idpath).

  Context (m : nat) (c : A) (cp : pow c (S m) = e).
  Local Notation p := (S m).

  Lemma pow_mul_p (q : nat) : pow c (q * p) = e.
  Proof. exact (npow_mul c q p @ ap (fun y => pow y q) cp @ npow_one_l q). Qed.

  Global Instance issubgroup_powers : IsSubgroup op e inv (powers c).
  Proof.
    srefine (Build_IsSubgroup A op e inv (powers c) _ (powers_unit c) _ _).
    - intros x y rx ry. strip_truncations. destruct rx as [i hi], ry as [j hj].
      exact (tr (i + j; npow_add c i j @ ap011 op hi hj)).
    - intros x rx. strip_truncations. destruct rx as [i hi]. apply tr.
      exists (i * m). refine (group_inv_unique _ _ _ @ ap inv hi).
      refine ((npow_add c i (i * m))^ @ _). refine (_ @ pow_mul_p i).
      apply ap. refine (_ @ (nat_mul_succ_r i m)^). exact (nat_add_comm _ _).
  Qed.

  (** * 2. Powers modulo [p] *)

  Lemma pow_mod (i : nat) : pow c i = pow c (i mod p).
  Proof.
    refine (ap (pow c) (nat_div_mod_spec i p) @ npow_add c _ _ @ _).
    refine (ap (fun y => op y _) (ap (pow c) (nat_mul_comm p (i / p)) @ pow_mul_p (i / p)) @ _).
    exact (monoid_unit_l _).
  Qed.

  (** * 3. [p] distinct powers *)

  Context (hp : IsPrime p) (ne : c <> e).

  (** No power [cᵈ] with [0 < d < p] is [e]. *)
  Lemma pow_period (d : nat) (l0 : 0 < d) (l1 : d < p) (q : pow c d = e) : Empty.
  Proof.
    apply ne.
    assert (g : nat_gcd d p = 1).
    { refine (nat_gcd_comm _ _ @ snd (nat_coprime_iff_not_divides (p; hp) d) _).
      intro x. exact (lt_irrefl _ (lt_lt_leq_trans l1 (leq_divides _ _ l0 x))). }
    destruct (nat_bezout_pos_l d p l0) as [a [b r]]. rewrite g in r.
    refine ((monoid_unit_r c)^ @ ap (op c) (pow_mul_p b)^ @ _).
    refine (ap (pow c) r^ @ _).
    exact (npow_mul c a d @ ap (fun y => pow y a) q @ npow_one_l a).
  Qed.

  Definition power_of (i : FinNat p) : subgroup_carrier (powers c) := (pow c i.1; tr (i.1; idpath)).

  Example power_of_zero : (power_of (zero_finnat m)).1 = e := idpath.

  Lemma power_of_inj_lt (i j : FinNat p) (l : i.1 < j.1) (q : pow c i.1 = pow c j.1) : Empty.
  Proof.
    srapply (pow_period (j.1 - i.1)).
    - exact (equiv_lt_lt_sub _ _ l).
    - exact (lt_leq_lt_trans (leq_sub_l _ _) j.2).
    - apply (group_cancel_l (pow c i.1)). refine (_ @ (monoid_unit_r _)^).
      refine ((npow_add c _ _)^ @ _ @ q^). apply ap.
      exact (nat_add_comm _ _ @ nat_add_sub_l_cancel (leq_succ_l l)).
  Qed.

  Lemma power_of_inj (i j : FinNat p) (q : power_of i = power_of j) : i = j.
  Proof.
    pose proof (ap pr1 q) as q'. cbn in q'.
    destruct (nat_trichotomy i.1 j.1) as [[l|r]|g].
    - exact (Empty_rec (power_of_inj_lt i j l q')).
    - exact (path_sigma_hprop _ _ r).
    - exact (Empty_rec (power_of_inj_lt j i g q'^)).
  Qed.

  Theorem isequiv_power_of : IsEquiv power_of.
  Proof.
    apply isequiv_surj_emb.
    - apply BuildIsSurjection. intros [x r]. strip_truncations. destruct r as [i hi].
      apply tr. exists (i mod p; nat_mod_lt_r i p _).
      apply path_sigma_hprop. exact ((pow_mod i)^ @ hi).
    - apply isembedding_isinj_hset. exact power_of_inj.
  Qed.

  Definition equiv_power_of : FinNat p <~> subgroup_carrier (powers c)
    := Build_Equiv _ _ power_of isequiv_power_of.

  Local Instance finite_finnat_p : Finite (FinNat p) := finite_equiv' _ (equiv_fin_finnat p) _.

  Global Instance finite_powers : Finite (subgroup_carrier (powers c))
    := finite_equiv' _ equiv_power_of _.

  Theorem fcard_powers : fcard (subgroup_carrier (powers c)) = p.
  Proof.
    exact ((fcard_equiv' equiv_power_of)^ @ (fcard_equiv' (equiv_fin_finnat p))^).
  Qed.
End PrimeCyclic.

(** In [Bool] under [xorb], the powers of [true] are both points. *)
Example powers_xorb_true : powers (op := xorb) (e := false) true false := tr (2; idpath).
