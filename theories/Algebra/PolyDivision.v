(** Division by a monic polynomial. Let [G] be monic of degree [d]. A
    polynomial [T] with [T G] of degree below [d] is zero: if [T] has
    degree below [n + 1], the coefficient of [T G] at [n + d] is that of
    [T] at [n], which so vanishes, and [T] has degree below [n]. So
    quotient and remainder are unique: from [Q G + r = Q' G + r'] the
    product [(Q - Q') G = r' - r] has degree below [d]. They exist: for
    [F] of degree below [d + n + 1], subtracting [c x^n G], with [c]
    the coefficient of [F] at [d + n], gives degree below [d + n], and
    induction on [n] ends at degree below [d]. As every polynomial
    merely has a degree bound and division is unique, the quotient and
    remainder are defined for every polynomial.

    Original. Mathlib's [Polynomial.divByMonic], [Polynomial.modByMonic],
    [Polynomial.modByMonic_add_div], [Polynomial.degree_modByMonic_lt]
    and [Polynomial.div_modByMonic_unique] for the statement shapes.

    Contents:
    1. Multiples of a monic polynomial
    2. Uniqueness
    3. Existence

    Layer: Algebra.
    Dependencies: CRingNormal, CRingTactic, Module, PolyList,
    Polynomial, PolyRing, PolyDegree; Hierarchy Operations, Notations,
    Monoid, Ring, Power; HoTT Basics, Types, Truncations, Spaces.Nat,
    Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power.
From Quince.Algebra Require Import CRingNormal CRingTactic Module PolyList Polynomial PolyRing
  PolyDegree.

Local Open Scope hierarchy_scope.

Section PolyDivision.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Local Notation P := (poly (R := R)).

  Context (G : P) (d : nat) (hG : IsMonicDeg G d).

  (** * 1. Multiples of a monic polynomial *)

  Lemma pcoeff_npow_var (n j : nat) (F : P) : pcoeff (npow var n * F) (n + j) = pcoeff F j.
  Proof.
    induction n as [| n IH].
    - exact (ap (fun w => pcoeff w j) (monoid_unit_l F)).
    - refine (ap (fun w => pcoeff w (S n + j)) ((sg_assoc (op := mult) _ _ _)^ @ var_mult _) @ _).
      exact (pcoeff_shift _ _ @ IH).
  Qed.

  Lemma monic_mult_vanish (T : P) (h : deg_lt (T * G) d) : T = 0.
  Proof.
    refine (Trunc_rec _ (deg_bound T)). intros [n hn]. revert T h hn.
    induction n as [| n IH]; intros T h hn; [exact (deg_lt_zero_path T hn) |].
    apply IH; [exact h |]. intros [| k].
    - refine (ap (pcoeff T) (nat_add_zero_r n) @ (pcoeff_mult_monic T G n d hn hG)^ @ _).
      exact (ap (pcoeff (T * G)) (nat_add_comm n d) @ h n).
    - exact (ap (pcoeff T) (nat_add_succ_r n k) @ hn k).
  Qed.

  (** * 2. Uniqueness *)

  Theorem division_unique (Q Q' r r' : P) (e : Q * G + r = Q' * G + r') (hr : deg_lt r d)
    (hr' : deg_lt r' d) : prod (Q = Q') (r = r').
  Proof.
    assert (k : (Q - Q') * G = r' - r).
    { refine (_ @ ap (fun w => w - Q' * G - r) e @ _); cring_paths. }
    assert (z : Q - Q' = 0).
    { apply monic_mult_vanish. rewrite k. exact (deg_lt_plus _ _ d hr' (deg_lt_neg _ d hr)). }
    assert (s : Q = Q').
    { refine (_ @ ap (fun w => w + Q') z @ _); cring_paths. }
    refine (s, _). destruct s.
    refine (_ @ ap (fun w => w - Q * G) e @ _); cring_paths.
  Qed.

  Definition Division (F : P) : Type := {Q : P & {r : P & prod (F = Q * G + r) (deg_lt r d)}}.

  Global Instance ishprop_division (F : P) : IsHProp (Division F).
  Proof.
    apply hprop_allpath. intros [Q [r [e h]]] [Q' [r' [e' h']]].
    destruct (division_unique Q Q' r r' (e^ @ e') h h') as [p q]. destruct p, q.
    apply ap, ap. apply path_ishprop.
  Qed.

  (** * 3. Existence *)

  Definition div_step (F : P) (n : nat) : P := F - const (pcoeff F (d + n)) * (npow var n * G).

  Example div_step_zero (n : nat) : div_step 0 n = 0 - const 0 * (npow var n * G) := idpath.

  Lemma add_shuffle (n j : nat) : ((d + n) + j = n + (d + j))%nat.
  Proof. exact (ap (fun i => (i + j)%nat) (nat_add_comm d n) @ (nat_add_assoc n d j)^). Qed.

  Lemma deg_lt_div_step (F : P) (n : nat) (hF : deg_lt F (d + S n)) : deg_lt (div_step F n) (d + n).
  Proof.
    intro k. unfold div_step. rewrite pcoeff_plus, pcoeff_neg, const_mult, pcoeff_scalar.
    rewrite add_shuffle, pcoeff_npow_var, <- add_shuffle. destruct k as [| k].
    - rewrite nat_add_zero_r, (nat_add_zero_r d), (fst hG), (monoid_unit_r (op := mult)).
      exact (group_inv_r _).
    - rewrite (nat_add_succ_r d k), (snd hG k), ring_mult_0_r.
      refine (ap (fun w => w + - 0) (ap (pcoeff F) (nat_add_succ_r _ k
                @ (ap (fun i => (i + k)%nat) (nat_add_succ_r d n))^) @ hF k) @ _).
      exact (monoid_unit_l _ @ group_inv_unit (op := plus) (unit := 0)).
  Qed.

  Lemma division_bounded (n : nat) (F : P) (hF : deg_lt F (d + n)) : Division F.
  Proof.
    revert F hF. induction n as [| n IH]; intros F hF.
    - refine (0; F; (_, transport (deg_lt F) (nat_add_zero_r d) hF)). cring_paths.
    - destruct (IH (div_step F n) (deg_lt_div_step F n hF)) as [Q [r [e h]]].
      refine (Q + const (pcoeff F (d + n)) * npow var n; r; (_, h)).
      refine (_ @ ap (fun w => w + const (pcoeff F (d + n)) * (npow var n * G)) e @ _);
        unfold div_step; cring_paths.
  Defined.

  Theorem division (F : P) : Division F.
  Proof.
    refine (Trunc_rec _ (deg_bound F)). intros [n hn]. refine (division_bounded n F _).
    exact (transport (deg_lt F) (nat_add_comm n d) (deg_lt_mono F n d hn)).
  Defined.

  Definition pdiv (F : P) : P := (division F).1.

  Definition pmod (F : P) : P := (division F).2.1.

  Theorem pdiv_pmod (F : P) : F = pdiv F * G + pmod F.
  Proof. exact (fst (division F).2.2). Qed.

  Theorem deg_lt_pmod (F : P) : deg_lt (pmod F) d.
  Proof. exact (snd (division F).2.2). Qed.

End PolyDivision.

Example division_by_one `{Funext} {R : Type} `{IsCommutativeRing R} (F : poly (R := R))
  : Division (one : poly (R := R)) O F.
Proof.
  refine (F; (0 : poly); (_, _)); [| intro k; reflexivity].
  exact ((monoid_unit_r (op := mult) F)^ @ (monoid_unit_r (op := plus) _)^).
Defined.
