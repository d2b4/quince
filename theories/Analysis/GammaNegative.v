(** [Γ] on the negative non-integers. A real [x] is regular when it is
    not [0, -1, -2, ...] ([gamma_regular]). Artin's (2.4) sets
    [Γ x = Γ (x + n) / (x (x + 1) ⋯ (x + n - 1))] for any [n] with
    [x + n > 0]; the value does not depend on [n] ([gamma_shift_indep]),
    and [gamma_all] takes [n = ⌈-x⌉ + 1]. Then [gamma_all] agrees with
    [Γ] on [(0, ∞)], satisfies [Γ (x + 1) = x Γ x] at every regular [x],
    and is the only function that does and is positive and log-convex
    on [(0, ∞)] with [Γ 1 = 1] ([gamma_all_unique]).
    [Analysis/RisingProduct] has the regular points and the rising
    product, and [Analysis/GaussFormulaAll] Gauss's formula at every
    regular [x].

    Original. The statements are E. Artin, The Gamma Function (transl.
    M. Butler, 1964): the definition (2.4), p. 12; Theorem 2.1, p. 14,
    on the whole of [Γ]'s domain, with the recurrence (1) assumed at
    every regular [x]. The proofs are Artin's: the recurrence carries
    [Analysis/BohrMollerup]'s uniqueness on [(0, ∞)] to the left.

    Contents:
    1. [Γ] by (2.4)
    2. The recurrence, and Theorem 2.1 on the whole domain

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle.
From HoTT.Spaces.Nat Require Import Core.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Rpower GammaReal BohrMollerup RisingProduct GammaChordBounds
  NatRound.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

Section GammaNegative.

  (** * 1. [Γ] by (2.4) *)

  (** [Γ (x + m) / (x (x + 1) ⋯ (x + m - 1))]. *)
  Definition gamma_shift `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (m : nat) : R := gamma_ext (x + INR m) / rising x m.

  Lemma gamma_shift_succ `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (h : gamma_regular x) (m : nat) (hm : 0 < x + INR m)
    : gamma_shift x (S m) = gamma_shift x m.
  Proof.
    unfold gamma_shift.
    assert (e : x + INR (S m) = (x + INR m) + 1) by (cbn [INR]; cring_paths).
    rewrite e, (gamma_ext_succ _ hm). cbn [rising].
    cfield_paths. split.
    - exact (rising_neq x h m).
    - exact (Rlt_neq _ hm).
  Qed.

  Lemma gamma_shift_add `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (h : gamma_regular x) (m d : nat) (hm : 0 < x + INR m)
    : gamma_shift x (d + m) = gamma_shift x m.
  Proof.
    induction d as [| d IH]; [reflexivity |].
    refine (gamma_shift_succ x h (d + m) _ @ IH).
    rewrite INR_add. pose proof (INR_nonneg d). linarith.
  Qed.

  Lemma gamma_shift_indep `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (h : gamma_regular x) (m m' : nat)
    (hm : 0 < x + INR m) (hm' : 0 < x + INR m')
    : gamma_shift x m = gamma_shift x m'.
  Proof.
    refine ((gamma_shift_add x h m m' hm)^ @ _ @ gamma_shift_add x h m' m hm').
    exact (ap (gamma_shift x) (nat_add_comm m' m)).
  Qed.

  (** The shift [⌈-x⌉ + 1], with [x + ⌈-x⌉ + 1 > 0]. *)
  Definition gamma_index `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : nat := S (ceil_nat (- x)).

  Lemma gamma_index_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : 0 < x + INR (gamma_index x).
  Proof.
    pose proof (ceil_nat_ge (- x)). unfold gamma_index. cbn [INR]. linarith.
  Qed.

  (** [Γ] on all of [R]: Artin's (2.4) at regular points; at
      [0, -1, -2, ...] its value means nothing. *)
  Definition gamma_all `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : R := gamma_shift x (gamma_index x).

  (** Artin's (2.4), for any shift [m] with [x + m > 0]. *)
  Theorem gamma_all_eq `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (h : gamma_regular x) (m : nat) (hm : 0 < x + INR m)
    : gamma_all x = gamma_ext (x + INR m) / rising x m.
  Proof. exact (gamma_shift_indep x h _ m (gamma_index_pos x) hm). Qed.

  Lemma gamma_all_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (hx : 0 < x) : gamma_all x = gamma x hx.
  Proof.
    refine (gamma_all_eq x (gamma_regular_pos x hx) 0 ltac:(cbn [INR]; linarith) @ _).
    cbn [rising INR]. rewrite Rplus_0_r, (gamma_ext_eq x hx).
    cfield_paths.
  Qed.

  (** [Γ (-1/2) = -2 Γ (1/2)]. *)
  Example gamma_all_example `{lem : ExcludedMiddle} `{ua : Univalence} (h : 0 < / 2)
    : gamma_all (- / 2) = - (1 + 1) * gamma (/ 2) h.
  Proof.
    refine (gamma_all_eq _ gamma_regular_example 1 _ @ _).
    - cbn [INR]. linarith.
    - cbn [rising INR].
      assert (e : - / 2 + (1 + 0) = / 2) by (cfield_paths; exact (Rlt_neq _ Rlt_0_2)).
      rewrite e, (gamma_ext_eq _ h). cfield_paths.
      split; [exact (Rlt_neq _ Rlt_0_2) |].
      apply Rlt_neq_neg. linarith.
  Qed.

  (** * 2. The recurrence, and Theorem 2.1 on the whole domain *)

  Theorem gamma_all_succ `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (h : gamma_regular x)
    : gamma_all (x + 1) = x * gamma_all x.
  Proof.
    set (m := gamma_index x).
    pose proof (gamma_index_pos x : 0 < x + INR m) as hm.
    rewrite (gamma_all_eq (x + 1) (gamma_regular_succ x h) m ltac:(linarith)).
    rewrite (gamma_all_eq x h (S m) ltac:(cbn [INR]; linarith)).
    rewrite (rising_shift x m).
    assert (e : x + INR (S m) = x + 1 + INR m) by (cbn [INR]; cring_paths).
    rewrite e. cfield_paths. split.
    - exact (rising_neq (x + 1) (gamma_regular_succ x h) m).
    - pose proof (gamma_regular_neq x h 0) as hx. cbn [INR] in hx. rewrite Rplus_0_r in hx.
      exact hx.
  Qed.

  (** Artin's Theorem 2.1: a function with the recurrence at every
      regular point, positive and log-convex on [(0, ∞)], with
      [f 1 = 1], is [Γ] at every regular point. *)
  Theorem gamma_all_unique `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (fpos : forall x, 0 < x -> 0 < f x)
    (fconv : forall x y lam : R, 0 < x -> 0 < y -> 0 ≤ lam -> lam ≤ 1 ->
       f (lam * x + (1 - lam) * y) ≤ Rpower (f x) lam * Rpower (f y) (1 - lam))
    (frec : forall x, gamma_regular x -> f (x + 1) = x * f x) (f1 : f 1 = 1)
    (x : R) (h : gamma_regular x)
    : f x = gamma_all x.
  Proof.
    set (m := gamma_index x).
    pose proof (gamma_index_pos x : 0 < x + INR m) as hm.
    rewrite (gamma_all_eq x h m hm).
    pose proof (recurrence_rising f frec x h m) as r.
    rewrite (bohr_mollerup f fpos fconv (fun y hy => frec y (gamma_regular_pos y hy)) f1 _ hm),
      <- (gamma_ext_eq _ hm) in r.
    rewrite r. cfield_paths. exact (rising_neq x h m).
  Qed.

End GammaNegative.
