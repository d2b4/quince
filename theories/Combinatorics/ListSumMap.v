(** Sums of mapped lists: extensionality under membership, and under a
    semiring the sum of a pointwise sum, of a scalar multiple and of a
    constant map, and under a ring the sum of a negation and of a
    pointwise difference.

    Original. The statement shapes are Mathlib's [List.sum_map_add],
    [List.sum_map_mul_left] and [List.sum_const]; the ring
    statements are their analogues for negation and difference.

    Contents:
    1. Extensionality
    2. Sums under a semiring
    3. Sums under a ring

    Layer: Combinatorics.
    Dependencies: Combinatorics ListSum; Hierarchy Operations,
    Notations, Monoid, Ring, OrderedRing, RangeSum; HoTT Basics, Types,
    Spaces.Nat, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring OrderedRing RangeSum.
From Quince.Combinatorics Require Import ListSum.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Extensionality *)

Lemma list_sum_map_ext {X A : Type} `{Plus A, Zero A} (f g : X -> A) (l : list X)
  (h : forall x, InList x l -> f x = g x)
  : list_sum (list_map f l) = list_sum (list_map g l).
Proof.
  induction l as [| x l IH]; [reflexivity |].
  exact (ap011 plus (h x (inl idpath)) (IH (fun y i => h y (inr i)))).
Qed.

(** * 2. Sums under a semiring *)

Section SemiRing.

  Context {A : Type} `{IsSemiRing A} {X : Type}.

  Lemma list_sum_map_plus (f g : X -> A) (l : list X)
    : list_sum (list_map (fun x => f x + g x) l)
      = list_sum (list_map f l) + list_sum (list_map g l).
  Proof.
    induction l as [| x l IH]; [exact (monoid_unit_l 0)^ |].
    exact (ap (plus (f x + g x)) IH @ commonoid_interchange (f x) (g x) _ _).
  Qed.

  Lemma list_sum_map_mult_l (c : A) (f : X -> A) (l : list X)
    : list_sum (list_map (fun x => c * f x) l) = c * list_sum (list_map f l).
  Proof.
    induction l as [| x l IH]; [exact (semiring_absorb_r c)^ |].
    exact (ap (plus (c * f x)) IH @ (semiring_distr_l c _ _)^).
  Qed.

  Lemma list_sum_map_mult_r (c : A) (f : X -> A) (l : list X)
    : list_sum (list_map (fun x => f x * c) l) = list_sum (list_map f l) * c.
  Proof.
    induction l as [| x l IH]; [exact (semiring_absorb_l c)^ |].
    exact (ap (plus (f x * c)) IH @ (semiring_distr_r _ _ c)^).
  Qed.

  Lemma list_sum_map_const (c : A) (l : list X)
    : list_sum (list_map (fun _ => c) l) = of_nat (length l) * c.
  Proof.
    induction l as [| x l IH]; [exact (semiring_absorb_l c)^ |].
    refine (ap (plus c) IH @ _). refine (_ @ (semiring_distr_r one _ c)^).
    exact (ap (fun w => w + of_nat (length l) * c) (monoid_unit_l c)^).
  Qed.

End SemiRing.

(** * 3. Sums under a ring *)

Section Ring.

  Context {A : Type} `{IsRing A} {X : Type}.

  Lemma list_sum_map_neg (g : X -> A) (l : list X)
    : list_sum (list_map (fun x => - g x) l) = - list_sum (list_map g l).
  Proof.
    induction l as [| x l IH]; [exact group_inv_unit^ |].
    refine (ap (plus (- g x)) IH @ (group_inv_op _ _)^ @ ap neg _).
    exact (abgroup_comm _ _).
  Qed.

  Lemma list_sum_map_minus (f g : X -> A) (l : list X)
    : list_sum (list_map (fun x => f x - g x) l)
      = list_sum (list_map f l) - list_sum (list_map g l).
  Proof.
    refine (@list_sum_map_plus A _ _ _ _ issemiring_isring X f (fun x => - g x) l @ _).
    exact (ap (plus _) (list_sum_map_neg g l)).
  Qed.

End Ring.

