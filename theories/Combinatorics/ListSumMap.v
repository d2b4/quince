(** Sums of mapped lists: extensionality under membership; in a
    commutative monoid the sum of a pointwise sum and of zeros; under a
    semiring the sum of a scalar multiple and of a constant map, and the
    exchange of two sums; under a ring the sum of
    a negation and of a pointwise difference; and under an ordered ring
    the order laws: a sum is monotone in the terms on the list,
    non-negative when they are, at least each listed term when they are
    non-negative, and at most the length times a bound of the terms.

    Original. The statement shapes are Mathlib's [List.sum_map_add],
    [List.sum_map_mul_left], [List.sum_replicate] (with
    [List.map_const']), [Finset.sum_comm], [List.sum_le_sum],
    [List.sum_nonneg], [List.single_le_sum] and
    [List.sum_le_length_nsmul]; the ring statements are their analogues
    for negation and difference.

    Contents:
    1. Extensionality
    2. Sums in a commutative monoid
    3. Sums under a semiring
    4. Sums under a ring
    5. Sums under an ordered ring

    Layer: Combinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import List Operations Notations
  Orders Monoid Group Ring OrderedRing.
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

(** * 2. Sums in a commutative monoid *)

Section CommutativeMonoid.

  Context {A : Type} `{Plus A, Zero A} `{!IsCommutativeMonoid (A := A) plus zero} {X : Type}.

  Lemma list_sum_map_plus (f g : X -> A) (l : list X)
    : list_sum (list_map (fun x => f x + g x) l)
      = list_sum (list_map f l) + list_sum (list_map g l).
  Proof.
    induction l as [| x l IH]; [exact (monoid_unit_l 0)^ |].
    exact (ap (plus (f x + g x)) IH @ commonoid_interchange (f x) (g x) _ _).
  Qed.

  Lemma list_sum_map_zero (l : list X) : list_sum (list_map (fun _ => 0 : A) l) = 0.
  Proof.
    induction l as [| x l IH]; [reflexivity |].
    exact (ap (plus 0) IH @ monoid_unit_l 0).
  Qed.

End CommutativeMonoid.

(** * 3. Sums under a semiring *)

Section SemiRing.

  Context {A : Type} `{IsSemiRing A} {X : Type}.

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

(** Two sums over lists exchanged, Mathlib's [Finset.sum_comm] for lists. *)
Lemma list_sum_map_swap {A : Type} `{IsSemiRing A} {X Y : Type}
  (c : X -> Y -> A) (l : list X) (m : list Y)
  : list_sum (list_map (fun x => list_sum (list_map (c x) m)) l)
    = list_sum (list_map (fun y => list_sum (list_map (fun x => c x y) l)) m).
Proof.
  induction l as [| x l IH].
  - exact (list_sum_map_zero m)^.
  - exact (ap (plus _) IH @ (list_sum_map_plus (c x) _ m)^).
Qed.

(** * 4. Sums under a ring *)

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
    refine (list_sum_map_plus (A := A) f (fun x => - g x) l @ _).
    exact (ap (plus _) (list_sum_map_neg g l)).
  Qed.

End Ring.

(** * 5. Sums under an ordered ring *)

Section OrderedRing.

  Context {A : Type} `{IsOrderedRing A} {X : Type}.

  (** A sum is monotone in the terms on the list. *)
  Lemma list_sum_map_le (f g : X -> A) (l : list X)
    (h : forall x, InList x l -> f x ≤ g x)
    : list_sum (list_map f l) ≤ list_sum (list_map g l).
  Proof.
    induction l as [| x l IH]; [reflexivity |].
    exact (ordered_ring_plus_le _ _ _ _ (h x (inl idpath)) (IH (fun y i => h y (inr i)))).
  Qed.

  Lemma list_sum_map_nonneg (f : X -> A) (l : list X)
    (h : forall x, InList x l -> 0 ≤ f x)
    : 0 ≤ list_sum (list_map f l).
  Proof.
    induction l as [| x l IH]; [reflexivity |].
    exact (ordered_ring_plus_nonneg _ _ (h x (inl idpath)) (IH (fun y i => h y (inr i)))).
  Qed.

  (** A listed term of a sum non-negative on the list is at most the sum. *)
  Lemma list_sum_map_inlist_le (f : X -> A) (l : list X)
    (h : forall x, InList x l -> 0 ≤ f x) (x : X) (i : InList x l)
    : f x ≤ list_sum (list_map f l).
  Proof.
    induction l as [| y l IH]; [destruct i |].
    destruct i as [e | i].
    - destruct e.
      refine (transport (fun w => w ≤ _) (monoid_unit_r _) _).
      exact (ordered_ring_plus_le_l _ _ _
               (list_sum_map_nonneg f l (fun z j => h z (inr j)))).
    - refine (transport (fun w => w ≤ _) (monoid_unit_l (f x)) _).
      exact (ordered_ring_plus_le _ _ _ _ (h y (inl idpath)) (IH (fun z j => h z (inr j)) i)).
  Qed.

  Lemma list_sum_map_le_const (f : X -> A) (c : A) (l : list X)
    (h : forall x, InList x l -> f x ≤ c)
    : list_sum (list_map f l) ≤ of_nat (length l) * c.
  Proof.
    exact (transport (fun w => _ ≤ w) (@list_sum_map_const A _ _ _ _ issemiring_isring X c l)
             (list_sum_map_le f _ l h)).
  Qed.

End OrderedRing.
