(** Finite sums and products over a range of naturals: [fold_range op
    unit f n] is [f 0] through [f (n - 1)] folded through a binary
    operation, [sum_range] and [prod_range] its instances at [plus],
    [zero] and [mult], [one]. The laws are Mathlib's Finset big
    operators read at [Finset.range n]; of them only the recursion,
    shifting the index and splitting after the first terms are its
    range lemmas ([Finset.prod_range_succ], [prod_range_succ'],
    [prod_range_add] and their additive forms), the rest its general
    Finset laws at a range. They are: extension, maps preserving the operation,
    the unit, shifting the index,
    pointwise operations under a commutative monoid; distributivity,
    splitting after the first terms, sums that stop at a vanishing tail,
    the constant sum and negation under the semiring and ring classes,
    and subtracting a constant from each term; non-negativity, the vanishing
    terms of a zero sum of non-negative terms, monotonicity and
    growth with the length under an ordered ring. Sums over
    lists and finite types are Combinatorics/ListSum.v.

    Original. Statement shapes from Mathlib Algebra.BigOperators (the
    range form) and Rocq Stdlib Reals.PartSum; nothing is copied.

    Contents:
    1. [fold_range], [sum_range], [prod_range]
    2. Laws under the monoid classes
    3. Laws under the semiring and ring classes
    4. Laws under an ordered ring
    5. Examples on the two-element ring

    Layer: Hierarchy.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Group Ring OrderedRing.
Local Open Scope hierarchy_scope.

(** * 1. Folding a range *)

Fixpoint fold_range {A : Type} (op : A -> A -> A) (unit : A) (f : nat -> A) (n : nat) : A :=
  match n with
  | O => unit
  | S n => op (fold_range op unit f n) (f n)
  end.

(** [f 0 + ... + f (n - 1)] and [f 0 * ... * f (n - 1)]. *)
Definition sum_range {A : Type} `{Plus A, Zero A} : (nat -> A) -> nat -> A
  := fold_range plus zero.

Definition prod_range {A : Type} `{Mult A, One A} : (nat -> A) -> nat -> A
  := fold_range mult one.

Definition fold_range_succ {A : Type} (op : A -> A -> A) (unit : A) (f : nat -> A) (n : nat)
  : fold_range op unit f (S n) = op (fold_range op unit f n) (f n)
  := idpath.

(** Functions equal below [n] fold equally. *)
Lemma fold_range_ext {A : Type} (op : A -> A -> A) (unit : A) (f g : nat -> A) (n : nat)
  (h : forall i, (i < n)%nat -> f i = g i)
  : fold_range op unit f n = fold_range op unit g n.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - exact (ap011 op (IH (fun i p => h i (leq_succ_r p))) (h n (leq_refl _))).
Qed.

(** The last two laws named for [sum_range]: [rewrite] does not see
    through [sum_range] to [fold_range]. *)
Definition sum_range_succ {A : Type} `{Plus A, Zero A} (f : nat -> A) (n : nat)
  : sum_range f (S n) = sum_range f n + f n
  := idpath.

Definition sum_range_ext {A : Type} `{Plus A, Zero A} (f g : nat -> A) (n : nat)
  (h : forall i, (i < n)%nat -> f i = g i)
  : sum_range f n = sum_range g n
  := fold_range_ext plus zero f g n h.

(** A map carrying [unit] to [unit'] and [op] to [op'] carries a fold
    to the fold of its images, as Mathlib's [map_sum] and [map_prod]. *)
Lemma fold_range_hom {A B : Type} (op : A -> A -> A) (unit : A) (op' : B -> B -> B) (unit' : B)
  (g : A -> B) (hunit : g unit = unit') (hop : forall x y, g (op x y) = op' (g x) (g y))
  (f : nat -> A) (n : nat)
  : g (fold_range op unit f n) = fold_range op' unit' (fun i => g (f i)) n.
Proof.
  induction n as [| n IH].
  - exact hunit.
  - exact (hop _ _ @ ap (fun w => op' w (g (f n))) IH).
Qed.

(** * 2. Laws under the monoid classes *)

Section FoldMonoid.

  Context {A : Type} {op : A -> A -> A} {unit : A} `{!IsMonoid op unit}.

  Lemma fold_range_unit (n : nat) : fold_range op unit (fun _ => unit) n = unit.
  Proof.
    induction n as [| n IH].
    - reflexivity.
    - exact (ap (fun w => op w unit) IH @ monoid_unit_l unit).
  Qed.

  (** Peeling the first term instead of the last. *)
  Lemma fold_range_shift (f : nat -> A) (n : nat)
    : fold_range op unit f (S n) = op (f O) (fold_range op unit (fun i => f (S i)) n).
  Proof.
    induction n as [| n IH].
    - exact (monoid_unit_l (f O) @ (monoid_unit_r (f O))^).
    - exact (ap (fun w => op w (f (S n))) IH @ (sg_assoc (f O) _ _)^).
  Qed.

  (** Splitting a range after its first [n] terms. *)
  Lemma fold_range_add (f : nat -> A) (n d : nat)
    : fold_range op unit f (n + d)%nat
      = op (fold_range op unit f n) (fold_range op unit (fun i => f (n + i)%nat) d).
  Proof.
    induction d as [| d IH].
    - exact (ap (fold_range op unit f) (nat_add_zero_r n) @ (monoid_unit_r _)^).
    - refine (ap (fold_range op unit f) (nat_add_succ_r n d) @ _).
      exact (ap (fun w => op w (f (n + d)%nat)) IH @ (sg_assoc _ _ _)^).
  Qed.

End FoldMonoid.

Section FoldCommutativeMonoid.

  Context {A : Type} {op : A -> A -> A} {unit : A} `{!IsCommutativeMonoid op unit}.

  Lemma fold_range_op (f g : nat -> A) (n : nat)
    : fold_range op unit (fun i => op (f i) (g i)) n
      = op (fold_range op unit f n) (fold_range op unit g n).
  Proof.
    induction n as [| n IH].
    - exact (monoid_unit_l unit)^.
    - exact (ap (fun w => op w (op (f n) (g n))) IH @ commonoid_interchange _ _ _ _).
  Qed.

  (** Two range folds exchange. *)
  Lemma fold_range_swap (f : nat -> nat -> A) (n m : nat)
    : fold_range op unit (fun i => fold_range op unit (fun j => f i j) m) n
      = fold_range op unit (fun j => fold_range op unit (fun i => f i j) n) m.
  Proof.
    induction n as [| n IH].
    - exact (fold_range_unit m)^.
    - exact (ap (fun w => op w _) IH @ (fold_range_op _ _ m)^).
  Qed.

End FoldCommutativeMonoid.

(** * 3. Laws under the semiring and ring classes *)

Section SumSemiRing.

  Context {A : Type} `{IsSemiRing A}.

  Lemma sum_range_mult_l (c : A) (f : nat -> A) (n : nat)
    : c * sum_range f n = sum_range (fun i => c * f i) n.
  Proof.
    induction n as [| n IH].
    - exact (semiring_absorb_r c).
    - exact (semiring_distr_l c _ _ @ ap (fun w => w + c * f n) IH).
  Qed.

  Lemma sum_range_mult_r (c : A) (f : nat -> A) (n : nat)
    : sum_range f n * c = sum_range (fun i => f i * c) n.
  Proof.
    induction n as [| n IH].
    - exact (semiring_absorb_l c).
    - exact (semiring_distr_r _ _ c @ ap (fun w => w + f n * c) IH).
  Qed.

  Lemma sum_range_const (c : A) (n : nat) : sum_range (fun _ => c) n = of_nat n * c.
  Proof.
    induction n as [| n IH].
    - exact (semiring_absorb_l c)^.
    - refine (ap (fun w => w + c) IH @ _ @ (semiring_distr_r one (of_nat n) c)^).
      exact (commonoid_comm (of_nat n * c) c
               @ ap (fun w => w + of_nat n * c) (monoid_unit_l (op := mult) (unit := one) c)^).
  Qed.

  Lemma sum_range_add (f : nat -> A) (n d : nat)
    : sum_range f (n + d)%nat = sum_range f n + sum_range (fun i => f (n + i)%nat) d.
  Proof. exact (fold_range_add f n d). Qed.

  Lemma sum_range_plus (f g : nat -> A) (n : nat)
    : sum_range (fun i => f i + g i) n = sum_range f n + sum_range g n.
  Proof. exact (fold_range_op f g n). Qed.

  (** A sum whose terms vanish from [k] on stops at [k]. *)
  Lemma sum_range_stop (f : nat -> A) (k n : nat) (hk : (k <= n)%nat)
    (h : forall j, (k <= j)%nat -> (j < n)%nat -> f j = 0)
    : sum_range f n = sum_range f k.
  Proof.
    induction hk as [| n hk IH].
    - reflexivity.
    - exact (ap011 plus (IH (fun j h1 h2 => h j h1 (leq_succ_r h2))) (h n hk (leq_refl _))
               @ monoid_unit_r _).
  Qed.

  Lemma sum_range_zeros (f : nat -> A) (n : nat) (h : forall j, (j < n)%nat -> f j = 0)
    : sum_range f n = 0.
  Proof. exact (sum_range_stop f 0 n (leq_zero_l n) (fun j _ hj => h j hj)). Qed.

  (** Peeling the first term. *)
  Lemma sum_range_shift (f : nat -> A) (n : nat)
    : sum_range f (S n) = f O + sum_range (fun i => f (S i)) n.
  Proof. exact (fold_range_shift f n). Qed.

  (** The same with the first [n] terms written last in the length. *)
  Lemma sum_range_add_tail (f : nat -> A) (d n : nat)
    : sum_range f (d + n)%nat = sum_range f n + sum_range (fun i => f (i + n)%nat) d.
  Proof.
    refine (ap (sum_range f) (nat_add_comm d n) @ sum_range_add f n d @ ap (plus _) _).
    exact (fold_range_ext _ _ _ _ d (fun i _ => ap f (nat_add_comm n i))).
  Qed.

End SumSemiRing.

Section SumRing.

  Context {A : Type} `{IsRing A}.

  Lemma sum_range_neg (f : nat -> A) (n : nat) : sum_range (fun i => - f i) n = - sum_range f n.
  Proof.
    induction n as [| n IH].
    - exact (group_inv_unit (op := plus) (unit := zero) (inv := neg))^.
    - refine (ap (fun w => w + - f n) IH @ _).
      refine (abgroup_comm (op := plus) _ _ @ _).
      exact (group_inv_op (op := plus) (unit := zero) (inv := neg) _ _)^.
  Qed.

  Lemma sum_range_minus (f g : nat -> A) (n : nat)
    : sum_range (fun i => f i - g i) n = sum_range f n - sum_range g n.
  Proof.
    exact (fold_range_op f (fun i => - g i) n @ ap (plus _) (sum_range_neg g n)).
  Qed.

  (** Subtracting a constant from each term. *)
  Lemma sum_range_minus_const (f : nat -> A) (c : A) (n : nat)
    : sum_range (fun i => f i - c) n = sum_range f n - of_nat n * c.
  Proof.
    exact (sum_range_minus f (fun _ => c) n
             @ ap (fun w => sum_range f n - w) (@sum_range_const A _ _ _ _ issemiring_isring c n)).
  Qed.

End SumRing.

(** * 4. Laws under an ordered ring *)

Section SumOrderedRing.

  Context {A : Type} `{IsOrderedRing A}.

  Lemma sum_range_nonneg (f : nat -> A) (n : nat) (h : forall i, (i < n)%nat -> 0 ≤ f i)
    : 0 ≤ sum_range f n.
  Proof.
    induction n as [| n IH].
    - exact (reflexivity 0).
    - exact (ordered_ring_plus_nonneg _ _ (IH (fun i p => h i (leq_succ_r p)))
               (h n (leq_refl _))).
  Qed.

  (** Non-negative terms summing to [0] all vanish. *)
  Lemma sum_range_nonneg_zero (f : nat -> A) (n : nat) (h : forall i, (i < n)%nat -> 0 ≤ f i)
    (z : sum_range f n = 0) (i : nat) (p : (i < n)%nat)
    : f i = 0.
  Proof.
    induction n as [| n IH].
    - elim (not_lt_zero_r _ p).
    - assert (hs : 0 ≤ sum_range f n) by exact (sum_range_nonneg f n (fun j q => h j (leq_succ_r q))).
      pose proof (h n (leq_refl _)) as hn.
      assert (zn : f n = 0).
      { apply (antisymmetry le); [| exact hn].
        refine (transport (fun w => f n ≤ w) z _).
        refine (transport (fun w => w ≤ _) (monoid_unit_l (op := plus) (unit := zero) (f n)) _).
        exact (ordered_ring_plus_le _ _ _ _ hs (reflexivity _)). }
      destruct (leq_succ_dichotomy p) as [e | q].
      + refine (ap f _ @ zn). exact (path_nat_succ _ _ e).
      + refine (IH (fun j q' => h j (leq_succ_r q')) _ q).
        refine (_ @ z). refine ((monoid_unit_r (op := plus) (unit := zero) _)^ @ _).
        exact (ap (plus (sum_range f n)) zn^).
  Qed.

  Lemma sum_range_le (f g : nat -> A) (n : nat) (h : forall i, (i < n)%nat -> f i ≤ g i)
    : sum_range f n ≤ sum_range g n.
  Proof.
    induction n as [| n IH].
    - exact (reflexivity 0).
    - exact (ordered_ring_plus_le _ _ _ _ (IH (fun i p => h i (leq_succ_r p)))
               (h n (leq_refl _))).
  Qed.

  (** A sum of nonnegative terms grows with its length. *)
  Lemma sum_range_le_length (f : nat -> A) (h : forall i, 0 ≤ f i) (n m : nat) (p : (n <= m)%nat)
    : sum_range f n ≤ sum_range f m.
  Proof.
    induction p as [| m p IH]; [exact (reflexivity _) |].
    refine (transitivity IH _).
    refine (transport (fun w => w ≤ sum_range f m + f m) (monoid_unit_r (sum_range f m)) _).
    exact (ordered_ring_plus_le _ _ _ _ (reflexivity _) (h m)).
  Qed.

End SumOrderedRing.

(** * 5. Examples on the two-element ring *)

Section Examples.

  #[local] Existing Instance plus_bool_xor.
  #[local] Existing Instance mult_bool_and'.
  #[local] Existing Instance zero_bool.
  #[local] Existing Instance one_bool.

  Example sum_range_three_ones : sum_range (fun _ => true) 3 = true := idpath.
  Example sum_range_two_ones : sum_range (fun _ => true) 2 = false := idpath.
  Example prod_range_ones : prod_range (fun _ => true) 2 = true := idpath.
  Example prod_range_zero_term
    : prod_range (fun i => match i with S O => false | _ => true end) 3 = false := idpath.

  (** De Morgan through [fold_range_hom]: [negb] carries [andb] and
      [true] to [orb] and [false]. *)
  Example negb_prod_range (u : nat -> Bool) (n : nat)
    : negb (prod_range u n) = fold_range orb false (fun i => negb (u i)) n.
  Proof.
    refine (fold_range_hom _ _ _ _ negb idpath _ u n).
    intros [|] [|]; reflexivity.
  Qed.

End Examples.
