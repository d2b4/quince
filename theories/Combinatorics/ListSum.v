(** Finite sums and products over lists and finite types: [fold_list op
    unit] is the kernel's [fold_right], [list_sum] and [list_prod] its
    instances at [plus], [zero] and [mult], [one]; the append law under
    a monoid; a range fold is the fold of [list_map f (seq n)]; and
    [sum_fin] over the kernel's [Fin n], which agrees with [sum_range]
    along [fin_to_nat] and commutes with any map preserving zero and
    addition.

    Original. The kernel's Spaces.List supplies the lists, [seq] and
    their lemmas; the statement shapes are Mathlib's [List.sum] and
    [Fin.sum_univ_eq_sum_range] and [map_sum].

    Contents:
    1. Folding a list through a monoid; sums and products
    2. Range folds as list folds
    3. Sums over finite types

    Layer: Combinatorics.
    Dependencies: Hierarchy Operations, Notations, Monoid, RangeSum,
    HoTT Basics, Types, Spaces.Nat, Spaces.List, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.List.Theory
  Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid RangeSum.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Folding a list *)

Definition fold_list {A : Type} (op : A -> A -> A) (unit : A) (l : list A) : A
  := fold_right op unit l.

Definition list_sum {A : Type} `{Plus A, Zero A} : list A -> A := fold_list plus zero.
Definition list_prod {A : Type} `{Mult A, One A} : list A -> A := fold_list mult one.

Section ListMonoid.

  Context {A : Type} {op : A -> A -> A} {unit : A} `{!IsMonoid op unit}.

  Lemma fold_list_app (l l' : list A)
    : fold_list op unit (l ++ l') = op (fold_list op unit l) (fold_list op unit l').
  Proof.
    induction l as [| x l IH].
    - exact (monoid_unit_l _)^.
    - exact (ap (op x) IH @ sg_assoc x _ _).
  Qed.

  Lemma fold_list_single (x : A) : fold_list op unit [x] = x.
  Proof. exact (monoid_unit_r x). Qed.

End ListMonoid.

Section Examples.

  #[local] Instance plus_nat_example : Plus nat := nat_add.
  #[local] Instance zero_nat_example : Zero nat := O.
  #[local] Instance mult_nat_example : Mult nat := nat_mul.
  #[local] Instance one_nat_example : One nat := S O.

  Example list_sum_example : list_sum (1 :: 2 :: 3 :: nil)%nat = 6%nat := idpath.
  Example list_prod_example : list_prod (2 :: 3 :: 4 :: nil)%nat = 24%nat := idpath.
  Example list_sum_nil_example : list_sum (@nil nat) = 0%nat := idpath.

End Examples.

(** * 2. Range folds as list folds *)

Lemma fold_range_list {A : Type} {op : A -> A -> A} {unit : A} `{!IsMonoid op unit}
  (f : nat -> A) (n : nat)
  : fold_range op unit f n = fold_list op unit (list_map f (seq n)).
Proof.
  induction n as [| n IH].
  - reflexivity.
  - refine (ap (fun w => op w (f n)) IH @ _).
    refine (_ @ ap (fun l => fold_list op unit (list_map f l)) (seq_succ n)^).
    refine (_ @ (ap (fold_list op unit) (list_map_app f (seq n) [n]))^).
    refine (_ @ (fold_list_app _ _)^).
    exact (ap (op _) (fold_list_single (f n))^).
Qed.

(** * 3. Sums over finite types *)

Section FinSum.

  Context {A : Type} `{Plus A, Zero A}.

  Fixpoint sum_fin (n : nat) : (Fin n -> A) -> A :=
    match n with
    | O => fun _ => 0
    | S n => fun f => sum_fin n (fun k => f (inl k)) + f (inr tt)
    end.

  Lemma sum_fin_ext (n : nat) (f g : Fin n -> A) (h : forall k, f k = g k)
    : sum_fin n f = sum_fin n g.
  Proof.
    induction n as [| n IH].
    - reflexivity.
    - exact (ap011 plus (IH _ _ (fun k => h (inl k))) (h (inr tt))).
  Qed.

  Lemma sum_fin_range (f : nat -> A) (n : nat)
    : sum_fin n (fun k => f (fin_to_nat k)) = sum_range f n.
  Proof.
    induction n as [| n IH].
    - reflexivity.
    - exact (ap (fun w => w + f n) (IH)).
  Qed.

End FinSum.

(** A map preserving zero and addition commutes with [sum_fin]; no law
    of either sum is needed. The pointwise form is for a map on
    functions, such as an expectation, applied to a pointwise sum. *)
Section FinSumHom.

  Context {A B : Type} `{Plus A, Zero A, Plus B, Zero B}.

  Lemma sum_fin_hom (f : A -> B) (h0 : f 0 = 0) (hplus : forall x y, f (x + y) = f x + f y)
    (n : nat) (u : Fin n -> A)
    : f (sum_fin n u) = sum_fin n (fun k => f (u k)).
  Proof.
    induction n as [| n IH].
    - exact h0.
    - exact (hplus _ _ @ ap (fun w => w + _) (IH _)).
  Qed.

  Lemma sum_fin_hom_pointwise {X : Type} (E : (X -> A) -> B) (h0 : E (fun _ => 0) = 0)
    (hplus : forall f g, E (fun x => f x + g x) = E f + E g)
    (n : nat) (F : Fin n -> X -> A)
    : E (fun x => sum_fin n (fun k => F k x)) = sum_fin n (fun k => E (F k)).
  Proof.
    induction n as [| n IH].
    - exact h0.
    - exact (hplus _ _ @ ap (fun w => w + _) (IH _)).
  Qed.

End FinSumHom.

Example sum_fin_example
  : @sum_fin nat nat_add O 3 (fun k => fin_to_nat k) = 3%nat := idpath.
