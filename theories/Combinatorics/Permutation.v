(** Permutations of lists: the inductive relation [Permutation] (empty,
    skip a head, swap the first two, compose), an equivalence; a
    permutation preserves length, membership, [for_all], maps,
    concatenation on either side, and is preserved by [list_map];
    appending commutes up to permutation and a list is a permutation of
    its reversal; a fold by a commutative monoid is invariant under
    permutation, hence so are [list_sum] and [list_prod] of ListSum.

    Original. The statement list is Rocq Stdlib's Lists.Permutation
    (Permutation_refl, Permutation_sym, Permutation_trans,
    Permutation_length, Permutation_in, Permutation_map,
    Permutation_app_head, Permutation_app_tail, Permutation_app,
    Permutation_cons_app, Permutation_app_comm, Permutation_rev),
    nothing copied; proofs are structural so they compute. The
    kernel's Spaces.List supplies induction, maps, folds and
    membership for the rest of the node; UniMath Combinatorics.Lists
    (vector-encoded) has no permutations.

    Contents:
    1. The relation, an equivalence
    2. Length, membership, [for_all], maps
    3. Concatenation and reversal
    4. Folds by a commutative monoid; [list_sum], [list_prod]
    5. Examples on [nat]

    Layer: Combinatorics.
    Dependencies: ListSum, Hierarchy Operations, Notations, Monoid,
    HoTT Basics, Types, Spaces.Nat, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The relation, an equivalence *)

Inductive Permutation {A : Type} : list A -> list A -> Type :=
| perm_nil : Permutation nil nil
| perm_skip (x : A) {l l' : list A}
  : Permutation l l' -> Permutation (x :: l) (x :: l')
| perm_swap (x y : A) (l : list A) : Permutation (y :: x :: l) (x :: y :: l)
| perm_trans {l l' l'' : list A}
  : Permutation l l' -> Permutation l' l'' -> Permutation l l''.

Arguments Permutation {A} _ _.

Section Equivalence.
  Context {A : Type}.

  Fixpoint perm_refl (l : list A) : Permutation l l
    := match l with
       | nil => perm_nil
       | x :: l => perm_skip x (perm_refl l)
       end.

  Fixpoint perm_sym {l l' : list A} (p : Permutation l l') : Permutation l' l
    := match p with
       | perm_nil => perm_nil
       | perm_skip x _ _ q => perm_skip x (perm_sym q)
       | perm_swap x y l => perm_swap y x l
       | perm_trans _ _ _ q r => perm_trans (perm_sym r) (perm_sym q)
       end.

  Global Instance reflexive_permutation : Reflexive (@Permutation A) := perm_refl.
  Global Instance symmetric_permutation : Symmetric (@Permutation A)
    := fun l l' => perm_sym.
  Global Instance transitive_permutation : Transitive (@Permutation A)
    := fun l l' l'' => perm_trans.
End Equivalence.

(** * 2. Length, membership, [for_all], maps *)

Section Invariants.
  Context {A : Type}.

  Fixpoint perm_length {l l' : list A} (p : Permutation l l')
    : length l = length l'
    := match p with
       | perm_nil => idpath
       | perm_skip x _ _ q => ap S (perm_length q)
       | perm_swap x y l => idpath
       | perm_trans _ _ _ q r => perm_length q @ perm_length r
       end.

  Fixpoint perm_inlist {l l' : list A} (p : Permutation l l')
    : forall a, InList a l -> InList a l'
    := match p with
       | perm_nil => fun a i => i
       | perm_skip x _ _ q => fun a i => match i with
                                    | inl e => inl e
                                    | inr j => inr (perm_inlist q a j)
                                    end
       | perm_swap x y l => fun a i => match i with
                                      | inl e => inr (inl e)
                                      | inr (inl e) => inl e
                                      | inr (inr j) => inr (inr j)
                                      end
       | perm_trans _ _ _ q r => fun a i => perm_inlist r a (perm_inlist q a i)
       end.

  Fixpoint perm_for_all (P : A -> Type) {l l' : list A} (p : Permutation l l')
    : for_all P l -> for_all P l'
    := match p with
       | perm_nil => idmap
       | perm_skip x _ _ q => fun h => (fst h, perm_for_all P q (snd h))
       | perm_swap x y l => fun h => (fst (snd h), (fst h, snd (snd h)))
       | perm_trans _ _ _ q r => fun h => perm_for_all P r (perm_for_all P q h)
       end.

  Fixpoint perm_map {B : Type} (f : A -> B) {l l' : list A} (p : Permutation l l')
    : Permutation (list_map f l) (list_map f l')
    := match p with
       | perm_nil => perm_nil
       | perm_skip x _ _ q => perm_skip (f x) (perm_map f q)
       | perm_swap x y l => perm_swap (f x) (f y) (list_map f l)
       | perm_trans _ _ _ q r => perm_trans (perm_map f q) (perm_map f r)
       end.
End Invariants.

(** * 3. Concatenation and reversal *)

Section Append.
  Context {A : Type}.

  Fixpoint perm_app_head (l : list A) {l1 l2 : list A} (p : Permutation l1 l2)
    : Permutation (l ++ l1) (l ++ l2)
    := match l with
       | nil => p
       | x :: l => perm_skip x (perm_app_head l p)
       end.

  Fixpoint perm_app_tail {l1 l2 : list A} (p : Permutation l1 l2) (l : list A)
    : Permutation (l1 ++ l) (l2 ++ l)
    := match p with
       | perm_nil => perm_refl l
       | perm_skip x _ _ q => perm_skip x (perm_app_tail q l)
       | perm_swap x y l' => perm_swap x y (l' ++ l)
       | perm_trans _ _ _ q r => perm_trans (perm_app_tail q l) (perm_app_tail r l)
       end.

  Definition perm_app {l1 l2 l1' l2' : list A}
    (p : Permutation l1 l2) (q : Permutation l1' l2')
    : Permutation (l1 ++ l1') (l2 ++ l2')
    := perm_trans (perm_app_tail p l1') (perm_app_head l2 q).

  (** Moving an element across a block. *)
  Fixpoint perm_cons_app (a : A) (l1 l2 : list A)
    : Permutation (a :: l1 ++ l2) (l1 ++ a :: l2)
    := match l1 with
       | nil => perm_refl (a :: l2)
       | x :: l1 => perm_trans (perm_swap x a (l1 ++ l2))
                               (perm_skip x (perm_cons_app a l1 l2))
       end.

  Lemma perm_app_comm (l1 l2 : list A) : Permutation (l1 ++ l2) (l2 ++ l1).
  Proof.
    induction l1 as [|x l1 IH].
    - cbn. rewrite app_nil. exact (perm_refl l2).
    - exact (perm_trans (perm_skip x IH) (perm_cons_app x l2 l1)).
  Qed.

  Lemma perm_reverse (l : list A) : Permutation (reverse l) l.
  Proof.
    induction l as [|x l IH].
    - exact perm_nil.
    - rewrite reverse_cons.
      exact (perm_trans (perm_app_comm (reverse l) [x]) (perm_skip x IH)).
  Qed.
End Append.

(** * 4. Folds by a commutative monoid; [list_sum], [list_prod] *)

Section Fold.
  Context {A : Type} {op : A -> A -> A} {unit : A} `{!IsCommutativeMonoid op unit}.

  Fixpoint perm_fold_list {l l' : list A} (p : Permutation l l')
    : fold_list op unit l = fold_list op unit l'
    := match p with
       | perm_nil => idpath
       | perm_skip x _ _ q => ap (op x) (perm_fold_list q)
       | perm_swap x y l => sg_assoc y x _
                            @ ap (fun z => op z _) (commonoid_comm y x)
                            @ (sg_assoc x y _)^
       | perm_trans _ _ _ q r => perm_fold_list q @ perm_fold_list r
       end.
End Fold.

Definition perm_list_sum {A : Type} `{Plus A, Zero A}
  `{!IsCommutativeMonoid (A := A) plus zero} {l l' : list A}
  (p : Permutation l l') : list_sum l = list_sum l'
  := perm_fold_list p.

Definition perm_list_prod {A : Type} `{Mult A, One A}
  `{!IsCommutativeMonoid (A := A) mult one} {l l' : list A}
  (p : Permutation l l') : list_prod l = list_prod l'
  := perm_fold_list p.

(** * 5. Examples on [nat] *)

Section Examples.
  (** [1, 2, 3] is a permutation of [3, 1, 2]: move 3 to the front. *)
  Definition perm_example : Permutation (1 :: 2 :: 3 :: nil)%nat (3 :: 1 :: 2 :: nil)%nat
    := perm_sym (perm_cons_app 3%nat (1 :: 2 :: nil)%nat nil).

  Example perm_example_length : perm_length perm_example = idpath := idpath.

  Example perm_example_inlist
    : perm_inlist perm_example 3%nat (inr (inr (inl idpath))) = inl idpath
    := idpath.

  Example perm_example_map
    : perm_length (perm_map S perm_example) = idpath := idpath.

  #[local] Instance plus_nat_example : Plus nat := nat_add.
  #[local] Instance zero_nat_example : Zero nat := O.
  #[local] Instance issemigroup_plus_nat_example : IsSemiGroup (A := nat) plus.
  Proof.
    constructor.
    - exact _.
    - intros x y z. exact (nat_add_assoc x y z).
  Defined. (* computes: the example below reduces through it by cbv *)
  #[local] Instance ismonoid_plus_nat_example : IsMonoid (A := nat) plus zero.
  Proof.
    constructor.
    - exact _.
    - exact nat_add_zero_l.
    - exact nat_add_zero_r.
  Defined. (* computes: the example below reduces through it by cbv *)
  #[local] Instance iscommutativemonoid_plus_nat_example
    : IsCommutativeMonoid (A := nat) plus zero.
  Proof.
    constructor.
    - exact _.
    - exact nat_add_comm.
  Defined. (* computes: the example below reduces through it by cbv *)

  (** The sum path computes to reflexivity (the instances are passed
      by hand so the two sums are convertible at elaboration time, and
      [cbv] spells out the reduction for the unifier). *)
  Example perm_example_sum
    : @perm_list_sum nat plus_nat_example zero_nat_example _ _ _ perm_example
      = idpath.
  Proof. cbv. reflexivity. Qed.
End Examples.
