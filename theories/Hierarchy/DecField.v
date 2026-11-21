(** Inverses in a decidable field. The inverse of a nonzero [y] is a
    two-sided inverse, the only one: any [z] with [z y = 1] is [/ y].
    So the inverse of a nonzero element is nonzero and inverting twice
    gives it back, a product of nonzero elements is nonzero with the
    product of their inverses as its inverse, a power of a nonzero
    element is nonzero with the power of its inverse as its inverse, and [u (b / u) = b] with
    [b / u] the only solution of [u x = b]. With decidable paths, the elements equal to their own
    inverse, those with [y y = 1], are [1] and [-1], since
    [(y + 1)(y - 1) = 0] and a product is zero only if a factor is
    (Field.v's [decfield_zero_product_dec]). None of
    this needs [Funext], which the passage to [IsField] through the
    apartness [x <> y] in Field.v does.

    Original, with Coq-HoTT Classes.theory.dec_fields
    ([dec_recip_ne_0_iff]) and Mathlib [inv_inv],
    [eq_inv_of_mul_eq_one_left] and [mul_self_eq_one_iff] as the
    statement list only.

    Contents:
    1. Inverses
    2. The square roots of one
    3. Examples

    Layer: Hierarchy.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Field Power.
Local Open Scope hierarchy_scope.

Section DecFieldInverse.

  Context {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Inv A} `{!IsDecField A}.

  (** * 1. Inverses *)

  Lemma decfield_inv_l (y : A) (ny : y <> 0) : / y * y = 1.
  Proof. exact (cring_mult_comm _ _ @ decfield_mult_inv y ny). Qed.

  (** Dividing by a nonzero [u] undoes multiplying by it, and is the
      only way to. *)
  Lemma decfield_div_cancel (u b : A) (h : u <> 0) : u * (b / u) = b.
  Proof.
    refine (ap (mult u) (cring_mult_comm b (/ u)) @ sg_assoc (op := mult) _ _ _ @ _).
    exact (ap (fun w => w * b) (decfield_mult_inv u h) @ monoid_unit_l (op := mult) b).
  Qed.

  Lemma decfield_div_unique (u b x : A) (h : u <> 0) (e : u * x = b) : x = b / u.
  Proof.
    refine ((monoid_unit_l (op := mult) x)^ @ ap (fun w => w * x) (decfield_inv_l u h)^ @ _).
    exact ((sg_assoc (op := mult) _ _ _)^ @ ap (mult (/ u)) e @ cring_mult_comm _ _).
  Qed.

  Lemma decfield_mult_one_nonzero (y z : A) (e : z * y = 1) : y <> 0.
  Proof.
    intro w. apply decfield_nontrivial. exact (e^ @ ap (mult z) w @ ring_mult_0_r z).
  Qed.

  Lemma decfield_inv_unique (y z : A) (e : z * y = 1) : / y = z.
  Proof.
    pose proof (decfield_mult_one_nonzero y z e) as ny.
    refine ((monoid_unit_l (op := mult) (/ y))^ @ ap (fun w => w * / y) e^ @ _).
    refine ((sg_assoc (op := mult) _ _ _)^ @ ap (mult z) (decfield_mult_inv y ny) @ _).
    exact (monoid_unit_r (op := mult) z).
  Qed.

  Lemma decfield_inv_nonzero (y : A) (ny : y <> 0) : / y <> 0.
  Proof. exact (decfield_mult_one_nonzero (/ y) y (decfield_mult_inv y ny)). Qed.

  Lemma decfield_inv_inv (y : A) (ny : y <> 0) : / / y = y.
  Proof. exact (decfield_inv_unique (/ y) y (decfield_mult_inv y ny)). Qed.

  Lemma decfield_inv_mult_cancel (x y : A) (nx : x <> 0) (ny : y <> 0)
    : (/ x * / y) * (x * y) = 1.
  Proof.
    exact (cring_mult_interchange _ _ _ _ @ ap011 mult (decfield_inv_l x nx) (decfield_inv_l y ny)
           @ monoid_unit_r (op := mult) _).
  Qed.

  Lemma decfield_mult_nonzero (x y : A) (nx : x <> 0) (ny : y <> 0) : x * y <> 0.
  Proof. exact (decfield_mult_one_nonzero (x * y) _ (decfield_inv_mult_cancel x y nx ny)). Qed.

  Lemma decfield_inv_mult (x y : A) (nx : x <> 0) (ny : y <> 0) : / (x * y) = / x * / y.
  Proof. exact (decfield_inv_unique (x * y) _ (decfield_inv_mult_cancel x y nx ny)). Qed.

  Lemma decfield_inv_one : / (1 : A) = 1.
  Proof. exact (decfield_inv_unique one one (monoid_unit_l (op := mult) one)). Qed.

  Lemma npow_nonzero (x : A) (hx : x <> 0) (m : nat) : npow x m <> 0.
  Proof.
    induction m as [| m IH]; [exact decfield_nontrivial |].
    exact (decfield_mult_nonzero x _ hx IH).
  Qed.

  Lemma decfield_inv_npow (x : A) (hx : x <> 0) (k : nat) : / npow x k = npow (/ x) k.
  Proof.
    apply decfield_inv_unique.
    rewrite <- (npow_mult_distrib
                  (IsCommutativeMonoid0 := iscommutativemonoid_mult_iscommutativering)),
      (decfield_inv_l x hx).
    exact (npow_one_l k).
  Qed.

  Lemma decfield_neg_one_nonzero : (- one : A) <> 0.
  Proof.
    intro z. apply decfield_nontrivial.
    exact ((ring_neg_neg one)^ @ ap neg z @ group_inv_unit (op := plus)).
  Qed.

  (** * 2. The square roots of one *)

  Context `{DecidablePaths A}.

  Lemma decfield_square_one (y : A) (e : y * y = 1) : (y = 1) + (y = - one).
  Proof.
    assert (p : (y + - one) * (y + one) = 0).
    { rewrite ring_distr_l, !ring_distr_r, e, ring_neg_mult_l, ring_neg_mult_l.
      rewrite (monoid_unit_l (op := mult)), (monoid_unit_r (op := mult)),
        (monoid_unit_r (op := mult)).
      refine ((sg_assoc (op := plus) _ _ _)^ @ ap (plus one) _ @ group_inv_r (op := plus) one).
      refine (sg_assoc (op := plus) _ _ _ @ ap (fun w => w + - one) (group_inv_l (op := plus) y)
              @ _).
      exact (monoid_unit_l (op := plus) (- one)). }
    destruct (decfield_zero_product_dec _ _ p) as [a | a].
    - left.
      refine ((monoid_unit_r (op := plus) y)^ @ ap (plus y) (group_inv_l (op := plus) one)^ @ _).
      refine (sg_assoc (op := plus) _ _ _ @ ap (fun w => w + one) a @ _).
      exact (monoid_unit_l (op := plus) one).
    - right. exact (group_inv_unique (op := plus) one y (abgroup_comm _ _ @ a)).
  Defined. (* computes: the example below reduces through it *)

End DecFieldInverse.

(** * 3. Examples *)

(** In the two-element field one is its own inverse, and the only
    square root of one is one, which is also [-1]. *)
Example decfield_inv_one_bool : @inv _ inv_bool true = true
  := @decfield_inv_one Bool _ _ _ _ _ _ isdecfield_bool.

Example decfield_square_one_bool
  : (if @decfield_square_one Bool _ _ _ _ _ _ isdecfield_bool _ true idpath
     then true else false) = true
  := idpath.
