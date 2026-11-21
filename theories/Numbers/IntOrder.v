(** The order of the integers: x ≤ y when y - x is non-negative and
    x < y when it is positive; a total order, a strict order, a strictly
    ordered ring with trichotomy, and the tight apartness of decidable
    paths.

    Re-proved from Coq-HoTT Classes.implementations.natpair_integers
    (Zle, Zlt and the semiring-order instances) onto the Quince tower
    on the kernel's Spaces.Int. Difference: the order is defined by the
    sign of the difference rather than by a witness in the naturals, so
    it is decidable by computation. The apartness is that of decidable
    paths, where upstream's [Zapart] comes from the pairs; upstream's
    [Z_full_psorder], [Z_full_pseudo_srorder] and [Zle_cast_embedding]
    are not stated.

    Contents:
    1. Non-negative integers; the orders as instances
    2. Algebra of differences
    3. The orders [istotalorder_int], [isstrictorder_int]
    4. The strictly ordered ring [isstrictorderedring_int], trichotomy,
       apartness

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Classes.implementations.natpair_integers
    (the semiring orders); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    1116 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Group Ring
  OrderedRing.
From Quince.Numbers Require Import Nat Int.
Local Open Scope hierarchy_scope.
Local Set Universe Minimization ToSet.

(** * 1. Non-negative integers and the orders *)

Definition int_nonneg (x : Int) : Type0 := match x with negS _ => Empty | _ => Unit end.

Global Instance ishprop_int_nonneg (x : Int) : IsHProp (int_nonneg x).
Proof. destruct x; exact _. Qed.

Global Instance le_int : Le Int := fun x y => int_nonneg (y - x).
Global Instance lt_int : Lt Int := fun x y => int_pos (y - x).
Global Instance apart_int : Apart Int := apart_decidable.

Example int_neg_one_le_two : (- (1 : Int)) ≤ 2 := tt.
Example int_two_not_lt_two : ~ ((2 : Int) < 2) := idmap.

Definition int_nonneg_to_nat (x : Int) (p : int_nonneg x) : { n : nat & int_of_nat n = x }
  := match x return int_nonneg x -> _ with
     | posS n => fun _ => (S n; idpath)
     | negS _ => fun e => Empty_rec e
     | _ => fun _ => (O; idpath)
     end p.

Definition int_nonneg_of_nat (n : nat) : int_nonneg (int_of_nat n)
  := match n with O => tt | S _ => tt end.

Lemma int_nonneg_add (x y : Int) (p : int_nonneg x) (q : int_nonneg y) : int_nonneg (x + y).
Proof.
  destruct (int_nonneg_to_nat x p) as [n en], (int_nonneg_to_nat y q) as [m em].
  destruct en, em.
  exact (transport int_nonneg (int_nat_add n m)^ (int_nonneg_of_nat (nat_add n m))).
Qed.

Lemma int_nonneg_mul (x y : Int) (p : int_nonneg x) (q : int_nonneg y) : int_nonneg (x * y).
Proof.
  destruct (int_nonneg_to_nat x p) as [n en], (int_nonneg_to_nat y q) as [m em].
  destruct en, em.
  exact (transport int_nonneg (int_nat_mul n m)^ (int_nonneg_of_nat (nat_mul n m))).
Qed.

Definition int_pos_nonneg (x : Int) : int_pos x -> int_nonneg x
  := match x with posS _ => fun _ => tt | _ => fun e => Empty_rec e end.

Definition int_pos_not_nonneg_neg (x : Int) : int_pos x -> ~ int_nonneg (- x)
  := match x with posS _ => fun _ e => e | _ => fun e _ => Empty_rec e end.

Definition int_nonneg_cases (x : Int) : int_nonneg x + int_pos (- x)
  := match x with negS _ => inr tt | _ => inl tt end.

Definition int_pos_of_nonneg (x : Int) : int_nonneg x -> ~ int_nonneg (- x) -> int_pos x
  := match x with
     | posS _ => fun _ _ => tt
     | negS _ => fun e _ => Empty_rec e
     | _ => fun _ nn => Empty_rec (nn tt)
     end.

(** Non-negative integers summing to zero are zero. *)
Lemma int_nonneg_add_zero (x y : Int) (p : int_nonneg x) (q : int_nonneg y) (e : x + y = 0)
  : x = 0.
Proof.
  destruct (int_nonneg_to_nat x p) as [n en], (int_nonneg_to_nat y q) as [m em].
  destruct en, em.
  pose (e' := (int_nat_add n m)^ @ e).
  destruct n as [| n].
  - reflexivity.
  - elim (transport int_pos e' tt).
Qed.

Lemma int_pos_add (x y : Int) (p : int_pos x) (q : int_pos y) : int_pos (x + y).
Proof.
  destruct (int_pos_to_nat x p) as [n en], (int_pos_to_nat y q) as [m em].
  destruct en, em.
  exact (transport int_pos (int_nat_add (S n) (S m))^ tt).
Qed.

(** * 2. Algebra of differences *)

Lemma int_sub_neg (x y : Int) : x - y = - (y - x).
Proof.
  exact (int_neg_add y (- x) @ ap (plus (- y)) (int_neg_neg x) @ int_add_comm (- y) x)^.
Qed.

Lemma int_sub_sub_add (x y z : Int) : (z - y) + (y - x) = z - x.
Proof.
  refine ((int_add_assoc z (- y) (y - x))^ @ ap (plus z) _).
  refine (int_add_assoc (- y) y (- x) @ _).
  exact (ap (fun w => w + - x) (int_add_neg_l y) @ int_add_0_l (- x)).
Qed.

Lemma int_add_sub_cancel_l (x z : Int) : (x + z) - x = z.
Proof.
  refine (ap (fun w => w + - x) (int_add_comm x z) @ (int_add_assoc z x (- x))^ @ _).
  exact (ap (plus z) (int_add_neg_r x) @ int_add_0_r z).
Qed.

Lemma int_add_sub_add (x y z : Int) : (x + z) - (x + y) = z - y.
Proof.
  refine (ap (plus (x + z)) (int_neg_add x y) @ int_add_assoc (x + z) (- x) (- y) @ _).
  exact (ap (fun w => w + - y) (int_add_sub_cancel_l x z)).
Qed.

Lemma int_mul_sub_l (x y z : Int) : x * z - x * y = x * (z - y).
Proof.
  exact (int_dist_l x z (- y) @ ap (plus (x * z)) (int_mul_neg_r x y))^.
Qed.

Lemma int_mul_sub_r (x y z : Int) : z * x - y * x = (z - y) * x.
Proof.
  exact (int_dist_r z (- y) x @ ap (plus (z * x)) (int_mul_neg_l y x))^.
Qed.

(** * 3. The orders *)

Global Instance istotalorder_int : IsTotalOrder Int.
Proof.
  constructor.
  - constructor.
    + constructor.
      * intros x y. exact _.
      * intro x. exact (transport int_nonneg (int_add_neg_r x)^ tt).
      * intros x y z p q.
        exact (transport int_nonneg (int_sub_sub_add x y z) (int_nonneg_add _ _ q p)).
    + intros x y p q. symmetry. apply (group_eq_of_op_inv (op := plus)).
      exact (int_nonneg_add_zero _ _ p q (int_sub_sub_add y x y @ int_add_neg_r y)).
  - intros x y. apply tr.
    destruct (int_nonneg_cases (y - x)) as [p | q].
    + exact (inl p).
    + right. exact (transport int_nonneg (int_sub_neg x y)^ (int_pos_nonneg _ q)).
Qed.

Global Instance isstrictorder_int : IsStrictOrder Int.
Proof.
  constructor.
  - intros x y. exact _.
  - intro x. exact (transport int_pos (int_add_neg_r x)).
  - intros x y z p q.
    exact (transport int_pos (int_sub_sub_add x y z)
             (int_pos_add _ _ q p)).
Qed.

(** * 4. The strictly ordered ring, trichotomy, apartness *)

Global Instance isorderedring_int : IsOrderedRing Int.
Proof.
  constructor.
  - exact _.
  - exact _.
  - intros x y z p. exact (transport int_nonneg (int_add_sub_add x y z)^ p).
  - exact tt.
  - intros x y p q.
    refine (transport int_nonneg _ (int_nonneg_mul x y _ _)).
    + exact (int_add_0_r (x * y))^.
    + exact (transport int_nonneg (int_add_0_r x) p).
    + exact (transport int_nonneg (int_add_0_r y) q).
Qed.

Global Instance isstrictorderedring_int : IsStrictOrderedRing Int.
Proof.
  constructor.
  - exact _.
  - exact _.
  - intros x y. split.
    + intro p. split.
      * exact (int_pos_nonneg _ p).
      * exact (transport (fun w => ~ int_nonneg w) (int_sub_neg x y)^
                 (int_pos_not_nonneg_neg _ p)).
    + intros [p q].
      apply (int_pos_of_nonneg _ p).
      exact (transport (fun w => ~ int_nonneg w) (int_sub_neg x y) q).
  - exact tt.
  - intros x y z p q.
    refine (transport int_pos (int_mul_sub_l x y z)^ (int_pos_mul x (z - y) _ q)).
    exact (transport int_pos (int_add_0_r x) p).
  - intros x y z p q.
    refine (transport int_pos (int_mul_sub_r x y z)^ (int_pos_mul (z - y) x q _)).
    exact (transport int_pos (int_add_0_r x) p).
Qed.

Definition int_trichotomy (x y : Int) : ((x < y) + (x = y)) + (y < x).
Proof.
  destruct (int_sign_cases (y - x)) as [[p | e] | n].
  - exact (inl (inl p)).
  - exact (inl (inr (group_eq_of_op_inv (op := plus) y x e)^)).
  - right. exact (transport int_pos (int_sub_neg x y)^ n).
Defined. (* data: its value is computed with *)

Example int_trichotomy_computes : int_trichotomy 2 3 = inl (inl tt) := idpath.

Definition istightapart_int `{Funext} : IsTightApart Int := istightapart_decidable.
