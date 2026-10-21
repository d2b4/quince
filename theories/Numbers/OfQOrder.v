(** The order under [of_Q]: the map of the rationals into an ordered
    field is strictly monotone, preserves and reflects both orders, and
    is injective; into [Q] itself it is the identity.

    Original. The statement list is Coq-HoTT Classes.orders.fields and
    Classes.theory.rationals (the order embedding of the rationals into
    an ordered field) and Mathlib's [Rat.cast_strictMono],
    [Rat.cast_le], [Rat.cast_lt], [Rat.cast_injective]; strict
    monotonicity is a sign computation on fractions, the rest follows
    by the trichotomy of [Q].

    Contents:
    1. Every rational merely is a fraction
    2. Strict monotonicity
    3. Preservation and reflection of the orders; injectivity
    4. The identity on [Q]; examples

    Layer: Numbers.
    Dependencies: Int, IntRing, IntSign, Rationals, RationalsRing,
    RationalsField, RationalsOrder, RationalsOrderedField, OfInt, OfQ,
    Hierarchy Operations, Notations, Orders, Monoid, Ring, Field,
    OrderedRing, OrderedField, HoTT Basics, Types, Truncations,
    Colimits.Quotient, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field.
From Quince.Hierarchy Require Import OrderedRing OrderedField.
From Quince.Numbers Require Import Int IntRing IntSign Rationals RationalsRing.
From Quince.Numbers Require Import RationalsField RationalsOrder RationalsOrderedField.
From Quince.Numbers Require Import OfInt OfQ.
Local Open Scope hierarchy_scope.

(** * 1. Every rational merely is a fraction *)

Lemma Q_merely_frac (x : Q) : merely { q : Frac & of_frac q = x }.
Proof.
  revert x. srapply Quotient_ind_hprop. intro q. exact (tr (q; idpath)).
Qed.

Section OfQOrder.

  Context {F : Type} `{IsOrderedField F}.

  #[local] Instance decidablepaths_F : DecidablePaths F := ordered_field_decidable_paths.

  (** * 2. Strict monotonicity *)

  (** The difference of two fractions in [F] is the image of
      [frac_diff] over the product of the denominators. *)
  Lemma frac_to_field_sub (q r : Frac)
    : frac_to_field (F := F) r - frac_to_field q
      = of_int (frac_diff q r) * (/ of_int (frac_den q) * / of_int (frac_den r)).
  Proof.
    unfold frac_to_field, frac_diff. rewrite of_int_sub, !of_int_mul.
    exact (div_sub_div _ _ _ _ (of_int_den_ne_zero q) (of_int_den_ne_zero r)).
  Qed.

  Lemma of_Q_lt (x y : Q) (p : x < y) : of_Q (F := F) x < of_Q y.
  Proof.
    refine (Trunc_rec _ (Q_merely_frac x)); intros [q eq]; destruct eq.
    refine (Trunc_rec _ (Q_merely_frac y)); intros [r er]; destruct er.
    apply lt_of_sub_pos.
    refine (transport (fun w => 0 < w) (frac_to_field_sub q r)^ _).
    apply strict_ordered_ring_mult_pos.
    - exact (of_int_pos _ (int_pos_of_b _ p)).
    - apply strict_ordered_ring_mult_pos; apply inv_pos, of_int_pos, frac_den_pos.
  Qed.

  (** * 3. The orders and injectivity *)

  Lemma of_Q_lt_reflect (x y : Q) (p : of_Q (F := F) x < of_Q y) : x < y.
  Proof.
    destruct (Q_trichotomy x y) as [[l | e] | g].
    - exact l.
    - destruct e. exact (Empty_rec (irreflexivity _ p)).
    - exact (Empty_rec (irreflexivity _ (transitivity p (of_Q_lt y x g)))).
  Qed.

  Lemma of_Q_le (x y : Q) (p : x ≤ y) : of_Q (F := F) x ≤ of_Q y.
  Proof.
    destruct (Q_trichotomy x y) as [[l | e] | g].
    - exact (strict_ordered_ring_lt_le _ _ (of_Q_lt x y l)).
    - destruct e. exact (reflexivity _).
    - exact (Empty_rec (strict_ordered_ring_lt_not_le y x g p)).
  Qed.

  Lemma of_Q_le_reflect (x y : Q) (p : of_Q (F := F) x ≤ of_Q y) : x ≤ y.
  Proof.
    destruct (Q_trichotomy x y) as [[l | e] | g].
    - exact (strict_ordered_ring_lt_le _ _ l).
    - destruct e. exact (reflexivity _).
    - exact (Empty_rec (strict_ordered_ring_lt_not_le _ _ (of_Q_lt y x g) p)).
  Qed.

  Lemma of_Q_inj (x y : Q) (e : of_Q (F := F) x = of_Q y) : x = y.
  Proof.
    destruct (Q_trichotomy x y) as [[l | e'] | g].
    - exact (Empty_rec (ne_of_lt _ _ (of_Q_lt x y l) e)).
    - exact e'.
    - exact (Empty_rec (ne_of_lt _ _ (of_Q_lt y x g) e^)).
  Qed.

End OfQOrder.

(** * 4. The identity on [Q] *)

Lemma of_Q_id : forall x : Q, of_Q x = x.
Proof.
  srapply Quotient_ind_hprop. intros [n d p].
  change (of_int n / of_int d = frac n d p).
  rewrite (Q_of_int_frac n), (Q_of_int_frac d).
  destruct d as [d | | d]; try exact (Empty_rec p).
  apply qglue. frac_simpl. unfold frac_inv; cbn [int_sign_cases frac_num frac_den]. int_ring.
Qed.

Example of_Q_Q_half : Q_eqb (of_Q (frac 1 2 tt)) (frac 1 2 tt) = true := idpath.

Example of_Q_Q_neg_two_thirds
  : Q_eqb (of_Q (frac (- (2 : Int)) 3 tt)) (frac (- (2 : Int)) 3 tt) = true := idpath.

(** Trichotomy decides paths. On [Q] the decision does not reduce,
    since [isorderedfield_Q] is opaque; the example uses it. *)
Example ordered_field_decidable_paths_Q : frac 1 2 tt <> frac 1 3 tt.
Proof.
  match goal with
  | |- ?x <> ?y => destruct (ordered_field_decidable_paths (A := Q) x y) as [e | n]
  end.
  - intro. exact (true_ne_false (Q_eqb_paths e)^).
  - exact n.
Qed.

(** Trichotomy decides [≤] against [<], with the same opacity. *)
Example le_lt_dec_Q : frac 1 3 tt ≤ frac 1 2 tt.
Proof.
  match goal with
  | |- ?x ≤ ?y => destruct (le_lt_dec (A := Q) x y) as [l | g]
  end.
  - exact l.
  - exact (Empty_rec (false_ne_true g)).
Qed.
