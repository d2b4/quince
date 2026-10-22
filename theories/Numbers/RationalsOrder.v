(** The order of the rationals: a comparison test on fractions by the
    sign of [num r * den q - num q * den r], descended to [Q] for any
    sign test invariant under a positive factor; [Le] and [Lt] as the
    non-negative and positive tests being true, so both are decidable
    by computation; a Funext-free lifting of implications from
    fractions to classes through [implb]; the total order
    [istotalorder_Q] and the ordered ring [isorderedring_Q]. The strict
    order and the ordered field are RationalsOrderedField.v.

    Original. The order a/b ≤ c/d iff a*d ≤ c*b with positive
    denominators follows the pattern of Coq-HoTT
    Classes.implementations.natpair_integers' Zle; the statement list
    is Hierarchy/OrderedRing.

    Contents:
    1. Comparison tests on fractions, descended to [Q]
    2. Lifting implications from fractions to classes
    3. The total order
    4. The ordered ring

    Layer: Numbers.
    Dependencies: Int, IntOrder, IntRing, IntSign, Rationals,
    RationalsRing, RationalsField, Hierarchy Operations, Notations,
    Orders, Monoid, Ring, OrderedRing, HoTT Basics, Types,
    Truncations, Colimits.Quotient, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Group Ring OrderedRing.
From Quince.Numbers Require Import Int IntOrder IntRing IntSign Rationals RationalsRing
  RationalsField.
Local Open Scope hierarchy_scope.
Local Set Universe Minimization ToSet.

(** * 1. Comparison tests on fractions *)

(** The integer whose sign is the sign of [r - q]. *)
Definition frac_diff (q r : Frac) : Int
  := frac_num r * frac_den q - frac_num q * frac_den r.

Definition frac_cmp (t : Int -> Bool) (q r : Frac) : Bool := t (frac_diff q r).

Lemma frac_diff_self (q : Frac) : frac_diff q q = 0.
Proof. unfold frac_diff; int_ring. Qed.

Lemma frac_diff_sym (q r : Frac) : frac_diff r q = - frac_diff q r.
Proof. unfold frac_diff; int_ring. Qed.

Section Descend.

  Context (t : Int -> Bool) (ht : forall d x : Int, int_pos d -> t (d * x) = t x).

  Lemma frac_cmp_respect_l (q q' r : Frac) (e : frac_eq q q')
    : frac_cmp t q r = frac_cmp t q' r.
  Proof.
    unfold frac_cmp.
    refine ((ht (frac_den q') _ (frac_den_pos q'))^ @ ap t _ @ ht (frac_den q) _ (frac_den_pos q)).
    unfold frac_diff. refine (int_eq_of_diff _ _ _ _ (- frac_den r) e _). int_ring.
  Qed.

  Lemma frac_cmp_respect_r (q r r' : Frac) (e : frac_eq r r')
    : frac_cmp t q r = frac_cmp t q r'.
  Proof.
    unfold frac_cmp.
    refine ((ht (frac_den r') _ (frac_den_pos r'))^ @ ap t _ @ ht (frac_den r) _ (frac_den_pos r)).
    unfold frac_diff. refine (int_eq_of_diff _ _ _ _ (frac_den q) e _). int_ring.
  Qed.

  Definition Q_cmp : Q -> Q -> Bool
    := Quotient_rec2 frac_eq Bool (frac_cmp t) frac_cmp_respect_l frac_cmp_respect_r.

End Descend.

Definition Q_leb : Q -> Q -> Bool := Q_cmp int_nonneg_b int_nonneg_b_mul_pos.
Definition Q_ltb : Q -> Q -> Bool := Q_cmp int_pos_b int_pos_b_mul_pos.

Global Instance le_Q : Le Q := fun x y => Q_leb x y = true.
Global Instance lt_Q : Lt Q := fun x y => Q_ltb x y = true.

Global Instance ishprop_le_Q (x y : Q) : IsHProp (x ≤ y).
Proof. unfold le, le_Q; exact _. Qed.

Global Instance ishprop_lt_Q (x y : Q) : IsHProp (x < y).
Proof. unfold lt, lt_Q; exact _. Qed.

Example Q_half_le_two_thirds : frac 1 2 tt ≤ frac 2 3 tt := idpath.
Example Q_half_lt_two_thirds : frac 1 2 tt < frac 2 3 tt := idpath.
Example Q_two_thirds_not_lt_half : Q_ltb (frac 2 3 tt) (frac 1 2 tt) = false := idpath.
Example Q_neg_half_le_zero : frac (- (1 : Int)) 2 tt ≤ 0 := idpath.

(** * 2. Lifting implications from fractions to classes *)

(** "f and g true imply h true" on three rationals is proved on
    fractions: encoded with [implb] it is a path in [Bool], an hProp,
    so quotient induction applies without Funext. *)
Lemma Q_lift3 (f g h : Q -> Q -> Q -> Bool)
  (k : forall q r s : Frac,
      f (of_frac q) (of_frac r) (of_frac s) = true ->
      g (of_frac q) (of_frac r) (of_frac s) = true ->
      h (of_frac q) (of_frac r) (of_frac s) = true)
  : forall x y z : Q, f x y z = true -> g x y z = true -> h x y z = true.
Proof.
  assert (H : forall x y z, implb (f x y z) (implb (g x y z) (h x y z)) = true).
  { srapply Quotient_ind3_hprop. intros q r s.
    apply (snd implb_impl). intro e. apply (snd implb_impl). exact (k q r s e). }
  intros x y z e e'. exact (fst implb_impl (fst implb_impl (H x y z) e) e').
Qed.

Definition Q_lift2 (f g h : Q -> Q -> Bool)
  (k : forall q r : Frac,
      f (of_frac q) (of_frac r) = true -> g (of_frac q) (of_frac r) = true ->
      h (of_frac q) (of_frac r) = true)
  (x y : Q) : f x y = true -> g x y = true -> h x y = true
  := Q_lift3 (fun x y _ => f x y) (fun x y _ => g x y) (fun x y _ => h x y)
       (fun q r _ => k q r) x y x.

(** * 3. The total order *)

Lemma Q_le_refl : forall x : Q, x ≤ x.
Proof.
  srapply Quotient_ind_hprop; intro q. exact (ap int_nonneg_b (frac_diff_self q)).
Qed.

(** [den r] times the difference of [q] and [s] is a combination of
    the two differences through [r], with positive coefficients. *)
Lemma frac_diff_trans (q r s : Frac)
  : frac_den r * frac_diff q s = frac_den q * frac_diff r s + frac_den s * frac_diff q r.
Proof. unfold frac_diff; int_ring. Qed.

Lemma frac_le_trans (q r s : Frac)
  (p : int_nonneg (frac_diff q r)) (p' : int_nonneg (frac_diff r s))
  : int_nonneg (frac_diff q s).
Proof.
  apply (int_nonneg_cancel_pos (frac_den r) _ (frac_den_pos r)).
  refine (transport int_nonneg (frac_diff_trans q r s)^ _).
  apply int_nonneg_add; apply int_nonneg_mul.
  - exact (int_pos_nonneg _ (frac_den_pos q)).
  - exact p'.
  - exact (int_pos_nonneg _ (frac_den_pos s)).
  - exact p.
Qed.

Lemma Q_le_trans : forall x y z : Q, x ≤ y -> y ≤ z -> x ≤ z.
Proof.
  intros x y z.
  refine (Q_lift3 (fun x y _ => Q_leb x y) (fun _ y z => Q_leb y z) (fun x _ z => Q_leb x z)
            _ x y z).
  intros q r s e e'.
  exact (int_nonneg_to_b _ (frac_le_trans q r s (int_nonneg_of_b _ e) (int_nonneg_of_b _ e'))).
Qed.

Lemma frac_le_antisym (q r : Frac)
  (p : int_nonneg (frac_diff q r)) (p' : int_nonneg (frac_diff r q))
  : frac_eq q r.
Proof.
  symmetry. apply (group_eq_of_op_inv (op := plus)).
  exact (int_nonneg_antisym _ p (transport int_nonneg (frac_diff_sym q r) p')).
Qed.

Lemma Q_le_antisym : forall x y : Q, x ≤ y -> y ≤ x -> x = y.
Proof.
  intros x y p p'. apply Q_paths_of_eqb.
  refine (Q_lift2 Q_leb (fun x y => Q_leb y x) Q_eqb _ x y p p').
  intros q r e e'.
  exact (frac_eqb_true q r (frac_le_antisym q r (int_nonneg_of_b _ e) (int_nonneg_of_b _ e'))).
Qed.

Lemma Q_le_total : forall x y : Q, merely ((x ≤ y) + (y ≤ x)).
Proof.
  srapply Quotient_ind2_hprop; intros q r. apply tr.
  destruct (int_nonneg_cases (frac_diff q r)) as [p | n].
  - exact (inl (int_nonneg_to_b _ p)).
  - right.
    exact (int_nonneg_to_b _ (transport int_nonneg (frac_diff_sym q r)^ (int_pos_nonneg _ n))).
Qed.

Global Instance istotalorder_Q : IsTotalOrder Q.
Proof.
  constructor.
  - constructor.
    + constructor.
      * exact _.
      * exact Q_le_refl.
      * exact Q_le_trans.
    + exact Q_le_antisym.
  - exact Q_le_total.
Qed.

(** * 4. The ordered ring *)

Lemma frac_diff_plus_l (x y z : Frac)
  : frac_diff (frac_plus x y) (frac_plus x z) = (frac_den x * frac_den x) * frac_diff y z.
Proof. unfold frac_diff; frac_simpl; int_ring. Qed.

Lemma frac_diff_zero_l (q : Frac) : frac_diff frac_zero q = frac_num q.
Proof. unfold frac_diff; frac_simpl; int_ring. Qed.

Lemma Q_plus_le_l : forall x y z : Q, y ≤ z -> x + y ≤ x + z.
Proof.
  intros x y z p.
  refine (Q_lift3 (fun _ _ _ => true) (fun _ y z => Q_leb y z)
            (fun x y z => Q_leb (x + y) (x + z)) _ x y z idpath p).
  intros q r s _ e.
  refine (int_nonneg_to_b (frac_diff (frac_plus q r) (frac_plus q s)) _).
  refine (transport int_nonneg (frac_diff_plus_l q r s)^ _).
  apply int_nonneg_mul.
  - exact (int_pos_nonneg _ (int_pos_mul _ _ (frac_den_pos q) (frac_den_pos q))).
  - exact (int_nonneg_of_b _ e).
Qed.

Lemma Q_mult_nonneg : forall x y : Q, 0 ≤ x -> 0 ≤ y -> 0 ≤ x * y.
Proof.
  intros x y.
  refine (Q_lift2 (fun x _ => Q_leb 0 x) (fun _ y => Q_leb 0 y) (fun x y => Q_leb 0 (x * y))
            _ x y).
  intros q r e e'.
  refine (int_nonneg_to_b (frac_diff frac_zero (frac_mult q r)) _).
  refine (transport int_nonneg (frac_diff_zero_l _)^ _).
  refine (int_nonneg_mul (frac_num q) (frac_num r) _ _).
  - exact (transport int_nonneg (frac_diff_zero_l q) (int_nonneg_of_b _ e)).
  - exact (transport int_nonneg (frac_diff_zero_l r) (int_nonneg_of_b _ e')).
Qed.

Global Instance isorderedring_Q : IsOrderedRing Q.
Proof.
  constructor.
  - exact _.
  - exact _.
  - exact Q_plus_le_l.
  - exact idpath.
  - exact Q_mult_nonneg.
Qed.
