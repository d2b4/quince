(** The rationals as an ordered field: the strict order
    [isstrictorder_Q], the strictly ordered ring
    [isstrictorderedring_Q] with x < y iff x ≤ y and not y ≤ x as a
    Boolean identity, decidable trichotomy [Q_trichotomy] computed from
    the tests, the ordered field [isorderedfield_Q], and the tight
    apartness of decidable paths. No axiom: every law is lifted from
    fractions through RationalsOrder's [Q_lift3].

    Original. The statement list is Hierarchy/OrderedRing; the fraction
    identities are closed by [int_ring].

    Contents:
    1. The strict order
    2. The strictly ordered ring
    3. Trichotomy and the ordered field; apartness; the instances
       of the files below, exported

    Layer: Numbers.
    Dependencies: Int, IntOrder, IntRing, IntSign, Rationals,
    RationalsRing, RationalsField, RationalsOrder, Hierarchy
    Operations, Notations, Orders, Apartness, Monoid, Ring, Field,
    OrderedRing, HoTT Basics, Types, Truncations, Colimits.Quotient,
    Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Group Ring Field
  OrderedRing.
From Quince.Numbers Require Import Int IntOrder IntRing IntSign Rationals RationalsRing
  RationalsField RationalsOrder.
Local Open Scope hierarchy_scope.
Local Set Universe Minimization ToSet.

(** * 1. The strict order *)

Lemma Q_ltb_self : forall x : Q, Q_ltb x x = false.
Proof.
  srapply Quotient_ind_hprop; intro q. exact (ap int_pos_b (frac_diff_self q)).
Qed.

Definition Q_lt_irrefl (x : Q) (e : x < x) : Empty := true_ne_false (e^ @ Q_ltb_self x).

Lemma frac_lt_trans (q r s : Frac)
  (p : int_pos (frac_diff q r)) (p' : int_pos (frac_diff r s))
  : int_pos (frac_diff q s).
Proof.
  apply (int_pos_cancel_pos (frac_den r) _ (frac_den_pos r)).
  refine (transport int_pos (frac_diff_trans q r s)^ _).
  apply int_pos_add; apply int_pos_mul.
  - exact (frac_den_pos q).
  - exact p'.
  - exact (frac_den_pos s).
  - exact p.
Qed.

Lemma Q_lt_trans : forall x y z : Q, x < y -> y < z -> x < z.
Proof.
  intros x y z.
  refine (Q_lift3 (fun x y _ => Q_ltb x y) (fun _ y z => Q_ltb y z) (fun x _ z => Q_ltb x z)
            _ x y z).
  intros q r s e e'.
  exact (int_pos_to_b _ (frac_lt_trans q r s (int_pos_of_b _ e) (int_pos_of_b _ e'))).
Qed.

Global Instance isstrictorder_Q : IsStrictOrder Q.
Proof.
  constructor.
  - exact _.
  - exact Q_lt_irrefl.
  - exact Q_lt_trans.
Qed.

(** * 2. The strictly ordered ring *)

Lemma Q_ltb_iff : forall x y : Q, Q_ltb x y = andb (Q_leb x y) (negb (Q_leb y x)).
Proof.
  srapply Quotient_ind2_hprop; intros q r.
  change (int_pos_b (frac_diff q r)
          = andb (int_nonneg_b (frac_diff q r)) (negb (int_nonneg_b (frac_diff r q)))).
  refine (int_pos_b_iff (frac_diff q r) @ _).
  exact (ap (fun w => andb (int_nonneg_b (frac_diff q r)) (negb (int_nonneg_b w)))
           (frac_diff_sym q r)^).
Qed.

Lemma andb_negb_iff (a b : Bool)
  : (andb a (negb b) = true) <-> ((a = true) * (b = true -> Empty)).
Proof.
  destruct a, b; split.
  - intro e. elim (false_ne_true e).
  - intros [_ n]. elim (n idpath).
  - intros _. exact (idpath, false_ne_true).
  - intros _. reflexivity.
  - intro e. elim (false_ne_true e).
  - intros [e _]. elim (false_ne_true e).
  - intro e. elim (false_ne_true e).
  - intros [e _]. elim (false_ne_true e).
Qed.

Definition Q_lt_iff (x y : Q) : (x < y) <-> ((x ≤ y) * (~ (y ≤ x)))
  := transport (fun w => (w = true) <-> ((Q_leb x y = true) * (Q_leb y x = true -> Empty)))
       (Q_ltb_iff x y)^ (andb_negb_iff (Q_leb x y) (Q_leb y x)).

Lemma frac_diff_mult_l (x y z : Frac)
  : frac_diff (frac_mult x y) (frac_mult x z) = (frac_num x * frac_den x) * frac_diff y z.
Proof. unfold frac_diff; frac_simpl; int_ring. Qed.

Lemma frac_diff_mult_r (x y z : Frac)
  : frac_diff (frac_mult y x) (frac_mult z x) = (frac_num x * frac_den x) * frac_diff y z.
Proof. unfold frac_diff; frac_simpl; int_ring. Qed.

Lemma Q_mult_lt_l : forall x y z : Q, 0 < x -> y < z -> x * y < x * z.
Proof.
  intros x y z.
  refine (Q_lift3 (fun x _ _ => Q_ltb 0 x) (fun _ y z => Q_ltb y z)
            (fun x y z => Q_ltb (x * y) (x * z)) _ x y z).
  intros q r s e e'.
  refine (int_pos_to_b (frac_diff (frac_mult q r) (frac_mult q s)) _).
  refine (transport int_pos (frac_diff_mult_l q r s)^ _).
  apply int_pos_mul.
  - exact (int_pos_mul _ _ (transport int_pos (frac_diff_zero_l q) (int_pos_of_b _ e))
             (frac_den_pos q)).
  - exact (int_pos_of_b _ e').
Qed.

Lemma Q_mult_lt_r : forall x y z : Q, 0 < x -> y < z -> y * x < z * x.
Proof.
  intros x y z.
  refine (Q_lift3 (fun x _ _ => Q_ltb 0 x) (fun _ y z => Q_ltb y z)
            (fun x y z => Q_ltb (y * x) (z * x)) _ x y z).
  intros q r s e e'.
  refine (int_pos_to_b (frac_diff (frac_mult r q) (frac_mult s q)) _).
  refine (transport int_pos (frac_diff_mult_r q r s)^ _).
  apply int_pos_mul.
  - exact (int_pos_mul _ _ (transport int_pos (frac_diff_zero_l q) (int_pos_of_b _ e))
             (frac_den_pos q)).
  - exact (int_pos_of_b _ e').
Qed.

Global Instance isstrictorderedring_Q : IsStrictOrderedRing Q.
Proof.
  constructor.
  - exact _.
  - exact _.
  - exact Q_lt_iff.
  - exact idpath.
  - exact Q_mult_lt_l.
  - exact Q_mult_lt_r.
Qed.

(** * 3. Trichotomy and the ordered field *)

Lemma Q_trichotomy_b : forall x y : Q, orb (Q_ltb x y) (orb (Q_eqb x y) (Q_ltb y x)) = true.
Proof.
  srapply Quotient_ind2_hprop; intros q r.
  change (orb (int_pos_b (frac_diff q r)) (orb (frac_eqb q r) (int_pos_b (frac_diff r q))) = true).
  destruct (int_sign_cases (frac_diff q r)) as [[p | e] | n].
  - exact (ap (fun w => orb w _) (int_pos_to_b _ p)).
  - refine (ap (fun w => orb _ (orb w _))
             (frac_eqb_true q r (group_eq_of_op_inv (op := plus) _ _ e)^) @ _).
    destruct (int_pos_b (frac_diff q r)); reflexivity.
  - refine (ap (fun w => orb _ (orb _ w))
              (int_pos_to_b _ (transport int_pos (frac_diff_sym q r)^ n)) @ _).
    destruct (int_pos_b (frac_diff q r)), (frac_eqb q r); reflexivity.
Qed.

Definition Q_trichotomy (x y : Q) : ((x < y) + (x = y)) + (y < x).
Proof.
  unfold lt, lt_Q. generalize (Q_trichotomy_b x y). generalize (Q_paths_of_eqb x y).
  destruct (Q_ltb x y); [intros _ _; exact (inl (inl idpath)) |].
  destruct (Q_eqb x y); [intros ep _; exact (inl (inr (ep idpath))) |].
  destruct (Q_ltb y x); intros _ h.
  - exact (inr idpath).
  - elim (false_ne_true h).
Defined. (* data: its value is computed with *)

Example Q_trichotomy_computes : Q_trichotomy (frac 1 2 tt) (frac 2 3 tt) = inl (inl idpath)
  := idpath.

Global Instance isorderedfield_Q : IsOrderedField Q.
Proof.
  constructor.
  - exact _.
  - exact _.
  - exact Q_trichotomy.
Qed.

Global Instance apart_Q : Apart Q := apart_decidable.

Definition istightapart_Q `{Funext} : IsTightApart Q := istightapart_decidable.

(** The instances of [RationalsRing], [RationalsField] and
    [RationalsOrder], exported again from here. Coq-HoTT sets [Loose
    Hint Behavior "Strict"], so a [Global Instance] of a file that is
    required but not imported is not used; with these, importing this
    file is enough for [linarith] and for the ring and field
    structures at [Q]. *)
#[export] Existing Instances isabgroup_plus_Q iscommutativemonoid_mult_Q
  iscommutativering_Q decidablepaths_Q inv_Q isdecfield_Q le_Q lt_Q
  ishprop_le_Q ishprop_lt_Q istotalorder_Q isorderedring_Q.

(** The ordered-ring lemmas of the hierarchy apply to [Q]. *)
Example Q_plus_lt_r (x y z : Q) (p : x < y) : x + z < y + z
  := strict_ordered_ring_plus_lt_r x y z p.
