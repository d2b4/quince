(** Locators for negations, meets, joins, sums and reciprocals. If
    [x] and [y] have locators then so do [- x], [x ⊓ y] and [x ⊔ y];
    in an Archimedean constructive ordered field so does [x + y]; and
    if [x] has one and is apart from zero, so does its reciprocal.

    Re-proved from Coq-HoTT Analysis.Locator ([locator_minus],
    [locator_meet], [locator_join], [locator_plus],
    [locator_recip_pos], [locator_recip_neg], [locator_recip]; the
    module names no author). Coq-HoTT assumes the
    characterisations [char_plus_left] and [char_plus_right] of [q < x
    + y] and [x + y < r] as section hypotheses; here the two
    inequalities are proved directly from the tight bound.

    Contents:
    1. Inequalities in the field
    2. Negation, meet and join
    3. Sums
    4. Reciprocals

    Layer: Numbers.
    Dependencies: Locator, LocatorBounds, Int, Rationals, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsMinMax,
    RationalsConstructive, RationalsTactic, QPos, OfQConstructive,
    ConstructiveReals, Linarith; Hierarchy Operations, Notations,
    Orders, Apartness, Monoid, Group, Ring, ApartRing, Field,
    ConstructiveField, PseudoOrder, PseudoOrderedRing, LatticeOfOrder,
    ConstructiveOrderedField, OrderedRing, OrderedField; HoTT Basics,
    Types, Truncations.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Group Ring
  ApartRing Field ConstructiveField PseudoOrder PseudoOrderedRing LatticeOfOrder
  ConstructiveOrderedField OrderedRing OrderedField.
From Quince.Numbers Require Import Int Rationals RationalsField RationalsOrder
  RationalsOrderedField RationalsMinMax RationalsConstructive RationalsTactic QPos
  OfQConstructive ConstructiveReals Linarith Locator LocatorBounds.
Local Open Scope hierarchy_scope.

(** * 1. Inequalities in the field *)

Section Inequalities.

  Context {F : Type} `{IsConstructiveOrderedField F}.

  Lemma plus_lt_plus (a b c d : F) (p : a < b) (q : c < d) : a + c < b + d.
  Proof.
    pose proof (pseudo_plus_lt_r a b c p) as h1.
    pose proof (pseudo_ordered_ring_plus_lt_l b c d q) as h2.
    exact (transitivity h1 h2).
  Qed.

  Lemma plus_lt_cancel_r (a b c : F) (p : a + c < b + c) : a < b.
  Proof.
    refine (pseudo_plus_lt_cancel_l c a b _).
    exact (transport (fun w => w < c + b) (abgroup_comm (op := plus) a c)
             (transport (fun w => a + c < w) (abgroup_comm (op := plus) b c) p)).
  Qed.

  Context `{Funext}.

  (** [1 / r] maps to the reciprocal of the image of [r]. *)
  Lemma recip_cof_of_Q_inv (r : Q) (hr : 0 < r) (a : cof_of_Q (F := F) (/ r) ≶ 0)
    : recip (cof_of_Q (/ r)) a = cof_of_Q r.
  Proof.
    symmetry. apply field_recip_unique.
    refine ((cof_of_Q_mult _ _)^ @ _ @ cof_of_Q_one).
    apply ap. refine (cring_mult_comm _ _ @ _). exact (Q_mult_inv r (Q_pos_ne_zero r hr)).
  Qed.

End Inequalities.

Lemma Q_inv_lt (q r : Q) (hq : 0 < q) (p : q < r) : / r < / q.
Proof.
  pose proof (Q_lt_trans _ _ _ hq p) as hr.
  pose proof (Q_mult_lt_l (/ q * / r) q r
                (strict_ordered_ring_mult_pos _ _ (Q_inv_pos q hq) (Q_inv_pos r hr)) p) as h.
  assert (nq : Logic.not (Qeq q 0)).
  { intro e. exact (match Q_pos_ne_zero q hq (Qeq_paths _ _ e) with end). }
  assert (nr : Logic.not (Qeq r 0)).
  { intro e. exact (match Q_pos_ne_zero r hr (Qeq_paths _ _ e) with end). }
  assert (e1 : / q * / r * q = / r) by (q_field; split; assumption).
  assert (e2 : / q * / r * r = / q) by (q_field; split; assumption).
  rewrite e1, e2 in h. exact h.
Qed.

(** * 2. Negation, meet and join *)

Section Lattice.

  Context `{Funext} {F : Type} `{IsConstructiveOrderedField F}.

  Local Lemma neg_lt_neg_Q (q r : Q) (p : q < r) : - r < - q.
  Proof. linarith. Qed.

  (** Locate [x] at [-r < -q]. *)
  Definition locator_neg {x : F} (l : locator x) : locator (- x).
  Proof.
    intros q r p. destruct (l (- r) (- q) (neg_lt_neg_Q q r p)) as [a | b].
    - right. rewrite cof_of_Q_neg in a.
      exact (transport (fun w => - x < w) (group_inv_inv (op := plus) _) (pseudo_lt_neg _ _ a)).
    - left. rewrite cof_of_Q_neg in b.
      exact (transport (fun w => w < - x) (group_inv_inv (op := plus) _) (pseudo_lt_neg _ _ b)).
  Defined. (* data: the choice is computed with *)

  Definition locator_meet {x y : F} (l : locator x) (m : locator y) : locator (x ⊓ y).
  Proof.
    intros q r p. destruct (l q r p) as [a | b].
    - destruct (m q r p) as [a' | b'].
      + exact (inl (lt_meet x y _ a a')).
      + exact (inr (meet_lt_of_lt_r x y _ b')).
    - exact (inr (meet_lt_of_lt_l x y _ b)).
  Defined. (* data: the choice is computed with *)

  Definition locator_join {x y : F} (l : locator x) (m : locator y) : locator (x ⊔ y).
  Proof.
    intros q r p. destruct (l q r p) as [a | b].
    - exact (inl (join_lt_of_lt_l x y _ a)).
    - destruct (m q r p) as [a' | b'].
      + exact (inl (join_lt_of_lt_r x y _ a')).
      + exact (inr (join_lt x y _ b b')).
  Defined. (* data: the choice is computed with *)

End Lattice.

(** * 3. Sums *)

Section Sums.

  Context `{Funext} {F : Type} `{IsConstructiveOrderedField F} (arch : IsCofArchimedean F).

  (** With [ε] half of [r - q] and [u < y < u + ε], locate [x] at
      [q - u < q - u + ε]: [q = (q - u) + u] and
      [r = (q - u + ε) + (u + ε)]. *)
  Definition locator_plus {x y : F} (l : locator x) (m : locator y) : locator (x + y).
  Proof.
    intros q r p.
    pose (e := qpos_half (qpos_diff q r p)).
    destruct (tight_bound arch m e) as [u [uy yu]].
    assert (s : q - u < q - u + e.1).
    { pose proof (e.2 : 0 < e.1). linarith. }
    destruct (l _ _ s) as [a | b].
    - left. pose proof (plus_lt_plus _ _ _ _ a uy) as h.
      assert (eq : cof_of_Q (F := F) (q - u) + cof_of_Q u = cof_of_Q q).
      { refine ((cof_of_Q_plus _ _)^ @ ap cof_of_Q _). q_ring. }
      rewrite eq in h. exact h.
    - right. pose proof (plus_lt_plus _ _ _ _ b yu) as h.
      assert (eq : cof_of_Q (F := F) (q - u + e.1) + cof_of_Q (u + e.1) = cof_of_Q r).
      { refine ((cof_of_Q_plus _ _)^ @ ap cof_of_Q _). cbn. unfold Q_two.
        q_field. exact Q_two_Qneq. }
      rewrite eq in h. exact h.
  Defined. (* data: the choice is computed with *)

End Sums.

(** * 4. Reciprocals *)

Section Reciprocals.

  Context `{Funext} {F : Type} `{IsConstructiveOrderedField F}.

  (** For [q ≤ 0], [q < 1 / x]; for [0 < q], locate [x] at
      [1 / r < 1 / q]. *)
  Definition locator_recip_pos {x : F} (a : x ≶ 0) (px : 0 < x) (l : locator x)
    : locator (recip x a).
  Proof.
    pose proof (cof_recip_pos x a px) as rx.
    intros q r p. destruct (Q_trichotomy q 0) as [[qn | qz] | qp].
    - left. pose proof (cof_of_Q_lt _ _ qn) as h. rewrite cof_of_Q_zero in h.
      exact (transitivity h rx).
    - left. rewrite qz, cof_of_Q_zero. exact rx.
    - pose proof (Q_lt_trans _ _ _ qp p) as rp.
      destruct (l _ _ (Q_inv_lt q r qp p)) as [b | b].
      + right. pose proof (cof_of_Q_pos _ (Q_inv_pos r rp)) as ir.
        pose proof (cof_recip_lt x _ a (lt_apart_flip _ _ ir) ir b) as h.
        rewrite (recip_cof_of_Q_inv r rp) in h. exact h.
      + left. pose proof (cof_of_Q_pos _ (Q_inv_pos q qp)) as iq.
        pose proof (cof_recip_lt _ x (lt_apart_flip _ _ iq) a px b) as h.
        rewrite (recip_cof_of_Q_inv q qp) in h. exact h.
  Defined. (* data: the choice is computed with *)

  (** [1 / x = - (1 / (- x))]. *)
  Definition locator_recip_neg {x : F} (a : x ≶ 0) (nx : x < 0) (l : locator x)
    : locator (recip x a).
  Proof.
    pose (b := field_neg_apart_zero x a).
    pose proof (locator_neg (locator_recip_pos b (pseudo_neg_pos x nx) (locator_neg l))) as l'.
    refine (transport locator _ l').
    exact (ap neg (field_recip_neg x a b) @ group_inv_inv (op := plus) _).
  Defined. (* data: the choice is computed with *)

  Definition locator_recip {x : F} (a : x ≶ 0) (l : locator x) : locator (recip x a).
  Proof.
    destruct (apart_total_lt x 0 a) as [nx | px].
    - exact (locator_recip_neg a nx l).
    - exact (locator_recip_pos a px l).
  Defined. (* data: the choice is computed with *)

End Reciprocals.

(** At [Q], with the locators of rationals. *)
Section Examples.

  Context `{Funext}.
  #[local] Existing Instances recip_Q isconstructiveorderedfield_Q.

  Example locator_plus_Q
    : locator (F := Q) (cof_of_Q (frac 1 2 tt) + cof_of_Q (frac 1 3 tt))
    := locator_plus iscofarchimedean_Q (locator_of_Q _) (locator_of_Q _).

  (** The reciprocal of [2] lies above [0] at [0 < 1]: [q ≤ 0] is
      decided without the locator of [2]. *)
  Example locator_recip_two (a : cof_of_Q (F := Q) 2 ≶ 0)
    : locates_right (F := Q)
        (locator_to_bool (locator_recip_pos a (cof_of_Q_pos 2 idpath) (locator_of_Q 2)))
        (q := 0) (r := 1) idpath = true
    := idpath.

  Example locator_recip_neg_two (a : cof_of_Q (F := Q) (- 2) ≶ 0)
    : locator (F := Q) (recip (cof_of_Q (- 2)) a)
    := locator_recip a (locator_of_Q (- 2)).

  (** At [Q], [-(1/2)] is located below [0] at [-1 < 0], and the meet
      of [1/2] and [2] above [0] at [0 < 1]. *)
  Example locator_neg_half
    : locates_right (F := Q) (locator_to_bool (locator_neg (locator_of_Q (frac 1 2 tt))))
        (q := - 1) (r := 0) idpath = false
    := idpath.

  Example locator_meet_half
    : locates_right (F := Q)
        (locator_to_bool (locator_meet (locator_of_Q (frac 1 2 tt)) (locator_of_Q 2)))
        (q := 0) (r := 1) idpath = true
    := idpath.

  Example locator_join_half
    : locates_right (F := Q)
        (locator_to_bool (locator_join (locator_of_Q (frac 1 2 tt)) (locator_of_Q 2)))
        (q := 0) (r := 1) idpath = true
    := idpath.

End Examples.
