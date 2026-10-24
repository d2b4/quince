(** Rational multiples of located elements, and two bounds for
    products, over any constructive ordered field. A locator moves
    along a path with its answer still computing; [c z] is located from
    [z] for every rational [c], by its sign; a product of positive
    elements lies above the product of rationals below them and below
    that of rationals above them; and
    [(z + a) (w + c) = z w + (c z + (a w + a c))]. Numbers/LocatorTimes
    builds the locator of a product on these.

    Original (Coq-HoTT `Analysis.Locator`, whose `locator_times` is
    aborted, for the statement only).

    Contents:
    1. A ring identity and two product bounds
    2. Rational multiples
    3. Examples

    Layer: Numbers.
    Dependencies: Int, Rationals, RationalsField, RationalsOrder,
    RationalsOrderedField, RationalsMinMax, RationalsConstructive,
    RationalsTactic, QPos, OfQConstructive, ConstructiveReals, Linarith,
    Locator, LocatorBounds, LocatorArith, Hierarchy Operations,
    Notations, Orders, Apartness, Monoid, Group, Ring, ApartRing, Field,
    ConstructiveField, PseudoOrder, PseudoOrderedRing, LatticeOfOrder,
    ConstructiveOrderedField, OrderedRing, OrderedField; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Group Ring
  ApartRing Field ConstructiveField PseudoOrder PseudoOrderedRing LatticeOfOrder
  ConstructiveOrderedField OrderedRing OrderedField.
From Quince.Numbers Require Import Int Rationals RationalsField RationalsOrder
  RationalsOrderedField RationalsMinMax RationalsConstructive RationalsTactic QPos
  OfQConstructive ConstructiveReals Linarith Locator LocatorBounds LocatorArith.
Local Open Scope hierarchy_scope.

(** * 1. A ring identity and two product bounds *)

Section Scale.

  Context {F : Type} `{IsConstructiveOrderedField F}.

  Lemma mult_shift (z w a c : F) : (z + a) * (w + c) = z * w + (c * z + (a * w + a * c)).
  Proof.
    refine (ring_distr_r _ _ _ @ _).
    refine (ap011 plus (ring_distr_l _ _ _) (ring_distr_l _ _ _) @ _).
    refine ((sg_assoc (op := plus) _ _ _)^ @ ap (plus _) _).
    exact (ap (fun t => t + _) (cring_mult_comm _ _)).
  Qed.

  Lemma mult_pos (x y : F) (px : 0 < x) (py : 0 < y) : 0 < x * y.
  Proof.
    exact (transport (fun t => t < x * y) (ring_mult_0_r x) (pseudo_mult_lt_l x 0 y px py)).
  Qed.

  Context `{Funext}.

  (** A rational below [x > 0], not negative, times one below [y > 0]
      lies below [x * y]. *)
  Lemma cof_mult_lt_mult (u v : Q) (x y : F) (hu : 0 ≤ u) (px : 0 < x) (py : 0 < y)
    (ux : cof_of_Q u < x) (vy : cof_of_Q v < y) : cof_of_Q (u * v) < x * y.
  Proof.
    rewrite cof_of_Q_mult. destruct (Q_trichotomy 0 u) as [[pu | e] | nu].
    - pose proof (cof_of_Q_pos u pu) as pu'.
      exact (transitivity (pseudo_mult_lt_l _ _ _ pu' vy) (pseudo_mult_lt_r _ _ _ py ux)).
    - destruct e. rewrite cof_of_Q_zero, ring_mult_0_l. exact (mult_pos x y px py).
    - exact (Empty_rec (Q_lt_irrefl _ (Q_le_lt_trans _ _ _ hu nu))).
  Qed.

  Lemma mult_lt_cof_mult (u v : Q) (x y : F) (px : 0 < x) (py : 0 < y)
    (xu : x < cof_of_Q u) (yv : y < cof_of_Q v) : x * y < cof_of_Q (u * v).
  Proof.
    rewrite cof_of_Q_mult.
    exact (transitivity (pseudo_mult_lt_l _ _ _ px yv)
             (pseudo_mult_lt_r _ _ _ (transitivity py yv) xu)).
  Qed.

  Lemma Q_mult_div_cancel (c q : Q) (pc : 0 < c) : c * (q / c) = q.
  Proof.
    q_field. intro h. exact (match Q_pos_ne_zero _ pc (Qeq_paths _ _ h) with end).
  Qed.

  (** * 2. Rational multiples *)

  (** A locator moves along a path; only the proofs of its two answers
      are transported, so the answer itself still computes. *)
  Definition locator_transport {x x' : F} (e : x = x') (l : locator x) : locator x'
    := fun q r p => match l q r p with
                    | inl a => inl (transport _ e a)
                    | inr b => inr (transport (fun w => w < cof_of_Q r) e b)
                    end.

  (** With [c > 0], locate [z] at [q / c < r / c]. *)
  Definition locator_scale_pos (c : Q) (pc : 0 < c) {z : F} (l : locator z)
    : locator (cof_of_Q c * z).
  Proof.
    intros q r p. pose proof (Q_mult_lt_r _ _ _ (Q_inv_pos c pc) p) as s.
    pose proof (cof_of_Q_pos c pc) as pc'.
    destruct (l _ _ s) as [a | b].
    - left. pose proof (pseudo_mult_lt_l _ _ _ pc' a) as h.
      rewrite <- cof_of_Q_mult, (Q_mult_div_cancel c q pc) in h; exact h.
    - right. pose proof (pseudo_mult_lt_l _ _ _ pc' b) as h.
      rewrite <- cof_of_Q_mult, (Q_mult_div_cancel c r pc) in h; exact h.
  Defined. (* data: the choice is computed with *)

  (** A negative multiple is the negation of a positive one, and the
      zero multiple is the rational [0]. *)
  Definition locator_scale (c : Q) {z : F} (l : locator z) : locator (cof_of_Q c * z).
  Proof.
    destruct (Q_trichotomy c 0) as [[nc | e] | pc].
    - assert (pc : 0 < - c) by linarith.
      assert (e : - (cof_of_Q (- c) * z) = cof_of_Q c * z).
      { rewrite cof_of_Q_neg, ring_neg_mult_l. exact (group_inv_inv (op := plus) _). }
      exact (locator_transport e (locator_neg (locator_scale_pos (- c) pc l))).
    - destruct e^. refine (locator_transport _ (locator_of_Q 0)).
      exact (cof_of_Q_zero @ (ring_mult_0_l z)^ @ ap (fun t => t * z) cof_of_Q_zero^).
    - exact (locator_scale_pos c pc l).
  Defined. (* data: the choice is computed with *)

End Scale.

(** * 3. Examples *)

Section Examples.

  Context `{Funext}.
  #[local] Existing Instances recip_Q isconstructiveorderedfield_Q.

  (** At [Q], [3 * (1/2)] is located above [1] at [1 < 2]. *)
  Example locator_scale_three_half
    : locates_right (F := Q) (locator_to_bool (locator_scale 3 (locator_of_Q (frac 1 2 tt))))
        (q := 1) (r := 2) idpath = true
    := idpath.

  (** Moving a locator along a path keeps its answer: [1/2] is above
      [0] at [0 < 1]. *)
  Example locator_transport_half
    : locates_right (F := Q)
        (locator_to_bool (locator_transport idpath (locator_of_Q (frac 1 2 tt))))
        (q := 0) (r := 1) idpath = true
    := idpath.

  (** [2 * (1/2)] is below [2] at [3/2 < 2]. *)
  Example locator_scale_pos_two_half
    : locates_right (F := Q)
        (locator_to_bool (locator_scale_pos 2 idpath (locator_of_Q (frac 1 2 tt))))
        (q := frac 3 2 tt) (r := 2) idpath = false
    := idpath.

End Examples.
