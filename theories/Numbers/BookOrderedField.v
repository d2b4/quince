(** The ordered fields of the HoTT Book's Definition 11.2.7, and every
    constructive ordered field one of them. The Book lists, for a set
    with [0], [1], [+], [-], [*], min, max and mere relations [≤], [<]
    and [#] (here [≶]): (i) a commutative ring with unit; (ii) [x]
    invertible exactly when [x # 0]; (iii) a lattice for [≤], min and
    max; (iv) [<] transitive, irreflexive and weakly linear; (v) [#]
    irreflexive, symmetric and cotransitive; (vi) [≤] the negation of
    the flipped [<], [#] the disjunction of the two strict orders, the
    mixed transitivities, [+] preserving and reflecting [≤] and [<],
    multiplication by a nonnegative element preserving [≤] and by a
    positive one preserving and reflecting [<], a positive sum having
    a positive summand, and [0 < 1]. [IsBookOrderedField] is that list,
    one field per clause; every [IsConstructiveOrderedField] (the
    Coq-HoTT axioms that Hierarchy/ConstructiveOrderedField takes) is
    one, under [Funext], which the Book's "set" needs. The rationals
    are the Example.

    Original. HoTT Book, first edition (current online build),
    Definition 11.2.7, p. 380, rendered 2026-11-12, statement only;
    the Book proves none of the clauses for a general field. Each
    clause is stated as the Book lists it, with three readings: a
    disjunction [∨] is the mere one, [merely (_ + _)], as in the
    Book's logic (section 3.7); "invertible" in (ii) is a [y] with
    [x * y = 1], untruncated, which Remark 11.2.5 says is the same
    (that type is a proposition in a ring that is a set); and the
    conjunction [x ≤ y ∧ 0 ≤ z] is two curried hypotheses. The
    converse, an [IsConstructiveOrderedField] from the Book's list,
    is not proved: it needs a reciprocal built from (ii) and the
    strong extensionality of [+] and [*], which the list does not
    state.

    Contents:
    1. The Book's ordered fields [IsBookOrderedField]
    2. Its clauses in a constructive ordered field
    3. Every constructive ordered field is one
    4. The rationals

    Layer: Numbers.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Ring ApartRing
  Field PseudoOrder PseudoOrderedRing LatticeOfOrder ConstructiveOrderedField.
From Quince.Numbers Require Import Rationals RationalsOrderedField RationalsMinMax
  RationalsConstructive.
Local Open Scope hierarchy_scope.

(** * 1. The Book's ordered fields *)

(** Definition 11.2.7, clause by clause; the Book's [#] is [≶]. *)
Class IsBookOrderedField (F : Type)
  `{Plus F, Mult F, Zero F, One F, Neg F, Apart F, Le F, Lt F, Meet F, Join F} := {
  bof_set :: IsHSet F ;
  bof_le_mere :: forall x y : F, IsHProp (x ≤ y) ;
  bof_lt_mere :: forall x y : F, IsHProp (x < y) ;
  bof_apart_mere :: forall x y : F, IsHProp (x ≶ y) ;
  (* (i) *)
  bof_cring :: IsCommutativeRing F ;
  (* (ii) *)
  bof_invertible_iff_apart : forall x : F, {y : F & x * y = 1} <-> x ≶ 0 ;
  (* (iii) *)
  bof_lattice :: IsLatticeOrder F ;
  (* (iv) *)
  bof_lt_trans : forall x y z : F, x < y -> y < z -> x < z ;
  bof_lt_irrefl : forall x : F, ~ (x < x) ;
  bof_lt_weakly_linear : forall x y z : F, x < y -> merely ((x < z) + (z < y)) ;
  (* (v) *)
  bof_apart_irrefl : forall x : F, ~ (x ≶ x) ;
  bof_apart_symm : forall x y : F, x ≶ y -> y ≶ x ;
  bof_apart_cotrans : forall x y z : F, x ≶ y -> merely ((x ≶ z) + (y ≶ z)) ;
  (* (vi) *)
  bof_le_iff_not_lt : forall x y : F, x ≤ y <-> ~ (y < x) ;
  bof_apart_iff_lt : forall x y : F, x ≶ y <-> merely ((x < y) + (y < x)) ;
  bof_le_iff_plus : forall x y z : F, x ≤ y <-> x + z ≤ y + z ;
  bof_lt_iff_plus : forall x y z : F, x < y <-> x + z < y + z ;
  bof_pos_plus : forall x y : F, 0 < x + y -> merely ((0 < x) + (0 < y)) ;
  bof_lt_le_trans : forall x y z : F, x < y -> y ≤ z -> x < z ;
  bof_le_lt_trans : forall x y z : F, x ≤ y -> y < z -> x < z ;
  bof_le_mult : forall x y z : F, x ≤ y -> 0 ≤ z -> x * z ≤ y * z ;
  bof_lt_iff_mult : forall x y z : F, 0 < z -> (x < y <-> x * z < y * z) ;
  bof_zero_lt_one : (0 : F) < 1 }.

(** * 2. Its clauses in a constructive ordered field *)

Section BookClauses.

  Context {F : Type} `{IsConstructiveOrderedField F}.

  (** Clause (ii): an element with an inverse is apart from [0], since
      [x * y ≶ 0] gives [x ≶ 0]; the reciprocal is the inverse. *)
  Lemma cof_invertible_iff_apart (x : F) : {y : F & x * y = 1} <-> x ≶ 0.
  Proof.
    split.
    - intros [y p]. apply (mult_apart_zero_l x y).
      exact (transport (fun w => w ≶ 0) p^ field_nontrivial).
    - intro a. exact (recip x a; field_mult_recip x a).
  Qed.

  (** Clause (iv), weak linearity, is the pseudo-order's cotransitivity. *)
  Lemma cof_lt_weakly_linear (x y z : F) (p : x < y) : merely ((x < z) + (z < y)).
  Proof.
    exact (pseudo_order_cotrans x y p z).
  Qed.

  (** Clause (v), cotransitivity, in the Book's orientation. *)
  Lemma cof_apart_cotrans (x y z : F) (a : x ≶ y) : merely ((x ≶ z) + (y ≶ z)).
  Proof.
    refine (Trunc_functor (-1) (functor_sum idmap _) (apart_cotransitive x y a z)).
    exact (apart_symmetric z y).
  Qed.

  Lemma cof_apart_iff_lt (x y : F) : x ≶ y <-> merely ((x < y) + (y < x)).
  Proof.
    split.
    - intro a. exact (tr (apart_total_lt x y a)).
    - apply Trunc_rec. intros [p | p]; [exact (lt_apart x y p) | exact (lt_apart_flip y x p)].
  Qed.

  Lemma cof_plus_lt_cancel_r (x y z : F) (p : x + z < y + z) : x < y.
  Proof.
    apply (pseudo_plus_lt_cancel_l z).
    refine (transport (fun w => w < _) (abgroup_comm (op := plus) x z) _).
    exact (transport (fun w => _ < w) (abgroup_comm (op := plus) y z) p).
  Qed.

  Lemma cof_le_iff_plus (x y z : F) : x ≤ y <-> x + z ≤ y + z.
  Proof.
    split; intro p; apply not_lt_le_flip; intro q.
    - exact (le_not_lt_flip x y p (cof_plus_lt_cancel_r y x z q)).
    - exact (le_not_lt_flip _ _ p (pseudo_plus_lt_r y x z q)).
  Qed.

  Lemma cof_lt_iff_plus (x y z : F) : x < y <-> x + z < y + z.
  Proof.
    split; [exact (pseudo_plus_lt_r x y z) | exact (cof_plus_lt_cancel_r x y z)].
  Qed.

  (** A positive sum has a positive summand: cotransitivity at [x]. *)
  Lemma cof_pos_plus (x y : F) (p : 0 < x + y) : merely ((0 < x) + (0 < y)).
  Proof.
    refine (Trunc_functor (-1) (functor_sum idmap _) (pseudo_order_cotrans 0 (x + y) p x)).
    intro q. apply (pseudo_plus_lt_cancel_l x).
    exact (transport (fun w => w < _) (monoid_unit_r (op := plus) x)^ q).
  Qed.

  (** Multiplication by a positive element reflects [<]: [x * z ≶ y * z]
      gives [x ≶ y], and [y < x] would give [y * z < x * z]. *)
  Lemma cof_mult_lt_cancel_r (x y z : F) (pz : 0 < z) (p : x * z < y * z) : x < y.
  Proof.
    assert (a : x ≶ y).
    { refine (Trunc_rec _ (apartring_mult_ext x z y z (lt_apart _ _ p))).
      intros [b | b]; [exact b | elim (apart_irreflexive z b)]. }
    destruct (apart_total_lt x y a) as [q | q]; [exact q | ].
    elim (pseudo_order_antisym _ _ (p, pseudo_mult_lt_r z y x pz q)).
  Qed.

  (** Multiplication by a nonnegative element preserves [≤]: from
      [y * z < x * z], [(x - y) * z] is positive, so [z ≶ 0] and [z] is
      positive, and [y ≶ x] with [x ≤ y] gives [x < y]. *)
  Lemma cof_le_mult (x y z : F) (p : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z.
  Proof.
    apply not_lt_le_flip. intro q.
    assert (d : 0 < (x - y) * z).
    { refine (transport (fun w => _ < w) _ (fst (pseudo_lt_minus_pos _ _) q)).
      exact ((ring_distr_r _ _ _ @ ap (plus (x * z)) (ring_neg_mult_l y z))^). }
    assert (pz : 0 < z).
    { destruct (apart_total_lt z 0 (mult_apart_zero_r _ _ (lt_apart_flip _ _ d))) as [r | r].
      - elim (le_not_lt_flip 0 z hz r).
      - exact r. }
    exact (le_not_lt_flip x y p (cof_mult_lt_cancel_r y x z pz q)).
  Qed.

  Lemma cof_lt_iff_mult (x y z : F) (pz : 0 < z) : x < y <-> x * z < y * z.
  Proof.
    split; [exact (pseudo_mult_lt_r z x y pz) | exact (cof_mult_lt_cancel_r x y z pz)].
  Qed.

End BookClauses.

(** * 3. Every constructive ordered field is one *)

Theorem isbookorderedfield_cof `{Funext} {F : Type}
  `{IsConstructiveOrderedField F} : IsBookOrderedField F.
Proof.
  constructor; try exact _.
  - exact cof_invertible_iff_apart.
  - intros x y z. exact (transitivity (R := lt)).
  - intros x p. exact (pseudo_order_antisym x x (p, p)).
  - exact cof_lt_weakly_linear.
  - intros x p. exact (apart_ne x x p idpath).
  - exact (symmetry (R := apart)).
  - exact cof_apart_cotrans.
  - exact le_iff_not_lt_flip.
  - exact cof_apart_iff_lt.
  - exact cof_le_iff_plus.
  - exact cof_lt_iff_plus.
  - exact cof_pos_plus.
  - exact pseudo_lt_le_trans.
  - exact pseudo_le_lt_trans.
  - exact cof_le_mult.
  - exact cof_lt_iff_mult.
  - exact cof_zero_lt_one.
Qed.
#[export] Existing Instance isbookorderedfield_cof.

(** * 4. The rationals *)

(** The rationals are an ordered field in the Book's sense. *)
Example isbookorderedfield_Q `{Funext}
  : @IsBookOrderedField Q _ _ _ _ _ apart_Q _ _ Q_meet Q_join
  := @isbookorderedfield_cof _ Q _ _ _ _ _ _ recip_Q _ _ _ _ isconstructiveorderedfield_Q.
