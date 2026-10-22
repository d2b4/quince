(** Locators. A locator for an element [x] of a constructive ordered
    field chooses, for every pair of rationals [q < r], one of
    [q < x] or [x < r]; cotransitivity says only that one of them
    merely holds. The two-sided form [LocatorBool] answers each pair
    with a boolean that guarantees [q < x] when true and [x < r] when
    false; the two forms are equivalent. The rationals have locators
    (two different ones), and every element has one under excluded
    middle.

    Re-proved from Coq-HoTT Analysis.Locator ([locator], [locator'],
    [all_reals_locators], [locator_left], [locator_second],
    [locator_locator'], [locator'_locator], [equiv_locator_locator'],
    [nltqx_locates_left], [ltxq_locates_left], [nltxr_locates_right],
    [ltrx_locates_right]; the module names no author) onto the Quince
    tower:
    the field is an [IsConstructiveOrderedField] with the rationals
    mapped in by [cof_of_Q], not a [Cast] from an abstract [Rationals]
    type, and [locator'] answers in [Bool] rather than in decidable
    propositions.

    Contents:
    1. Locators and their two-sided form
    2. Locators of rationals
    3. Locators under excluded middle

    Layer: Numbers.
    Dependencies: Int, Rationals, RationalsOrder, RationalsOrderedField, RationalsMinMax,
    RationalsConstructive, OfQConstructive; Hierarchy
    Operations, Notations, Orders, Apartness, Monoid, Group, Ring,
    ApartRing, Field, ConstructiveField, PseudoOrder,
    PseudoOrderedRing, LatticeOfOrder, ConstructiveOrderedField; HoTT
    Basics, Types, Truncations, ExcludedMiddle.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Group Ring
  ApartRing Field ConstructiveField PseudoOrder PseudoOrderedRing LatticeOfOrder
  ConstructiveOrderedField.
From Quince.Numbers Require Import Int Rationals RationalsOrder RationalsOrderedField
  RationalsMinMax RationalsConstructive OfQConstructive.
Local Open Scope hierarchy_scope.

(** * 1. Locators and their two-sided form *)

Section Locators.

  Context {F : Type} `{IsConstructiveOrderedField F}.

  Definition locator (x : F) : Type
    := forall q r : Q, q < r -> (cof_of_Q q < x) + (x < cof_of_Q r).

  Record LocatorBool (x : F) := {
    locates_right : forall q r : Q, q < r -> Bool ;
    locates_right_true : forall (q r : Q) (p : q < r),
      locates_right q r p = true -> cof_of_Q q < x ;
    locates_right_false : forall (q r : Q) (p : q < r),
      locates_right q r p = false -> x < cof_of_Q r }.

  Arguments locates_right {x} _ {q r} _.
  Arguments locates_right_true {x} _ {q r} _ _.
  Arguments locates_right_false {x} _ {q r} _ _.

  Context {x : F}.

  Definition locator_to_bool (l : locator x) : LocatorBool x.
  Proof.
    refine (Build_LocatorBool x
              (fun q r p => match l q r p with inl _ => true | inr _ => false end) _ _).
    - intros q r p. destruct (l q r p) as [a | b]; intro e.
      + exact a.
      + exact (Empty_rec (false_ne_true e)).
    - intros q r p. destruct (l q r p) as [a | b]; intro e.
      + exact (Empty_rec (true_ne_false e)).
      + exact b.
  Defined. (* data: the boolean answers are computed with *)

  Definition locator_of_bool (l : LocatorBool x) : locator x.
  Proof.
    intros q r p.
    generalize (locates_right_true l p) (locates_right_false l p).
    destruct (locates_right l p); intros t f.
    - exact (inl (t idpath)).
    - exact (inr (f idpath)).
  Defined. (* data: the choice is computed with *)

  Lemma locator_of_bool_to_bool `{Funext} (l : locator x)
    : locator_of_bool (locator_to_bool l) = l.
  Proof.
    apply path_forall; intro q. apply path_forall; intro r. apply path_forall; intro p.
    unfold locator_of_bool, locator_to_bool; cbn.
    destruct (l q r p); reflexivity.
  Qed.

  Local Definition issig_locatorbool
    : { f : forall q r : Q, q < r -> Bool &
        { _ : forall (q r : Q) (p : q < r), f q r p = true -> cof_of_Q q < x &
          forall (q r : Q) (p : q < r), f q r p = false -> x < cof_of_Q r } }
      <~> LocatorBool x
    := ltac:(issig).

  Lemma locator_to_bool_of_bool `{Funext} (l : LocatorBool x)
    : locator_to_bool (locator_of_bool l) = l.
  Proof.
    apply (equiv_inj issig_locatorbool^-1). apply path_sigma_hprop; cbn.
    apply path_forall; intro q. apply path_forall; intro r. apply path_forall; intro p.
    unfold locator_of_bool.
    destruct l as [f t u]; cbn. generalize (t q r p) (u q r p). destruct (f q r p); reflexivity.
  Qed.

  Definition equiv_locator_bool `{Funext} : locator x <~> LocatorBool x
    := equiv_adjointify locator_to_bool locator_of_bool
         locator_to_bool_of_bool locator_of_bool_to_bool.

  (** What the boolean says when one side is known to fail or hold. *)
  Lemma locates_right_false_of_not_lt (l : LocatorBool x) {q r : Q} (p : q < r)
    (n : ~ (cof_of_Q q < x))
    : locates_right l p = false.
  Proof.
    generalize (locates_right_true l p). destruct (locates_right l p); intro t.
    - exact (Empty_rec (n (t idpath))).
    - reflexivity.
  Qed.

  Lemma locates_right_false_of_lt (l : LocatorBool x) {q r : Q} (p : q < r)
    (h : x < cof_of_Q q)
    : locates_right l p = false.
  Proof.
    apply locates_right_false_of_not_lt. intro h'.
    exact (pseudo_order_antisym _ _ (h, h')).
  Qed.

  Lemma locates_right_true_of_not_lt (l : LocatorBool x) {q r : Q} (p : q < r)
    (n : ~ (x < cof_of_Q r))
    : locates_right l p = true.
  Proof.
    generalize (locates_right_false l p). destruct (locates_right l p); intro f.
    - reflexivity.
    - exact (Empty_rec (n (f idpath))).
  Qed.

  Lemma locates_right_true_of_lt (l : LocatorBool x) {q r : Q} (p : q < r)
    (h : cof_of_Q r < x)
    : locates_right l p = true.
  Proof.
    apply locates_right_true_of_not_lt. intro h'.
    exact (pseudo_order_antisym _ _ (h, h')).
  Qed.

End Locators.

Arguments locates_right {F _ _ _ _ _ _ _ _ _ _ _ _ x} _ {q r} _.
Arguments locates_right_true {F _ _ _ _ _ _ _ _ _ _ _ _ x} _ {q r} _ _.
Arguments locates_right_false {F _ _ _ _ _ _ _ _ _ _ _ _ x} _ {q r} _ _.

(** * 2. Locators of rationals *)

Section Rationals.

  Context `{Funext} {F : Type} `{IsConstructiveOrderedField F}.

  (** Compare [q] with [s]. *)
  Definition locator_of_Q (s : Q) : locator (cof_of_Q (F := F) s).
  Proof.
    intros q r p. destruct (Q_trichotomy q s) as [[qs | e] | sq].
    - exact (inl (cof_of_Q_lt q s qs)).
    - exact (inr (cof_of_Q_lt s r (transport (fun w => w < r) e p))).
    - exact (inr (cof_of_Q_lt s r (Q_lt_trans s q r sq p))).
  Defined. (* data: the choice is computed with *)

  (** Compare [s] with [r]. *)
  Definition locator_of_Q_upper (s : Q) : locator (cof_of_Q (F := F) s).
  Proof.
    intros q r p. destruct (Q_trichotomy s r) as [[sr | e] | rs].
    - exact (inr (cof_of_Q_lt s r sr)).
    - exact (inl (cof_of_Q_lt q s (transport (fun w => q < w) e^ p))).
    - exact (inl (cof_of_Q_lt q s (Q_lt_trans q r s p rs))).
  Defined. (* data: the choice is computed with *)

End Rationals.

Section RationalExamples.

  Context `{Funext}.
  #[local] Existing Instances recip_Q isconstructiveorderedfield_Q.

  (** At [1/2] with [0 < 1] the first locator says [0 < 1/2] and the
      second [1/2 < 1]: an element has many locators. *)
  Example locator_of_Q_half
    : locates_right (F := Q) (locator_to_bool (locator_of_Q (frac 1 2 tt)))
        (q := 0) (r := 1) idpath = true
    := idpath.

  Example locator_of_Q_upper_half
    : locates_right (F := Q) (locator_to_bool (locator_of_Q_upper (frac 1 2 tt)))
        (q := 0) (r := 1) idpath = false
    := idpath.

End RationalExamples.

(** * 3. Locators under excluded middle *)

(** If [q < x] fails, then [x ≤ q < r]. *)
Definition locator_lem `{Funext} `{ExcludedMiddle} {F : Type} `{IsConstructiveOrderedField F}
  (x : F) : locator x.
Proof.
  intros q r p. destruct (LEM (cof_of_Q q < x) _) as [a | n].
  - exact (inl a).
  - exact (inr (pseudo_le_lt_trans _ _ _ (not_lt_le_flip _ _ n) (cof_of_Q_lt q r p))).
Defined. (* data: a locator is data, not a proposition *)
