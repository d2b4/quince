(** Pseudo-orders: the constructive strict total orders. A pseudo-order
    is a strict order [<] over a tight apartness such that no two
    elements are each below the other, [<] is cotransitive ([x < y]
    gives, for any [z], merely [x < z] or [z < y]), and two elements are
    apart exactly when one is below the other. It is then a strict
    order, and its negation is transitive and antisymmetric. A full
    pseudo-order adds an order [≤] with [x ≤ y] exactly when not
    [y < x]; [≤] is then a partial order, stable under double negation,
    [<] implies [≤], the two mix in transitivity, and [x < y] exactly
    when [x ≤ y] and [x ≶ y]. These are the orders of the reals of
    HoTT Book chapter 11, where trichotomy is not available.

    Re-proved from Coq-HoTT Classes.interfaces.orders ([PseudoOrder],
    [FullPseudoOrder]) and Classes.orders.orders (the [pseudo_order]
    and [full_pseudo_order] sections: [apart_total_lt],
    [pseudo_order_lt_apart], [pseudo_order_lt_apart_flip],
    [not_lt_apart_lt_flip], [pseudoorder_strictorder], [nlt_trans],
    [nlt_antisymm], [not_lt_le_flip], [fullpseudo_partial],
    [fullpseudo_fullpartial], [le_stable]; the modules name no author)
    onto the Quince tower: property classes over [Apart], [Lt] and [Le],
    on Quince's [IsTightApart], [IsStrictOrder] and [IsPartialOrder];
    the mixed transitivities [pseudo_lt_le_trans] and
    [pseudo_le_lt_trans] are stated here for pseudo-orders.

    Contents:
    1. Pseudo-orders [IsPseudoOrder]
    2. A pseudo-order is a strict order
    3. Full pseudo-orders [IsFullPseudoOrder]
    4. The partial order, and mixed transitivity
    5. An example on [Unit]

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Classes.interfaces.orders,
    Classes.orders.orders; commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    762 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness.
Local Open Scope hierarchy_scope.

(** * 1. Pseudo-orders *)

Class IsPseudoOrder (A : Type) `{Apart A, Lt A} := {
  pseudo_order_apart :: IsTightApart A ;
  pseudo_order_mere :: forall x y : A, IsHProp (x < y) ;
  pseudo_order_antisym : forall x y : A, ~ ((x < y) * (y < x)) ;
  pseudo_order_cotrans : forall x y : A, x < y -> forall z : A, merely ((x < z) + (z < y)) ;
  pseudo_order_apart_iff : forall x y : A, x ≶ y <-> (x < y) + (y < x) }.

Global Instance ishprop_ispseudoorder `{Funext} {A : Type} `{Apart A, Lt A}
  : IsHProp (IsPseudoOrder A).
Proof.
  apply hprop_allpath. intros [a m s c i] [a' m' s' c' i'].
  destruct (path_ishprop a a'), (path_ishprop m m'), (path_ishprop s s'),
    (path_ishprop c c').
  assert (forall x y : A, IsHProp ((x < y) + (y < x))).
  { intros x y. apply ishprop_sum; [exact _ | exact _ |]. intros p q. exact (s x y (p, q)). }
  destruct (path_ishprop i i'). reflexivity.
Qed.

Section PseudoOrderLemmas.

  Context {A : Type} `{IsPseudoOrder A}.

  Definition apart_total_lt (x y : A) (a : x ≶ y) : (x < y) + (y < x)
    := fst (pseudo_order_apart_iff x y) a.

  Definition lt_apart (x y : A) (p : x < y) : x ≶ y
    := snd (pseudo_order_apart_iff x y) (inl p).

  Definition lt_apart_flip (x y : A) (p : x < y) : y ≶ x
    := snd (pseudo_order_apart_iff y x) (inr p).

  Lemma not_lt_apart_lt_flip (x y : A) (n : ~ (x < y)) (a : x ≶ y) : y < x.
  Proof. destruct (apart_total_lt x y a) as [p | p]; [elim (n p) | exact p]. Qed.

  (** * 2. A pseudo-order is a strict order *)

  Global Instance isstrictorder_pseudoorder : IsStrictOrder A.
  Proof.
    constructor.
    - exact _.
    - intros x p. exact (pseudo_order_antisym x x (p, p)).
    - intros x y z p q. refine (Trunc_rec _ (pseudo_order_cotrans x y p z)).
      intros [r | r]; [exact r | elim (pseudo_order_antisym y z (q, r))].
  Qed.

  Lemma nlt_trans (x y z : A) (p : ~ (x < y)) (q : ~ (y < z)) : ~ (x < z).
  Proof.
    intro r. refine (Trunc_rec _ (pseudo_order_cotrans x z r y)).
    intros [s | s]; [exact (p s) | exact (q s)].
  Qed.

  Lemma nlt_antisym (x y : A) (p : ~ (x < y)) (q : ~ (y < x)) : x = y.
  Proof.
    apply tight_apart. intro a. destruct (apart_total_lt x y a) as [r | r]; auto.
  Qed.

End PseudoOrderLemmas.

(** * 3. Full pseudo-orders *)

Class IsFullPseudoOrder (A : Type) `{Apart A, Le A, Lt A} := {
  fullpseudo_pseudo :: IsPseudoOrder A ;
  fullpseudo_le_mere :: forall x y : A, IsHProp (x ≤ y) ;
  le_iff_not_lt_flip : forall x y : A, x ≤ y <-> ~ (y < x) }.

Global Instance ishprop_isfullpseudoorder `{Funext} {A : Type} `{Apart A, Le A, Lt A}
  : IsHProp (IsFullPseudoOrder A).
Proof.
  apply hprop_allpath. intros [p m i] [p' m' i'].
  destruct (path_ishprop p p'), (path_ishprop m m'), (path_ishprop i i'). reflexivity.
Qed.

Section FullPseudoOrderLemmas.

  Context {A : Type} `{IsFullPseudoOrder A}.

  Definition not_lt_le_flip (x y : A) (n : ~ (y < x)) : x ≤ y := snd (le_iff_not_lt_flip x y) n.

  Definition le_not_lt_flip (x y : A) (p : x ≤ y) : ~ (y < x) := fst (le_iff_not_lt_flip x y) p.

  (** * 4. The partial order, and mixed transitivity *)

  Global Instance ispartialorder_fullpseudo : IsPartialOrder A.
  Proof.
    constructor; [constructor |].
    - exact _.
    - intro x. apply not_lt_le_flip. exact (irreflexivity x).
    - intros x y z p q. apply not_lt_le_flip.
      exact (nlt_trans z y x (le_not_lt_flip y z q) (le_not_lt_flip x y p)).
    - intros x y p q. exact (nlt_antisym x y (le_not_lt_flip y x q) (le_not_lt_flip x y p)).
  Qed.

  Lemma lt_le (x y : A) (p : x < y) : x ≤ y.
  Proof. apply not_lt_le_flip. intro q. exact (pseudo_order_antisym x y (p, q)). Qed.

  Lemma pseudo_le_lt_trans (x y z : A) (p : x ≤ y) (q : y < z) : x < z.
  Proof.
    refine (Trunc_rec _ (pseudo_order_cotrans y z q x)).
    intros [r | r]; [elim (le_not_lt_flip x y p r) | exact r].
  Qed.

  Lemma pseudo_lt_le_trans (x y z : A) (p : x < y) (q : y ≤ z) : x < z.
  Proof.
    refine (Trunc_rec _ (pseudo_order_cotrans x y p z)).
    intros [r | r]; [exact r | elim (le_not_lt_flip y z q r)].
  Qed.

  Lemma le_stable (x y : A) (nn : ~ ~ (x ≤ y)) : x ≤ y.
  Proof.
    apply not_lt_le_flip. intro p. apply nn. intro q. exact (le_not_lt_flip x y q p).
  Qed.

  Lemma lt_iff_le_apart (x y : A) : x < y <-> (x ≤ y) * (x ≶ y).
  Proof.
    split.
    - intro p. exact (lt_le x y p, lt_apart x y p).
    - intros [p a]. apply (not_lt_apart_lt_flip y x).
      + exact (le_not_lt_flip x y p).
      + exact (symmetry _ _ a).
  Qed.

End FullPseudoOrderLemmas.

(** * 5. An example on [Unit] *)

Section Examples.

  #[local] Instance apart_unit' : Apart Unit := fun _ _ => Empty.
  #[local] Instance lt_unit' : Lt Unit := fun _ _ => Empty.
  #[local] Instance le_unit' : Le Unit := fun _ _ => Unit.

  Example isfullpseudoorder_unit : IsFullPseudoOrder Unit.
  Proof.
    constructor; [constructor | exact _ |].
    - constructor; [constructor |].
      + intros x y. exact _.
      + intros x e. exact e.
      + intros x y e. exact e.
      + intros x y e. elim e.
      + intros [] [] _. reflexivity.
    - exact _.
    - intros x y [p _]. exact p.
    - intros x y p. elim p.
    - intros x y. split; [intro e; elim e | intros [e | e]; exact e].
    - intros x y. split; [intros _ e; exact e | intros _; exact tt].
  Qed.

End Examples.
