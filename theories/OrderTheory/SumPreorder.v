(** Coproducts of preorders: the binary sum, where elements of
    different summands are incomparable, and the sum indexed by a set,
    where [(a; y) ⊑ (a'; y')] needs [a = a'] and the transport of [y]
    below [y'].  Inclusions and copairings are monotone.

    Translated from UniMath.OrderTheory.Posets.PosetSum
    (Niels van der Weide) into the Coq-HoTT foundation.  Upstream works
    with partial orders on sets; here the relations are defined on
    preorders, with antisymmetry as a separate lemma, as DCPOs.v
    expects; the bundled orders ([coproduct_PartialOrder],
    [coproduct_set_PartialOrder]) and bundled monotone maps
    ([inl_monotone_function], [set_in_monotone_function] and the
    like) are not built.  These are the order halves of
    BinarySumDCPO.v and SumDCPO.v.

    Contents:
    1. The binary sum relation [sum_rel]
    2. Monotone inclusions and copairing for the binary sum
    3. The set-indexed sum relation [sigma_rel]
    4. Monotone inclusions and copairing for the set-indexed sum

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.Posets.PosetSum; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 225 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.

(** * 1. The binary sum relation *)

Definition sum_rel {X Y : Type} (RX : Relation X) (RY : Relation Y)
  : Relation (X + Y) :=
  fun a b =>
    match a, b with
    | inl x, inl x' => RX x x'
    | inr y, inr y' => RY y y'
    | _, _ => Empty
    end.

Section SumRel.

  Context {X Y : Type} {RX : Relation X} {RY : Relation Y}.
  Context `{!PreOrder RX} `{!PreOrder RY}.

  Global Instance preorder_sum_rel : PreOrder (sum_rel RX RY).
  Proof.
    constructor.
    - intros [x | y]; cbn; exact (reflexivity _).
    - intros [x1 | y1] [x2 | y2] [x3 | y3] p q; cbn in *;
        try destruct p; try destruct q; exact (transitivity p q).
  Qed.

  Global Instance ishprop_sum_rel
      `{forall x y, IsHProp (RX x y)} `{forall x y, IsHProp (RY x y)}
      (a b : X + Y) : IsHProp (sum_rel RX RY a b).
  Proof.
    destruct a as [x | y], b as [x' | y']; exact _.
  Qed.

  Lemma antisymm_sum_rel
      (HX : forall x x', RX x x' -> RX x' x -> x = x')
      (HY : forall y y', RY y y' -> RY y' y -> y = y')
      (a b : X + Y) : sum_rel RX RY a b -> sum_rel RX RY b a -> a = b.
  Proof.
    destruct a as [x | y], b as [x' | y']; intros p q; cbn in *; try destruct p.
    - exact (ap inl (HX x x' p q)).
    - exact (ap inr (HY y y' p q)).
  Qed.

  (** * 2. Monotone inclusions and copairing *)

  Definition inl_monotone {x x' : X} (p : RX x x')
    : sum_rel RX RY (inl x) (inl x') := p.

  Definition inr_monotone {y y' : Y} (p : RY y y')
    : sum_rel RX RY (inr y) (inr y') := p.

  Definition copair {Z : Type} (f : X -> Z) (g : Y -> Z) : X + Y -> Z :=
    fun a => match a with inl x => f x | inr y => g y end.

  Lemma copair_monotone {Z : Type} {RZ : Relation Z} {f : X -> Z} {g : Y -> Z}
      (Hf : forall x x', RX x x' -> RZ (f x) (f x'))
      (Hg : forall y y', RY y y' -> RZ (g y) (g y'))
      (a b : X + Y) (p : sum_rel RX RY a b) : RZ (copair f g a) (copair f g b).
  Proof.
    destruct a as [x | y], b as [x' | y']; cbn in *; try destruct p.
    - exact (Hf x x' p).
    - exact (Hg y y' p).
  Qed.

End SumRel.

(** * 3. The set-indexed sum relation *)

Definition sigma_rel {A : Type} {Y : A -> Type} (R : forall a, Relation (Y a))
  : Relation { a : A & Y a } :=
  fun u v => { p : u.1 = v.1 & R v.1 (transport Y p u.2) v.2 }.

Section SigmaRel.

  Context {A : Type} {Y : A -> Type} (R : forall a, Relation (Y a)).
  Context `{forall a, PreOrder (R a)}.

  (** Transport along a path in the index preserves the relation. *)
  Definition transport_rel {a a' : A} (p : a = a') {y y' : Y a} (q : R a y y')
    : R a' (transport Y p y) (transport Y p y').
  Proof.
    destruct p. exact q.
  Defined. (* data: its value is computed with *)

  Global Instance preorder_sigma_rel : PreOrder (sigma_rel R).
  Proof.
    constructor.
    - intros [a y]. exists idpath. cbn. exact (reflexivity y).
    - intros [a y] [a' y'] [a'' y''] [p q] [p' q']. cbn in *.
      exists (p @ p').
      refine (transport (fun z => R a'' z y'') (transport_pp Y p p' y)^ _).
      exact (transitivity (transport_rel p' q) q').
  Qed.

  Global Instance ishprop_sigma_rel `{IsHSet A} `{forall a y y', IsHProp (R a y y')}
      (u v : { a : A & Y a }) : IsHProp (sigma_rel R u v).
  Proof.
    unfold sigma_rel. exact _.
  Qed.

  Lemma antisymm_sigma_rel `{IsHSet A}
      (HR : forall a (y y' : Y a), R a y y' -> R a y' y -> y = y')
      (u v : { a : A & Y a }) : sigma_rel R u v -> sigma_rel R v u -> u = v.
  Proof.
    destruct u as [a y], v as [a' y']. intros [p q] [p' q']. cbn in *.
    destruct p. cbn in q.
    assert (r : idpath = p') by apply path_ishprop.
    destruct r. cbn in q'.
    exact (path_sigma' Y idpath (HR a y y' q q')).
  Qed.

  (** * 4. Monotone inclusions and copairing *)

  Definition sigma_in_monotone (a : A) {y y' : Y a} (q : R a y y')
    : sigma_rel R (a; y) (a; y') := (idpath; q).

  Lemma sigma_copair_monotone {Z : Type} {RZ : Relation Z} {f : forall a, Y a -> Z}
      (Hf : forall a y y', R a y y' -> RZ (f a y) (f a y'))
      (u v : { a : A & Y a }) (p : sigma_rel R u v) : RZ (f u.1 u.2) (f v.1 v.2).
  Proof.
    destruct u as [a y], v as [a' y'], p as [p q]. cbn in *.
    destruct p. exact (Hf a y y' q).
  Qed.

End SigmaRel.
