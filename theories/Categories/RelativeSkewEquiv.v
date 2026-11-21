(** Relative monads are the same as skew-monoids. Two skew-monoids are
    equal when a path between their objects gives, through [idtomor], a
    morphism of skew-monoids. The round trip from a skew-monoid to its
    relative monad and back has the same action on objects, and its
    comparison with identity components is such a morphism, so the
    round trip is a path. With Categories/RelativeSkewRoundTrip's path
    the other way, taking a relative monad on [J] to its skew-monoid is
    an equivalence of types, and so it is whenever [A] is small and [C]
    cocomplete, by Categories/LanColimit.
    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, Theorem
    3.4 (3) (page 16): "The above correspondence is bijective", here an
    equivalence of the type of relative monads with the type of
    skew-monoids, where RelativeSkewRoundTrip had an isomorphism of
    skew-monoids one way.
    Contents:
    1. Paths of skew-monoids
    2. The round trip from a skew-monoid is a path
    3. The equivalence
    Layer: Categories.
    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  FunctorPath RelativeMonad SkewMonoidal SkewMonoid PointwiseLan LanSkewMonoidal
  RelativeSkewMonoid RelativeSkewRoundTrip LanColimit.

(** * 1. Paths of skew-monoids *)

(** A path [p] of objects whose [idtomor] is a morphism of
    skew-monoids is a path of skew-monoids. *)
Lemma path_skewmonoid_idtomor {C : PreCategory} {V : SkewMonoidal C} (M M' : SkewMonoid V)
  (p : skm_ob M = skm_ob M') (h : IsSkewMonoidMor V M M' (idtomor p))
  : M = M'.
Proof.
  destruct M as [x u m a1 a2 a3], M' as [x' u' m' b1 b2 b3]. cbn in p. destruct p.
  destruct h as [hm hu]. cbn in hm, hu.
  assert (em : m = m').
  { exact ((id_right _)^ @ hm @ ap (fun w => cat_comp w m') (sk_tensor_mor_id V x x)
           @ id_left _). }
  assert (eu : u = u') by exact ((id_right _)^ @ hu).
  destruct em, eu.
  assert (e1 : a1 = b1) by apply path_ishprop.
  assert (e2 : a2 = b2) by apply path_ishprop.
  assert (e3 : a3 = b3) by apply path_ishprop.
  destruct e1, e2, e3. reflexivity.
Qed.

Section Equiv.

  Context `{fs : Funext} {A C : PreCategory} (J : Functor A C)
    (L : forall F : Functor A C, PointwiseLan J F).

  Local Notation V := (lan_skewmonoidal J L).

(** * 2. The round trip from a skew-monoid is a path *)

  Section SkewRoundTrip.

    Context (M : SkewMonoid V).

    Local Notation T := (skm_ob M).
    Local Notation T' := (relmonad_functor (skewmonoid_relmonad J L M)).

    (** [T'] and [T] agree on objects, and on morphisms by [skm_lift]. *)
    Definition skm_roundtrip_path : T' = T.
    Proof.
      srapply (path_functor T' T (fun a => idpath)).
      intros a b f. exact (id_right _ @ skm_lift J L M f @ (id_left _)^).
    Defined. (* data: transported along in the round trip *)

    Lemma idtomor_skm_roundtrip_path
      : idtomor (A := functor_precategory A C) skm_roundtrip_path = skm_roundtrip_to J L M.
    Proof.
      apply path_nattrans. intro a. exact (idtomor_path_functor T' T _ _ a).
    Qed.

    (** Theorem 3.4 (3), from a skew-monoid: the round trip is the
        skew-monoid itself. *)
    Theorem skewmonoid_relmonad_skewmonoid_path
      : relmonad_skewmonoid J L (skewmonoid_relmonad J L M) = M.
    Proof.
      apply (path_skewmonoid_idtomor (relmonad_skewmonoid J L (skewmonoid_relmonad J L M)) M
               skm_roundtrip_path).
      exact (transport (IsSkewMonoidMor V (relmonad_skewmonoid J L (skewmonoid_relmonad J L M)) M)
               idtomor_skm_roundtrip_path^
               (skm_roundtrip_mor_to J L M).2).
    Qed.

  End SkewRoundTrip.

(** * 3. The equivalence *)

  (** Theorem 3.4 (3): relative monads on [J] and skew-monoids in
      [[A, C]] correspond bijectively. *)
  Definition relmonad_skewmonoid_equiv : RelMonad J <~> SkewMonoid V
    := equiv_adjointify (relmonad_skewmonoid J L) (skewmonoid_relmonad J L)
         skewmonoid_relmonad_skewmonoid_path (relmonad_skewmonoid_relmonad J L).

  Example relmonad_skewmonoid_equiv_unit (T : RelMonad J) (a : A)
    : skm_unit (relmonad_skewmonoid_equiv T) a = r_eta T a := idpath.

  Example relmonad_skewmonoid_equiv_inv_bind (M : SkewMonoid V) {c d : A}
    (k : hom (J c) (skm_ob M d))
    : r_bind (relmonad_skewmonoid_equiv^-1 M) k = cat_comp (plan_in (L (skm_ob M)) k) (skm_mult M d)
    := idpath.

End Equiv.

(** For small [A] and cocomplete [C], where [Lan_J] exists by
    Categories/LanColimit. *)
Definition cocomplete_relmonad_skewmonoid_equiv `{Funext} {A C : PreCategory} (J : Functor A C)
  (cC : Cocomplete C)
  : RelMonad J <~> SkewMonoid (lan_skewmonoidal J (cocomplete_pointwise_lan J cC))
  := relmonad_skewmonoid_equiv J (cocomplete_pointwise_lan J cC).

Example cocomplete_relmonad_skewmonoid_equiv_unit `{Funext} {A C : PreCategory}
  (J : Functor A C) (cC : Cocomplete C) (T : RelMonad J) (a : A)
  : skm_unit (cocomplete_relmonad_skewmonoid_equiv J cC T) a = r_eta T a := idpath.
