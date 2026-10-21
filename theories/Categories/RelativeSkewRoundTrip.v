(** The correspondence of relative monads and skew-monoids is
    bijective. For [J : A -> C] along which every functor has a
    pointwise left Kan extension, a relative monad taken to its
    skew-monoid in [[A, C]] and back is the same relative monad, since
    [ι k · μ = k*]; a skew-monoid taken to its relative monad and back
    is isomorphic to it in the precategory of skew-monoids, by the
    identity components, since the round trip recovers the functor's
    action only up to a path.

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, Theorem
    3.4 (3) (page 16); the bijection stated as a path one way and an
    isomorphism of skew-monoids the other.

    Contents:
    1. From a relative monad and back
    2. From a skew-monoid and back

    Layer: Categories.
    Dependencies: Category, Functor, NaturalTransformation,
    FunctorCategory, Iso, RelativeMonad, SkewMonoid, PointwiseLan,
    LanSkewMonoidal, RelativeSkewMonoid; Hierarchy Operations,
    Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory Iso
  RelativeMonad SkewMonoid PointwiseLan LanSkewMonoidal RelativeSkewMonoid.

Section RoundTrip.

  Context `{fs : Funext} {A C : PreCategory} (J : Functor A C)
    (L : forall F : Functor A C, PointwiseLan J F).

  Local Notation V := (lan_skewmonoidal J L).
  Local Notation Lan F := (plan_functor (L F)).

  (** * 1. From a relative monad and back *)

  Lemma path_relmonad_bind {ob : A -> C} {e : forall c, hom (J c) (ob c)}
    {b b' : forall c d : A, hom (J c) (ob d) -> hom (ob c) (ob d)} {l1 l2 l3 l1' l2' l3'}
    (q : forall (c d : A) (k : hom (J c) (ob d)), b c d k = b' c d k)
    : Build_RelMonad A C J ob e b l1 l2 l3 = Build_RelMonad A C J ob e b' l1' l2' l3'.
  Proof.
    assert (p : b = b').
    { apply path_forall. intro c. apply path_forall. intro d. apply path_forall. exact (q c d). }
    destruct p.
    destruct (path_ishprop l1 l1'), (path_ishprop l2 l2'), (path_ishprop l3 l3').
    reflexivity.
  Qed.

  Theorem relmonad_skewmonoid_relmonad (T : RelMonad J)
    : skewmonoid_relmonad J L (relmonad_skewmonoid J L T) = T.
  Proof.
    destruct T as [ob e b l1 l2 l3].
    apply path_relmonad_bind. intros c d k.
    exact (plan_in_rm_mult J L (Build_RelMonad A C J ob e b l1 l2 l3) k).
  Qed.

  (** * 2. From a skew-monoid and back *)

  Section SkewRoundTrip.

    Context (M : SkewMonoid V).

    Local Notation T := (skm_ob M).
    Local Notation T' := (relmonad_functor (skewmonoid_relmonad J L M)).

    Definition skm_roundtrip_to : NatTrans T' T.
    Proof.
      srefine (Build_NatTrans A C T' T (fun a => cat_id (T a)) _).
      intros a b f. exact (id_right _ @ skm_lift J L M f @ (id_left _)^).
    Defined. (* data: the identity components of the comparison *)

    Definition skm_roundtrip_from : NatTrans T T'.
    Proof.
      srefine (Build_NatTrans A C T T' (fun a => cat_id (T a)) _).
      intros a b f. exact (id_right _ @ (skm_lift J L M f)^ @ (id_left _)^).
    Defined. (* data: the identity components of the comparison *)

    Lemma skm_roundtrip_to_mult (a : A)
      : cat_comp (rm_mult_at J L (skewmonoid_relmonad J L M) a) (cat_id (T a))
        = cat_comp (cat_comp (plan_map (L T') (L T) skm_roundtrip_to (T a))
                      (plan_fmor (L T) (cat_id (T a)))) (skm_mult M a).
    Proof.
      apply plan_hom_ext. intros b g.
      refine (ap (cat_comp _) (id_right _) @ plan_in_rm_mult J L _ g @ _).
      refine (_ @ ap (fun w => cat_comp _ (cat_comp (cat_comp _ w) _)) (fmor_id (Lan T) (T a))^).
      refine (_ @ ap (fun w => cat_comp _ (cat_comp w _)) (id_right _)^).
      refine (_ @ assoc' _ _ _).
      refine (_ @ ap (fun w => cat_comp w _) (plan_in_map _ _ skm_roundtrip_to g)^).
      exact (ap (fun w => cat_comp w _) (id_left _)^).
    Qed.

    Lemma skm_roundtrip_from_mult (a : A)
      : cat_comp (skm_mult M a) (cat_id (T a))
        = cat_comp (cat_comp (plan_map (L T) (L T') skm_roundtrip_from (T a))
                      (plan_fmor (L T') (cat_id (T a))))
            (rm_mult_at J L (skewmonoid_relmonad J L M) a).
    Proof.
      apply plan_hom_ext. intros b g.
      refine (ap (cat_comp _) (id_right _) @ _).
      refine ((plan_in_rm_mult J L (skewmonoid_relmonad J L M) g)^ @ _).
      refine (_ @ ap (fun w => cat_comp _ (cat_comp (cat_comp _ w) _)) (fmor_id (Lan T') (T a))^).
      refine (_ @ ap (fun w => cat_comp _ (cat_comp w _)) (id_right _)^).
      refine (_ @ assoc' _ _ _).
      refine (_ @ ap (fun w => cat_comp w _) (plan_in_map _ _ skm_roundtrip_from g)^).
      exact (ap (fun w => cat_comp w _) (id_left _)^).
    Qed.

    Definition skm_roundtrip_mor_to
      : SkewMonoidMor V (relmonad_skewmonoid J L (skewmonoid_relmonad J L M)) M.
    Proof.
      refine (skm_roundtrip_to; (_, _)).
      - apply path_nattrans. exact skm_roundtrip_to_mult.
      - apply path_nattrans. intro a. exact (id_right _).
    Defined. (* data: the comparison morphism *)

    Definition skm_roundtrip_mor_from
      : SkewMonoidMor V M (relmonad_skewmonoid J L (skewmonoid_relmonad J L M)).
    Proof.
      refine (skm_roundtrip_from; (_, _)).
      - apply path_nattrans. exact skm_roundtrip_from_mult.
      - apply path_nattrans. intro a. exact (id_right _).
    Defined. (* data: the inverse comparison morphism *)

    (** From a skew-monoid to a relative monad and back is isomorphic
        to the skew-monoid, by the identity components. *)
    Definition skewmonoid_relmonad_skewmonoid
      : Iso (C := skewmonoid_precategory V)
          (relmonad_skewmonoid J L (skewmonoid_relmonad J L M)) M.
    Proof.
      srefine (Build_Iso (skewmonoid_precategory V) _ _ skm_roundtrip_mor_to
                 (Build_IsIso (skewmonoid_precategory V) _ _ _ skm_roundtrip_mor_from _ _)).
      - apply path_skewmonoidmor. apply path_nattrans. intro a. exact (id_left _).
      - apply path_skewmonoidmor. apply path_nattrans. intro a. exact (id_left _).
    Defined. (* data: an isomorphism of skew-monoids *)

    Example skewmonoid_relmonad_skewmonoid_component (a : A)
      : (iso_mor skewmonoid_relmonad_skewmonoid).1 a = cat_id (T a) := idpath.

  End SkewRoundTrip.

End RoundTrip.
