(** Relative monads are skew-monoids. For [J : A -> C] along which
    every functor has a pointwise left Kan extension, a relative monad
    [T] on [J] is a skew-monoid in the skew-monoidal precategory
    [[A, C]] of [LanSkewMonoidal]: its functor, the unit [η : J -> T],
    and the multiplication [μ : Lan T ∘ T -> T] induced by the Kleisli
    extension, [ι k · μ = k*]. Conversely a skew-monoid [(T, η, μ)]
    gives the relative monad with [k* = ι k · μ], whose functor is [T]
    again: [(J f · η)* = T f]. [RelativeSkewRoundTrip] shows the two
    constructions inverse.

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, Theorem
    3.4 (1)-(3) (page 16); the bijection of (3) stated as a path one
    way and an isomorphism of skew-monoids the other, since the round
    trip changes the functor's action up to a path. Theorem 3.5, on
    morphisms, is not ported: Quince's relative monads have no
    morphisms yet.

    Contents:
    1. A relative monad is a skew-monoid
    2. A skew-monoid is a relative monad

    Layer: Categories.
    Dependencies: Category, Functor, NaturalTransformation,
    FunctorCategory, RelativeMonad, SkewMonoidal, SkewMonoid,
    PointwiseLan, LanSkewMonoidal; Hierarchy Operations, Notations; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  RelativeMonad SkewMonoidal SkewMonoid PointwiseLan LanSkewMonoidal.

Section RelativeSkew.

  Context `{fs : Funext} {A C : PreCategory} (J : Functor A C)
    (L : forall F : Functor A C, PointwiseLan J F).

  Local Notation V := (lan_skewmonoidal J L).
  Local Notation Lan F := (plan_functor (L F)).

  (** * 1. A relative monad is a skew-monoid *)

  Section FromRelMonad.

    Context (T : RelMonad J).

    Local Notation TF := (relmonad_functor T).

    Definition rm_bind_cocone (x : A) : LanCocone J TF (T x) (T x).
    Proof.
      srefine (Build_LanCocone J TF (T x) (T x) (fun a g => r_bind T g) _).
      intros a a' h g. exact (r_bind_r_lift T g h)^.
    Defined. (* data: the cocone the multiplication factors *)

    (** [μ_x : Lan T (T x) -> T x], with [ι k · μ = k*]. *)
    Definition rm_mult_at (x : A) : hom (plan_ob (L TF) (T x)) (T x)
      := plan_ext (L TF) (rm_bind_cocone x).

    Lemma plan_in_rm_mult {a x : A} (k : hom (J a) (T x))
      : cat_comp (plan_in (L TF) k) (rm_mult_at x) = r_bind T k.
    Proof. exact (plan_ext_in (L TF) (rm_bind_cocone x) k). Qed.

    Lemma rm_mult_bind {a b : A} (g : hom (J b) (T a))
      : cat_comp (rm_mult_at b) (r_bind T g) = cat_comp (plan_fmor (L TF) (r_bind T g)) (rm_mult_at a).
    Proof.
      apply plan_hom_ext. intros c h.
      refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (plan_in_rm_mult h) @ r_bind_bind T h g @ _).
      refine ((plan_in_rm_mult _)^ @ _).
      exact (ap (fun w => cat_comp w _) (plan_in_fmor (L TF) h _)^ @ assoc' _ _ _).
    Qed.

    Definition rm_mult : NatTrans (lan_tensor J L TF TF) TF.
    Proof.
      srefine (Build_NatTrans A C (lan_tensor J L TF TF) TF rm_mult_at _).
      intros a b f. exact (rm_mult_bind _)^.
    Defined. (* data: the multiplication of the skew-monoid *)

    Example rm_mult_component (x : A) : rm_mult x = rm_mult_at x := idpath.

    Lemma rm_mult_assoc_at (a : A)
      : cat_comp (plan_map (L (lan_tensor J L TF TF)) (L TF) rm_mult (T a)) (rm_mult_at a)
        = cat_comp (cat_comp (lan_assoc J L TF TF (T a)) (plan_fmor (L TF) (rm_mult_at a)))
            (rm_mult_at a).
    Proof.
      apply plan_hom_ext. intros b g.
      refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (plan_in_map _ _ rm_mult g) @ _).
      refine (assoc' _ _ _ @ ap (cat_comp _) (plan_in_rm_mult g) @ rm_mult_bind g @ _ @ assoc' _ _ _).
      refine (ap (fun w => cat_comp w _) _).
      refine (ap (plan_fmor (L TF)) (plan_in_rm_mult g)^ @ fmor_comp (Lan TF) _ _ @ _).
      exact (ap (fun w => cat_comp w _) (plan_in_assoc J L TF TF g)^ @ assoc' _ _ _).
    Qed.

    Lemma rm_unit_mult_at (a : A)
      : cat_comp (plan_map (L J) (L TF) (r_eta_nattrans T) (T a)) (rm_mult_at a)
        = lan_lunit J L (T a).
    Proof.
      apply plan_hom_ext. intros b g.
      refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (plan_in_map _ _ (r_eta_nattrans T) g) @ _).
      refine (assoc' _ _ _ @ ap (cat_comp _) (plan_in_rm_mult g) @ r_eta_bind T g @ _).
      exact (plan_in_lunit J L g)^.
    Qed.

    Lemma rm_mult_unit_at (a : A)
      : cat_comp (cat_comp (plan_in (L TF) (cat_id (J a))) (plan_fmor (L TF) (r_eta T a)))
          (rm_mult_at a)
        = cat_id (T a).
    Proof.
      refine (ap (fun w => cat_comp w _) (plan_in_fmor (L TF) _ _) @ _).
      refine (ap (fun w => cat_comp (plan_in (L TF) w) _) (id_left _) @ _).
      exact (plan_in_rm_mult _ @ r_bind_eta T a).
    Qed.

    Definition relmonad_skewmonoid : SkewMonoid V.
    Proof.
      snapply (Build_SkewMonoid V TF (r_eta_nattrans T) rm_mult).
      - apply path_nattrans. exact rm_mult_assoc_at.
      - apply path_nattrans. exact rm_unit_mult_at.
      - apply path_nattrans. exact rm_mult_unit_at.
    Defined. (* data: the skew-monoid of the syntax computes with it *)

    Example relmonad_skewmonoid_unit (a : A)
      : skm_unit relmonad_skewmonoid a = r_eta T a := idpath.

  End FromRelMonad.

  (** * 2. A skew-monoid is a relative monad *)

  Section FromSkewMonoid.

    Context (M : SkewMonoid V).

    Local Notation T := (skm_ob M).

    (** [k* = ι k · μ]. *)
    Definition skm_bind {c d : A} (k : hom (J c) (T d)) : hom (T c) (T d)
      := cat_comp (plan_in (L T) k) (skm_mult M d).

    Lemma skm_eta_bind {c d : A} (k : hom (J c) (T d))
      : cat_comp (skm_unit M c) (skm_bind k) = k.
    Proof.
      unfold skm_bind.
      refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (plan_in_map _ _ (skm_unit M) k)^ @ _).
      refine (assoc' _ _ _ @ ap (cat_comp _) (ap (fun n : NatTrans _ _ => n d) (skm_unit_mult M)) @ _).
      exact (plan_in_lunit J L k).
    Qed.

    Lemma skm_bind_eta (c : A) : skm_bind (skm_unit M c) = cat_id (T c).
    Proof.
      unfold skm_bind.
      refine (_ @ ap (fun n : NatTrans _ _ => n c) (skm_mult_unit M)). cbn.
      refine (ap (fun w => cat_comp w _) _).
      exact ((plan_in_fmor (L T) _ _ @ ap (plan_in (L T)) (id_left _))^).
    Qed.

    (** [μ · ι l · μ = Lan T (l* ) · μ], from the associativity law. *)
    Lemma skm_mult_in_mult {c d : A} (l : hom (J c) (T d))
      : cat_comp (skm_mult M c) (skm_bind l) = cat_comp (plan_fmor (L T) (skm_bind l)) (skm_mult M d).
    Proof.
      unfold skm_bind.
      refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (plan_in_map _ _ (skm_mult M) l)^ @ _).
      refine (assoc' _ _ _ @ ap (cat_comp _) (ap (fun n : NatTrans _ _ => n d) (skm_mult_assoc M)) @ _).
      cbn. refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (assoc _ _ _) @ _).
      refine (ap (fun w => cat_comp (cat_comp w _) _) (plan_in_assoc J L T T l) @ _).
      exact (ap (fun w => cat_comp w _) (fmor_comp (Lan T) _ _)^).
    Qed.

    Lemma skm_bind_bind {b c d : A} (k : hom (J b) (T c)) (l : hom (J c) (T d))
      : cat_comp (skm_bind k) (skm_bind l) = skm_bind (cat_comp k (skm_bind l)).
    Proof.
      refine (assoc' _ _ _ @ ap (cat_comp _) (skm_mult_in_mult l) @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w _) (plan_in_fmor (L T) k _)).
    Qed.

    Definition skewmonoid_relmonad : RelMonad J.
    Proof.
      snapply (Build_RelMonad A C J (fun a => T a) (fun a => skm_unit M a) (@skm_bind)).
      - intros c d k. exact (skm_eta_bind k).
      - exact skm_bind_eta.
      - intros b c d k l. exact (skm_bind_bind k l).
    Defined. (* data: the round trips compute with it *)

    Example skewmonoid_relmonad_bind {c d : A} (k : hom (J c) (T d))
      : r_bind skewmonoid_relmonad k = cat_comp (plan_in (L T) k) (skm_mult M d) := idpath.

    (** The functor of the relative monad is [T]: [(J f · η)* = T f]. *)
    Lemma skm_lift {a b : A} (f : hom a b) : r_lift skewmonoid_relmonad f = fmor T f.
    Proof.
      change (skm_bind (cat_comp (fmor J f) (skm_unit M b)) = fmor T f).
      unfold skm_bind.
      refine (ap (fun w => cat_comp w _) (plan_in_natural (L T) f _) @ assoc' _ _ _ @ _).
      exact (ap (cat_comp _) (skm_bind_eta b) @ id_right _).
    Qed.

  End FromSkewMonoid.

End RelativeSkew.
