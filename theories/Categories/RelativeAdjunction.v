(** Relative adjunctions and their relative monads. For [J : C -> D], a
    relative adjunction between [J] and a precategory [E] is a pair of
    functors [L : C -> E] and [R : E -> D] with equivalences
    [φ : hom (L c) e ≃ hom (J c) (R e)] natural in [c] (along [L] and
    [J]) and in [e] (along [R]). It is a relative monad on [J]: the
    object [R (L c)], the unit [φ (1_{L c})] and the Kleisli extension
    [R (φ⁻¹ k)] of [k : J c -> R (L d)]. A relative monad is split by
    a relative adjunction when this relative monad is it
    ([RelSplits]).

    Translated from UniMath CategoryTheory.Adjunctions.Core
    ([are_relative_adjoints]; the module names no author) into the
    Coq-HoTT foundation, as a record like [AdjunctionHom], the two
    naturality laws upstream's. The relative monad of a relative
    adjunction is original, following Altenkirch, Chapman and Uustalu,
    "Monads need not be endofunctors", LMCS 11 (2015), arXiv
    1412.7148v2, Definition 2.9 and Theorem 2.10 (page 7) and the
    definition of a splitting (page 8); the paper's [φ] goes from
    [hom (J c) (R e)] to [hom (L c) e], the inverse of the one here,
    which is UniMath's direction.

    Contents:
    1. Relative adjunctions
    2. The relative monad of a relative adjunction
    3. Splittings

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Adjunctions.Core
    (are_relative_adjoints); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94;
    1008 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor RelativeMonad.

(** * 1. Relative adjunctions *)

Record RelAdjunction {C D E : PreCategory} (J : Functor C D) (L : Functor C E)
  (R : Functor E D) := {
  radj_equiv : forall (c : C) (e : E), hom (L c) e <~> hom (J c) (R e) ;
  radj_pre : forall (c' c : C) (e : E) (f : hom c' c) (g : hom (L c) e),
    radj_equiv c' e (cat_comp (fmor L f) g) = cat_comp (fmor J f) (radj_equiv c e g) ;
  radj_post : forall (c : C) (e e' : E) (g : hom (L c) e) (h : hom e e'),
    radj_equiv c e' (cat_comp g h) = cat_comp (radj_equiv c e g) (fmor R h) }.

Arguments radj_equiv {C D E J L R} _ c e.
Arguments radj_pre {C D E J L R} _ {c' c e} f g.
Arguments radj_post {C D E J L R} _ {c e e'} g h.

Section RelAdj.

  Context {C D E : PreCategory} {J : Functor C D} {L : Functor C E} {R : Functor E D}
    (P : RelAdjunction J L R).

  Local Notation φ := (radj_equiv P).

  Lemma radj_inv_pre {c' c : C} {e : E} (f : hom c' c) (g : hom (J c) (R e))
    : (φ c' e)^-1 (cat_comp (fmor J f) g) = cat_comp (fmor L f) ((φ c e)^-1 g).
  Proof.
    apply (equiv_inj (φ c' e)). rewrite eisretr, radj_pre, eisretr. reflexivity.
  Qed.

  Lemma radj_inv_post {c : C} {e e' : E} (g : hom (J c) (R e)) (h : hom e e')
    : (φ c e')^-1 (cat_comp g (fmor R h)) = cat_comp ((φ c e)^-1 g) h.
  Proof.
    apply (equiv_inj (φ c e')). rewrite eisretr, radj_post, eisretr. reflexivity.
  Qed.

  (** * 2. The relative monad of a relative adjunction *)

  (** Altenkirch, Chapman and Uustalu's Theorem 2.10. *)
  Definition reladj_relmonad : RelMonad J.
  Proof.
    refine (Build_RelMonad C D J (fun c => R (L c)) (fun c => φ c (L c) (cat_id (L c)))
              (fun c d k => fmor R ((φ c (L d))^-1 k)) _ _ _).
    - intros c d k. cbn.
      refine ((radj_post P _ _)^ @ _). rewrite id_left. apply eisretr.
    - intro c. cbn. rewrite eissect. apply fmor_id.
    - intros b c d k l. cbn.
      rewrite <- fmor_comp, radj_inv_post. reflexivity.
  Defined. (* data: its unit and Kleisli extension are computed with *)

  Example reladj_relmonad_eta (c : C)
    : r_eta reladj_relmonad c = φ c (L c) (cat_id (L c))
    := idpath.

  Example reladj_relmonad_bind {c d : C} (k : hom (J c) (R (L d)))
    : r_bind reladj_relmonad k = fmor R ((φ c (L d))^-1 k)
    := idpath.

End RelAdj.

(** * 3. Splittings *)

(** A relative adjunction splits [T] when its relative monad is [T]. *)
Definition RelSplits {C D E : PreCategory} {J : Functor C D} {L : Functor C E}
  {R : Functor E D} (P : RelAdjunction J L R) (T : RelMonad J) : Type
  := reladj_relmonad P = T.

Example relsplits_def {C D E : PreCategory} {J : Functor C D} {L : Functor C E}
  {R : Functor E D} (P : RelAdjunction J L R) (T : RelMonad J)
  : RelSplits P T = (reladj_relmonad P = T)
  := idpath.
