(** The Kleisli relative adjunction of a relative monad. For a relative
    monad [T] on [J : C -> D], the left Kleisli functor [C -> Kl(T)] and
    the right one [Kl(T) -> D] are relative adjoints, the equivalence
    [hom_{Kl(T)} (c, e) ≃ hom (J c) (T e)] the identity, and the
    relative monad of this relative adjunction is [T]: the Kleisli
    relative adjunction splits [T].

    Translated from UniMath CategoryTheory.Monads.RelativeMonads
    ([rKleisli_functors_are_relative_adjoints]); Benedikt Ahrens, Ralph
    Matthes; into the Coq-HoTT foundation, onto [RelAdjunction]. That it
    splits [T] is original, following Altenkirch, Chapman and Uustalu,
    "Monads need not be endofunctors", LMCS 11 (2015), arXiv
    1412.7148v2, section 2.3 (page 8): "This relative adjunction is a
    splitting."

    Contents:
    1. The Kleisli relative adjunction
    2. It splits the relative monad

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Monads.RelativeMonads
    (rKleisli_functors_are_relative_adjoints); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1178 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor RelativeMonad RelativeKleisli
  RelativeAdjunction.

Section KleisliAdj.

  Context {C D : PreCategory} {J : Functor C D} (T : RelMonad J).

  (** * 1. The Kleisli relative adjunction *)

  Definition kleisli_reladj
    : RelAdjunction J (rel_kleisli_left T) (rel_kleisli_right T).
  Proof.
    snapply Build_RelAdjunction.
    - intros c e. exact equiv_idmap.
    - intros c' c e f g. cbn. exact (r_eta_bind_fmor T f g).
    - intros c e e' g h. reflexivity.
  Defined. (* data: the equivalence is computed with *)

  Example kleisli_reladj_equiv (c : C) (e : rel_kleisli T)
    (g : hom (J c) (T (rkl_ob e)))
    : radj_equiv kleisli_reladj c e g = g
    := idpath.

End KleisliAdj.

(** * 2. It splits the relative monad *)

Theorem kleisli_reladj_splits `{Funext} {C D : PreCategory} {J : Functor C D} (T : RelMonad J)
  : RelSplits (kleisli_reladj T) T.
Proof.
  destruct T as [ob e b l1 l2 l3]. unfold RelSplits.
  apply path_relmonad_bind. intros c d k. reflexivity.
Qed.
