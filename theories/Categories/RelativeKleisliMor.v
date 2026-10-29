(** A morphism of relative monads [α : T -> T'] on [J : C -> D] gives
    a functor between their Kleisli precategories: the identity on
    objects, sending [k : J a -> T b] to [k · α_b]. The unit law of [α]
    is the identity law of the functor and its bind law the composition
    law.

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, section 2.3
    (page 8) for the Kleisli category; the functor is the relative form
    of the one a monad morphism gives between Kleisli categories.

    Contents:
    1. The Kleisli functor of a morphism

    Layer: Categories.
    Dependencies: Category, Functor, RelativeMonad, RelativeMonadMor,
    RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor RelativeMonad RelativeMonadMor
  RelativeKleisli.

Section RelKleisliMor.

  Context {C D : PreCategory} {J : Functor C D} {T T' : RelMonad J} (α : RelMonadMor T T').

  (** * 1. The Kleisli functor of a morphism *)

  Definition rel_kleisli_mor : Functor (rel_kleisli T) (rel_kleisli T').
  Proof.
    snapply (Build_Functor (rel_kleisli T) (rel_kleisli T') (fun a => rkl (rkl_ob a))
               (fun a b (k : hom (J (rkl_ob a)) (T (rkl_ob b)))
                  => @cat_comp D (cat_hom D) (cat_compm D) _ _ _ k (α.1 (rkl_ob b)))).
    - intro x. exact (relmonadmor_eta α (rkl_ob x)).
    - intros x y z k l.
      change (hom (J (rkl_ob x)) (T (rkl_ob y))) in k.
      change (hom (J (rkl_ob y)) (T (rkl_ob z))) in l.
      change (cat_comp (cat_comp k (r_bind T l)) (α.1 (rkl_ob z))
              = cat_comp (cat_comp k (α.1 (rkl_ob y))) (r_bind T' (cat_comp l (α.1 (rkl_ob z))))).
      exact (assoc' _ _ _ @ ap (cat_comp k) (relmonadmor_bind α l)^ @ assoc _ _ _).
  Defined. (* data: the Example below computes with it *)

  Example rel_kleisli_mor_fmor (a b : C) (k : hom (J a) (T b))
    : @fmor _ _ rel_kleisli_mor (rkl a) (rkl b) k = cat_comp k (α.1 b)
    := idpath.

End RelKleisliMor.
