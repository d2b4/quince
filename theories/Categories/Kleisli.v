(** The Kleisli precategory of a monad, the Kleisli precategory of
    Categories/RelativeKleisli for the monad as a relative monad along
    the identity. Its objects are those of [C], wrapped so that its
    hom-types do not clash with those of [C]; a morphism from [a] to
    [b] is a morphism [a -> T b] of [C], the identity is [η_a] and [f]
    then [g] is [f · bind g], all by conversion, the laws being the
    relative monad laws. The left Kleisli functor sends [f] to [f · η];
    the right one sends [a] to [T a] and [f] to [bind f]. They are adjoint,
    with unit [η] and counit the identities of [T b], and the monad of
    this adjunction has the functor and the multiplication of [T].

    Translated from UniMath CategoryTheory.Monads.KleisliCategory
    ([bind_comp_η], [Kleisli_precat_monad], [Left_Kleisli_functor],
    [Right_Kleisli_functor], [Kleisli_functors_are_adjoints],
    [Kleisli_adjunction_monad_eq]; Brandon Doherty) into the Coq-HoTT
    foundation; reproved with the adjunction given by unit and counit
    rather than by a natural equivalence of hom-sets, and the
    comparison of monads stated componentwise; the precategory and the
    two functors are those of Categories/RelativeKleisli, where
    upstream proves the precategory laws again.

    Contents:
    1. The Kleisli precategory
    2. The Kleisli functors
    3. The Kleisli adjunction and its monad

    Layer: Categories.
    Dependencies: Category, Functor, NaturalTransformation, Adjunction,
    Monad, RelativeMonad, RelativeKleisli; Hierarchy Operations,
    Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Adjunction Monad
  RelativeMonad RelativeKleisli.

Section Kleisli.

  Context {C : PreCategory} (T : Monad C).

  (** * 1. The Kleisli precategory *)

  (** [T] as a relative monad along the identity: its unit is [η] and
      its extension [bind]. *)
  Definition monad_relmonad : RelMonad (functor_identity C)
    := monad_restrict (functor_identity C) T.

  Definition kleisli : PreCategory := rel_kleisli monad_relmonad.

  Example kleisli_id (a : C) : @cat_id kleisli _ _ (rkl a) = monad_unit T a := idpath.

  Example kleisli_comp (a b c : C) (f : hom a (T b)) (g : hom b (T c))
    : @cat_comp kleisli _ _ (rkl a) (rkl b) (rkl c) f g = cat_comp f (bind T g)
    := idpath.

  (** * 2. The Kleisli functors *)

  Lemma bind_comp_unit {a b : C} (f : hom a b)
    : bind T (cat_comp f (monad_unit T b)) = fmor T f.
  Proof.
    unfold bind. rewrite (fmor_comp T).
    exact (assoc' _ _ _ @ ap (cat_comp _) (monad_law2 T b) @ id_right _).
  Qed.

  Definition kl_mor {a b : C} (f : hom a b) : hom a (T b) := cat_comp f (monad_unit T b).

  Definition kleisli_left : Functor C kleisli := rel_kleisli_left monad_relmonad.

  Example kleisli_left_fmor {a b : C} (f : hom a b) : fmor kleisli_left f = kl_mor f := idpath.

  Definition kleisli_right : Functor kleisli C := rel_kleisli_right monad_relmonad.

  Example kleisli_right_fmor (a b : kleisli) (f : hom a b) : fmor kleisli_right f = bind T f
    := idpath.

  (** * 3. The Kleisli adjunction and its monad *)

  Definition kleisli_unit : NatTrans (functor_identity C) (functor_compose kleisli_left kleisli_right).
  Proof.
    snapply (Build_NatTrans C C (functor_identity C) (functor_compose kleisli_left kleisli_right)
               (monad_unit T)).
    intros a b f. cbn. rewrite bind_comp_unit. exact (nt_natural (monad_unit T) f).
  Defined. (* data: its value is computed with *)

  Lemma bind_id (a : C) : bind T (cat_id (T a)) = monad_mult T a.
  Proof. unfold bind. rewrite (fmor_id T). exact (id_left _). Qed.

  Definition kleisli_counit
    : NatTrans (functor_compose kleisli_right kleisli_left) (functor_identity kleisli).
  Proof.
    snapply (Build_NatTrans kleisli kleisli (functor_compose kleisli_right kleisli_left)
               (functor_identity kleisli) (fun b => @cat_id C _ (cat_idm C) (T (rkl_ob b)))).
    intros a b f. change (cat_comp (cat_comp (bind T f) (monad_unit T (T (rkl_ob b))))
                            (bind T (cat_id (T (rkl_ob b))))
                          = cat_comp (cat_id (T (rkl_ob a))) (bind T f)).
    rewrite bind_id, id_left.
    exact (assoc' _ _ _ @ ap (cat_comp _) (monad_law1 T _) @ id_right _).
  Defined. (* data: its value is computed with *)

  Definition kleisli_adjunction : Adjunction kleisli_left kleisli_right.
  Proof.
    snapply (Build_Adjunction C kleisli _ _ kleisli_unit kleisli_counit).
    - intro a. change (cat_comp (cat_comp (monad_unit T a) (monad_unit T (T a)))
                         (bind T (cat_id (T a))) = monad_unit T a).
      rewrite bind_id.
      exact (assoc' _ _ _ @ ap (cat_comp _) (monad_law1 T a) @ id_right _).
    - intro b. change (cat_comp (monad_unit T (T (rkl_ob b))) (bind T (cat_id (T (rkl_ob b))))
                       = cat_id (T (rkl_ob b))).
      rewrite bind_id. exact (monad_law1 T _).
  Defined. (* data: its value is computed with *)

  Example kleisli_monad_functor (a : C)
    : monad_functor (adjunction_monad kleisli_adjunction) a = T a := idpath.

  Theorem kleisli_monad_mult (a : C)
    : monad_mult (adjunction_monad kleisli_adjunction) a = monad_mult T a.
  Proof. exact (bind_id a). Qed.

End Kleisli.
