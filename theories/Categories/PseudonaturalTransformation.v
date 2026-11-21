(** Pseudonatural transformations between pseudofunctors. A
    pseudonatural transformation [η] from [F] to [G], pseudofunctors on
    [C], gives a functor [η x : F x -> G x] over each object and, over
    each morphism [f : x -> y], a natural isomorphism comparing
    [F f ; η y] with [η x ; G f]. These isomorphisms respect the
    identities and the composites of [C]: over [1 x] the isomorphism
    followed by [G]'s unit agrees with [F]'s unit, and over [f ; g] it
    agrees with pasting the isomorphisms over [f] and [g], once [F]'s
    and [G]'s comparisons for the composite are applied. Composition is
    diagrammatic throughout. Every pseudofunctor has an identity
    pseudonatural transformation.

    Re-proved from Coq-HoTT Categories.PseudonaturalTransformation.Core
    ([PseudonaturalTransformation]); Jason Gross, after an account by
    Michael Shulman of pseudonatural transformations as a descent
    object. Coq-HoTT states the coherence laws with the inverses of
    [F]'s unit and composition isomorphisms on one side, read
    applicatively; here they are read diagrammatically and those
    inverses are moved to the other side, so each law compares two
    composites of the isomorphisms themselves. The identity
    pseudonatural transformation is added.

    Contents:
    1. Pseudonatural transformations
    2. The identity pseudonatural transformation

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.PseudonaturalTransformation,
    PseudonaturalTransformation.Core; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 230 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  Iso FunctorUnitors Pseudofunctor.

(** * 1. Pseudonatural transformations *)

Section Pseudonatural.

  Context `{Funext} {C : PreCategory}.

  Local Notation FC A B := (functor_precategory A B).

  (** A functor over each object and a coherent natural isomorphism
      over each morphism. *)
  Record PseudonaturalTransformation (F G : Pseudofunctor C) := {
    pt_component :> forall x : C, Functor (F x) (G x) ;
    pt_commutes : forall (x y : C) (f : hom x y),
      @Iso (FC (F x) (G y)) (functor_compose (pf_mor F f) (pt_component y))
        (functor_compose (pt_component x) (pf_mor G f)) ;
    pt_id_coh : forall x : C,
      nattrans_comp
        (nattrans_comp (iso_mor (pt_commutes x x (cat_id x)))
           (pre_whisker (pt_component x) (iso_mor (pf_id G x))))
        (nattrans_id_right (pt_component x))
      = nattrans_comp (post_whisker (iso_mor (pf_id F x)) (pt_component x))
          (nattrans_id_left (pt_component x)) ;
    pt_comp_coh : forall (x y z : C) (f : hom x y) (g : hom y z),
      nattrans_comp
        (nattrans_comp
           (nattrans_comp
              (nattrans_comp
                 (nattrans_comp (post_whisker (iso_mor (pf_comp F f g)) (pt_component z))
                    (nattrans_assoc_inv (pf_mor F f) (pf_mor F g) (pt_component z)))
                 (pre_whisker (pf_mor F f) (iso_mor (pt_commutes y z g))))
              (nattrans_assoc (pf_mor F f) (pt_component y) (pf_mor G g)))
           (post_whisker (iso_mor (pt_commutes x y f)) (pf_mor G g)))
        (nattrans_assoc_inv (pt_component x) (pf_mor G f) (pf_mor G g))
      = nattrans_comp (iso_mor (pt_commutes x z (cat_comp f g)))
          (pre_whisker (pt_component x) (iso_mor (pf_comp G f g))) }.

End Pseudonatural.

Arguments pt_component {_ C F G} _ _.
Arguments pt_commutes {_ C F G} _ {x y} _.
Arguments pt_id_coh {_ C F G} _ _.
Arguments pt_comp_coh {_ C F G} _ {x y z} _ _.

(** * 2. The identity pseudonatural transformation *)

Section Identity.

  Context `{Funext} {C : PreCategory} (F : Pseudofunctor C).

  (** Over [f], the comparison of [F f ; 1] with [1 ; F f] through
      [F f]. *)
  Definition pseudonatural_identity_commutes {x y : C} (f : hom x y)
    : @Iso (functor_precategory (F x) (F y))
        (functor_compose (pf_mor F f) (functor_identity (F y)))
        (functor_compose (functor_identity (F x)) (pf_mor F f))
    := iso_comp (iso_id_right (pf_mor F f)) (iso_inverse (iso_id_left (pf_mor F f))).

  Example pseudonatural_identity_commutes_component {x y : C} (f : hom x y) (a : F x)
    : nt_component (iso_mor (pseudonatural_identity_commutes f)) a
      = cat_comp (cat_id (pf_mor F f a)) (cat_id (pf_mor F f a))
    := idpath.

  (** The identity functor over each object. *)
  Definition pseudonatural_identity : PseudonaturalTransformation F F.
  Proof.
    snrefine (@Build_PseudonaturalTransformation _ C F F (fun x => functor_identity (F x))
                (fun x y f => pseudonatural_identity_commutes f) _ _);
      intros; apply path_nattrans; intro a; cbn;
      repeat first [rewrite fmor_id | rewrite id_left | rewrite id_right]; reflexivity.
  Defined. (* data: its value is computed with *)

  Example pseudonatural_identity_component (x : C)
    : pt_component pseudonatural_identity x = functor_identity (F x) := idpath.

End Identity.
