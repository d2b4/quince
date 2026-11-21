(** The Grothendieck construction of a pseudofunctor [F] on [C] into
    precategories: the objects and morphisms of [Grothendieck] form a
    precategory, its category of elements, with a projection functor to
    [C]. Each law is checked in the fibre, where it comes down to
    cancelling [F]'s comparison isomorphisms that the paths of the base
    bring in, and to the naturality of [F]'s comparisons. A functor
    into a precategory of precategories has the Grothendieck
    construction of its pseudofunctor; the dependent product of such a
    functor, its oplax limit, is the precategory of sections of that
    projection. [Elements], the category of elements of a set-valued
    functor, is the case of discrete fibres, built there directly; the
    comparison between the two is not proved.

    Re-proved from Coq-HoTT Categories.Grothendieck.PseudofunctorToCat
    ([pseudofunctor_to_cat_assoc_helper],
    [pseudofunctor_to_cat_left_identity_helper],
    [pseudofunctor_to_cat_right_identity_helper], [category], [pr1]),
    Categories.Grothendieck.ToCat ([category], [pr1]) and
    Categories.DependentProduct ([dependent_product]); Jason Gross,
    after an answer of Michael Shulman's on MathOverflow (question
    137689) for the dependent product. Coq-HoTT proves each law by
    generalising over every functor and isomorphism in it and moving
    isomorphisms by tactic; here each is a short chain of cancellations
    and naturality squares in the fibre, with [Pseudofunctor]'s
    section 4. The notation [Pi] is left out.

    Contents:
    1. The laws
    2. The precategory and its projection
    3. Functors into a precategory of precategories; the dependent
       product

    Layer: Categories.

    Provenance: Coq-HoTT; module
    HoTT.Categories.Grothendieck.PseudofunctorToCat (the helpers, `category`,
    `pr1`), Grothendieck.ToCat, DependentProduct; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 323 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation
  Iso StrictCategory CatPrecategory SectionCategory Pseudofunctor
  PseudofunctorCat Grothendieck.

Section Laws.

  Context `{Funext} {C : PreCategory} (F : Pseudofunctor C).

  (** * 1. The laws *)

  (** Composition is associative. *)
  Lemma gr_comp_assoc {s d e t : GrothOb F} (m1 : GrothMor F s d) (m2 : GrothMor F d e)
    (m3 : GrothMor F e t)
    : gr_comp m1 (gr_comp m2 m3) = gr_comp (gr_comp m1 m2) m3.
  Proof.
    refine (path_grothmor F _ _ (assoc _ _ _) _).
    rewrite pf_idtomor_assoc. cbn.
    pf_normalise (F (gr_c t)).
    rewrite (comp_cancel (X := F (gr_c t)) _ _ _
               (iso_retr_at (pf_comp F (cat_comp m1.1 m2.1) m3.1) _)).
    rewrite (comp_cancel (X := F (gr_c t)) _ _ _ (fmor_cancel (pf_mor F m3.1) _ _
               (iso_retr_at (pf_comp F m1.1 m2.1) _))).
    apply ap.
    exact (comp_swap _ _ _ _ _ (nt_natural (iso_mor (pf_comp F m2.1 m3.1)) m1.2)).
  Qed.

  (** [F]'s unit is a left and a right unit. *)
  Lemma gr_comp_id_left {s d : GrothOb F} (m : GrothMor F s d) : gr_comp (gr_id s) m = m.
  Proof.
    refine (path_grothmor F _ _ (id_left _) _).
    rewrite pf_idtomor_id_left. cbn.
    pf_normalise (F (gr_c d)).
    reflexivity.
  Qed.

  Lemma gr_comp_id_right {s d : GrothOb F} (m : GrothMor F s d) : gr_comp m (gr_id d) = m.
  Proof.
    refine (path_grothmor F _ _ (id_right _) _).
    rewrite pf_idtomor_id_right. cbn.
    pf_normalise (F (gr_c d)).
    apply ap.
    exact (nt_natural (iso_mor (pf_id F (gr_c d))) m.2).
  Qed.

  (** * 2. The precategory and its projection *)

  (** The category of elements of [F]. *)
  Definition grothendieck : PreCategory.
  Proof.
    refine {| cat_ob := GrothOb F ; cat_hom := GrothMor F ;
              cat_idm := gr_id ; cat_compm := fun _ _ _ => gr_comp |}.
    snapply Build_IsPreCategory.
    - exact _.
    - intros s d m. exact (gr_comp_id_left m).
    - intros s d m. exact (gr_comp_id_right m).
    - intros s d e t m1 m2 m3. exact (gr_comp_assoc m1 m2 m3).
  Defined. (* data: its value is computed with *)

  Example grothendieck_comp (s d e : grothendieck) (m : hom s d) (n : hom d e)
    : cat_comp m n = gr_comp m n := idpath.

  (** The first projection. *)
  Definition grothendieck_pr1 : Functor grothendieck C.
  Proof.
    snapply (Build_Functor grothendieck C gr_c (fun _ _ m => m.1)); intros; reflexivity.
  Defined. (* data: its value is computed with *)

  Example grothendieck_pr1_fmor {s d : grothendieck} (m : hom s d)
    : fmor grothendieck_pr1 m = m.1 := idpath.

  Global Instance isstrict_grothendieck `{IsStrictCategory C} `{forall c, IsStrictCategory (F c)}
    : IsStrictCategory grothendieck
    := istrunc_grothob F 0.

End Laws.

(** * 3. Functors into a precategory of precategories; the dependent
    product *)

Section ToCat.

  Context `{Funext} (P : PreCategory -> Type)
    (HF : forall C D : PreCategory, P C -> P D -> IsHSet (Functor C D))
    {C : PreCategory} (F : Functor C (cat_precategory P HF)).

  (** The Grothendieck construction of a functor, through its
      pseudofunctor. *)
  Definition grothendieck_functor : PreCategory
    := grothendieck (pseudofunctor_of_functor P HF F).

  Definition grothendieck_functor_pr1 : Functor grothendieck_functor C
    := grothendieck_pr1 (pseudofunctor_of_functor P HF F).

  Example grothendieck_functor_fibre (x : grothendieck_functor) : (F (gr_c x)).1 := gr_x x.

  (** The dependent product of [F], its oplax limit: the sections of
      the projection. *)
  Definition dependent_product : PreCategory := section_precategory grothendieck_functor_pr1.

  Example dependent_product_ob
    : cat_ob dependent_product = SectionOfFunctor grothendieck_functor_pr1 := idpath.

End ToCat.
