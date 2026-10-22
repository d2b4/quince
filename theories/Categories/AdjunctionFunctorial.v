(** Taking adjoints is functorial. On functors [D → C] equipped with a
    left adjoint, sending [G] with [F ⊣ G] to the pair [(F, G)] is a
    functor into pairs of functors [(C → D)ᵒᵖ × (D → C)] carrying an
    adjunction: a transformation [G ⇒ G'] acts on the left adjoints by
    its conjugate [F' ⇒ F]. Dually for functors [C → D] equipped with a
    right adjoint, into [(C → D) × (D → C)ᵒᵖ].

    Re-proved from Coq-HoTT Categories.Adjoint.Functorial.Core
    ([left_functor_nondep], [right_functor_nondep]); Jason Gross. The
    categories are full subcategories over a family on objects
    ([SigmaCategory.full_subcategory]), Coq-HoTT's [sig_obj]; the
    action on morphisms is [AdjunctionConjugate.conjugate_left] or
    [conjugate_right], and the functor laws are the conjugates' identity
    and composition laws.

    Contents:
    1. The left adjoint as a functor
    2. The right adjoint as a functor

    Layer: Categories.
    Dependencies: Category, Functor, NaturalTransformation, FunctorCategory, ProdCategory,
    SigmaCategory, Adjunction, AdjunctionConjugate; HoTT Basics, Types.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  ProdCategory SigmaCategory Adjunction AdjunctionConjugate.

Section AdjointFunctor.

  Context `{Funext} (C D : PreCategory).

(** * 1. The left adjoint as a functor *)

  Definition left_adjoint_functor
    : Functor (full_subcategory (functor_precategory D C)
                 (fun G => {F : Functor C D & Adjunction F G}))
        (full_subcategory (prod_precategory (opposite (functor_precategory C D))
                             (functor_precategory D C))
           (fun FG => Adjunction (fst FG) (snd FG))).
  Proof.
    snapply Build_Functor.
    - intro X. exact ((X.2.1, X.1); X.2.2).
    - intros X Y T. exact (conjugate_left X.2.2 Y.2.2 T, T).
    - intro X. apply path_prod'; [exact (conjugate_left_id X.2.2) | reflexivity].
    - intros X Y Z T T'.
      apply path_prod'; [exact (conjugate_left_comp X.2.2 Y.2.2 Z.2.2 T T') | reflexivity].
  Defined. (* data: its value is computed with *)

  Example left_adjoint_functor_fobj (G : Functor D C) (F : Functor C D) (A : Adjunction F G)
    : (left_adjoint_functor (G; (F; A))).1 = (F, G) := idpath.

(** * 2. The right adjoint as a functor *)

  Definition right_adjoint_functor
    : Functor (full_subcategory (functor_precategory C D)
                 (fun F => {G : Functor D C & Adjunction F G}))
        (full_subcategory (prod_precategory (functor_precategory C D)
                             (opposite (functor_precategory D C)))
           (fun FG => Adjunction (fst FG) (snd FG))).
  Proof.
    snapply Build_Functor.
    - intro X. exact ((X.1, X.2.1); X.2.2).
    - intros X Y U. exact (U, conjugate_right Y.2.2 X.2.2 U).
    - intro X. apply path_prod'; [reflexivity | exact (conjugate_right_id X.2.2)].
    - intros X Y Z U U'.
      apply path_prod'; [reflexivity | exact (conjugate_right_comp X.2.2 Y.2.2 Z.2.2 U U')].
  Defined. (* data: its value is computed with *)

  Example right_adjoint_functor_fmor (X Y : full_subcategory (functor_precategory C D)
                                             (fun F => {G : Functor D C & Adjunction F G}))
    (U : hom X Y)
    : snd (fmor right_adjoint_functor U) = conjugate_right Y.2.2 X.2.2 U := idpath.

End AdjointFunctor.
