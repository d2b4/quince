(** Kan extensions. Under Funext, precomposition with [P : C₁ -> C₂]
    is a functor from functors [C₂ -> D] to functors [C₁ -> D]. A left
    Kan extension of [F : C₁ -> D] along [P] is a reflection of [F]
    along precomposition: a functor [L : C₂ -> D] with [η : F => L P]
    through which every [α : F => G P] factors as [η · β P] for a
    unique [β : L => G]. A right Kan extension is dually a coreflection:
    [R] with [ε : R P => F] through which every [α : G P => F] factors
    uniquely. Kan extensions are unique up to isomorphism of functors.
    Left Kan extensions of every functor assemble into a left adjoint to
    precomposition, right ones into a right adjoint, and adjoints to
    precomposition give Kan extensions.

    Translated from UniMath CategoryTheory.LeftKanExtension
    ([lan_commute], [lan_precomposition_are_adjoints]; the module names
    no author) and CategoryTheory.RightKanExtension
    ([GlobalRightKanExtensionExists], [GlobalRan]; Benedikt Ahrens,
    Ralph Matthes, Anders Mörtberg) into the Coq-HoTT foundation;
    reproved as reflections and coreflections along precomposition,
    the pointwise formulas being LanSets and RanSets.
    [lan_precomposition_are_adjoints] assumes colimits in [D] and builds
    the extensions from them; here a left Kan extension of every functor
    is the hypothesis, and the construction from colimits in a general
    [D] is Categories/LanColimit.

    Contents:
    1. Precomposition
    2. Left Kan extensions
    3. Right Kan extensions

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.LeftKanExtension;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 668 upstream lines;
    reproved.

    Provenance: UniMath; module UniMath.CategoryTheory.RightKanExtension;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 226 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Iso Functor NaturalTransformation FunctorCategory
  Adjunction Reflection Coreflection.

Section Kan.

  Context `{Funext} {C1 C2 : PreCategory} (P : Functor C1 C2) (D : PreCategory).

  (** * 1. Precomposition *)

  Definition precompose : Functor (functor_precategory C2 D) (functor_precategory C1 D).
  Proof.
    snapply (Build_Functor (functor_precategory C2 D) (functor_precategory C1 D)
               (fun G => functor_compose P G) (fun G G' (s : NatTrans G G') => pre_whisker P s)).
    - intro G. apply path_nattrans. intro a. reflexivity.
    - intros G G' G'' s t. apply path_nattrans. intro a. reflexivity.
  Defined. (* data: its value is computed with *)

  Example precompose_fmor (G G' : Functor C2 D) (s : NatTrans G G')
    : @fmor _ _ precompose G G' s = pre_whisker P s := idpath.

  (** * 2. Left Kan extensions *)

  Definition LeftKan (F : Functor C1 D) : Type := Reflection precompose F.

  Context {F : Functor C1 D}.

  Definition lan_functor (L : LeftKan F) : Functor C2 D := refl_ob L.

  Definition lan_unit (L : LeftKan F) : NatTrans F (functor_compose P (lan_functor L))
    := refl_arrow L.

  Definition lan_map (L : LeftKan F) {G : Functor C2 D} (s : NatTrans F (functor_compose P G))
    : NatTrans (lan_functor L) G
    := refl_map L (c' := G) s.

  Example lan_map_unfold (L : LeftKan F) {G : Functor C2 D} (s : NatTrans F (functor_compose P G))
    : lan_map L s = refl_map L (c' := G) s := idpath.

  Lemma lan_beta (L : LeftKan F) {G : Functor C2 D} (s : NatTrans F (functor_compose P G)) (a : C1)
    : cat_comp (lan_unit L a) (lan_map L s (P a)) = s a.
  Proof. exact (ap (fun t : NatTrans F (functor_compose P G) => t a) (refl_beta L s)). Qed.

  Lemma lan_unique (L : LeftKan F) {G : Functor C2 D} (s : NatTrans F (functor_compose P G))
    (t : NatTrans (lan_functor L) G)
    : (forall a, cat_comp (lan_unit L a) (t (P a)) = s a) -> t = lan_map L s.
  Proof. intro e. apply (refl_unique L t s). apply path_nattrans. exact e. Qed.

  Definition iso_lan (L L' : LeftKan F)
    : Iso (C := functor_precategory C2 D) (lan_functor L) (lan_functor L')
    := iso_reflection L L'.

  (** * 3. Right Kan extensions *)

  Definition RightKan (F' : Functor C1 D) : Type := Coreflection precompose F'.

  Definition ran_functor (R : RightKan F) : Functor C2 D := coref_ob R.

  Definition ran_counit (R : RightKan F) : NatTrans (functor_compose P (ran_functor R)) F
    := coref_arrow R.

  Definition ran_map (R : RightKan F) {G : Functor C2 D} (s : NatTrans (functor_compose P G) F)
    : NatTrans G (ran_functor R)
    := coref_map R (c' := G) s.

  Example ran_map_unfold (R : RightKan F) {G : Functor C2 D} (s : NatTrans (functor_compose P G) F)
    : ran_map R s = coref_map R (c' := G) s := idpath.

  Lemma ran_beta (R : RightKan F) {G : Functor C2 D} (s : NatTrans (functor_compose P G) F) (a : C1)
    : cat_comp (ran_map R s (P a)) (ran_counit R a) = s a.
  Proof. exact (ap (fun t : NatTrans (functor_compose P G) F => t a) (coref_beta R s)). Qed.

  Lemma ran_unique (R : RightKan F) {G : Functor C2 D} (s : NatTrans (functor_compose P G) F)
    (t : NatTrans G (ran_functor R))
    : (forall a, cat_comp (t (P a)) (ran_counit R a) = s a) -> t = ran_map R s.
  Proof. intro e. apply (coref_unique R t s). apply path_nattrans. exact e. Qed.

  Definition iso_ran (R R' : RightKan F)
    : Iso (C := functor_precategory C2 D) (ran_functor R) (ran_functor R')
    := iso_coreflection R R'.

End Kan.

(** Global Kan extensions are the adjoints of precomposition. *)

Definition global_lan_adjunction `{Funext} {C1 C2 : PreCategory} (P : Functor C1 C2) (D : PreCategory)
  (L : forall F : Functor C1 D, LeftKan P D F)
  : Adjunction (reflections_functor (G := precompose P D) L) (precompose P D)
  := reflections_adjunction (G := precompose P D) L.

Definition lan_of_adjunction `{Funext} {C1 C2 : PreCategory} {P : Functor C1 C2} {D : PreCategory}
  {Lan : Functor (functor_precategory C1 D) (functor_precategory C2 D)}
  (A : Adjunction Lan (precompose P D)) (F : Functor C1 D) : LeftKan P D F
  := reflection_of_adjunction A F.

Definition global_ran_adjunction `{Funext} {C1 C2 : PreCategory} (P : Functor C1 C2) (D : PreCategory)
  (R : forall F : Functor C1 D, RightKan P D F)
  : Adjunction (precompose P D) (coreflections_functor (F := precompose P D) R)
  := coreflections_adjunction (F := precompose P D) R.

Definition ran_of_adjunction `{Funext} {C1 C2 : PreCategory} {P : Functor C1 C2} {D : PreCategory}
  {Ran : Functor (functor_precategory C1 D) (functor_precategory C2 D)}
  (A : Adjunction (precompose P D) Ran) (F : Functor C1 D) : RightKan P D F
  := coreflection_of_adjunction A F.

Example global_lan_unit `{Funext} {C1 C2 : PreCategory} (P : Functor C1 C2) (D : PreCategory)
  (L : forall F : Functor C1 D, LeftKan P D F) (F : Functor C1 D)
  : adj_unit (global_lan_adjunction P D L) F = lan_unit P D (L F) := idpath.
