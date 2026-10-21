(** Comprehension categories. Over a functor [p : E -> B], a
    comprehension structure gives each [e] an extension [χ e] and a
    projection [χ e -> p e], and each [m : e' -> e] a map
    [χ m : χ e' -> χ e] over [p m], functorially, whose square with the
    projections is a pullback whenever [m] is cartesian. It is a functor
    [χ : E -> B^→] over the codomain functor sending cartesian morphisms
    to cartesian ones. A comprehension category is a fibration with a
    cleaving and a comprehension structure; it is full when [χ] is
    fully faithful. The codomain fibration with the identity is one.

    Translated from UniMath CategoryTheory.DisplayedCats.ComprehensionC
    ([comprehension_cat_structure], [comprehension]) into the Coq-HoTT
    foundation, for a functor rather than a displayed category, and with
    the functor into the arrow category unpacked into its extension,
    projection and maps, so that it lies over [p] by definition; the
    definition is Jacobs's, "Categorical Logic and Type Theory" (1999),
    Definition 10.4.2 (from memory). Fullness follows the same.

    Contents:
    1. Comprehension structures
    2. The comprehension functor
    3. Comprehension categories; the codomain one, full

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, Comma, Equalizer,
    FullyFaithful, CartesianMorphism, Fibration, CodomainFibration;
    Hierarchy Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Comma Equalizer FullyFaithful
  CartesianMorphism Fibration CodomainFibration.

(** * 1. Comprehension structures *)

Section Structure.

  Context {E B : PreCategory} (p : Functor E B).

  (** The maps of a comprehension structure with extension [ext] and
      projection [proj]. *)
  Record CompMor (ext : E -> B) (proj : forall e : E, hom (ext e) (p e)) := {
    cm_mor : forall (e' e : E), hom e' e -> hom (ext e') (ext e) ;
    cm_square : forall (e' e : E) (m : hom e' e),
      cat_comp (cm_mor e' e m) (proj e) = cat_comp (proj e') (fmor p m) ;
    cm_id : forall e : E, cm_mor e e (cat_id e) = cat_id (ext e) ;
    cm_comp : forall (e e' e'' : E) (m : hom e e') (n : hom e' e''),
      cm_mor e e'' (cat_comp m n) = cat_comp (cm_mor e e' m) (cm_mor e' e'' n) ;
    cm_pullback : forall (e' e : E) (m : hom e' e),
      IsCartesian p m -> IsPullback (proj e) (fmor p m) (cm_mor e' e m) (proj e') }.

  Record ComprehensionStr := {
    cs_ext : E -> B ;
    cs_proj : forall e : E, hom (cs_ext e) (p e) ;
    cs_mor : CompMor cs_ext cs_proj }.

End Structure.

Arguments cm_mor {E B p ext proj} Z {e' e} m : rename.
Arguments cm_square {E B p ext proj} Z {e' e} m : rename.
Arguments cm_id {E B p ext proj} Z e : rename.
Arguments cm_comp {E B p ext proj} Z {e e' e''} m n : rename.
Arguments cm_pullback {E B p ext proj} Z {e' e} m _ : rename.
Arguments cs_ext {E B p} S e : rename.
Arguments cs_proj {E B p} S e : rename.
Arguments cs_mor {E B p} S : rename.

Definition issig_compmor {E B : PreCategory} (p : Functor E B) (ext : E -> B)
  (proj : forall e : E, hom (ext e) (p e)) : _ <~> CompMor p ext proj := ltac:(issig).

(** Comprehension maps are equal when their maps are: the rest is
    property. *)
Lemma path_compmor `{Funext} {E B : PreCategory} {p : Functor E B} {ext : E -> B}
  {proj : forall e : E, hom (ext e) (p e)} (Z Z' : CompMor p ext proj)
  (q : forall (e' e : E) (m : hom e' e), cm_mor Z m = cm_mor Z' m)
  : Z = Z'.
Proof.
  apply ((equiv_ap' (issig_compmor p ext proj)^-1 Z Z')^-1). apply path_sigma_hprop.
  apply path_forall; intro e'. apply path_forall; intro e. apply path_forall; intro m.
  exact (q e' e m).
Qed.

(** * 2. The comprehension functor *)

Section Functor.

  Context {E B : PreCategory} {p : Functor E B} (S : ComprehensionStr p).

  Definition comprehension_functor : Functor E (arrow_category B).
  Proof.
    snapply (Build_Functor E (arrow_category B) (fun e => (cs_ext S e; (p e; cs_proj S e)))
               (fun e' e m => arrow_mor (cm_mor (cs_mor S) m) (fmor p m) (cm_square (cs_mor S) m))).
    - intro e. apply path_arrow_mor. exact (path_prod' (cm_id (cs_mor S) e) (fmor_id p e)).
    - intros e e' e'' m n. apply path_arrow_mor.
      exact (path_prod' (cm_comp (cs_mor S) m n) (fmor_comp p m n)).
  Defined. (* data: its value is computed with *)

  (** [χ] lies over [p], on objects and on morphisms, by definition. *)
  Example comprehension_functor_cod (e : E)
    : codomain_functor (comprehension_functor e) = p e := idpath.

  Example comprehension_functor_cod_fmor {e' e : E} (m : hom e' e)
    : fmor codomain_functor (fmor comprehension_functor m) = fmor p m := idpath.

  (** [χ] sends cartesian morphisms to cartesian ones. *)
  Lemma comprehension_functor_cartesian {e' e : E} (m : hom e' e) (Hm : IsCartesian p m)
    : IsCartesian codomain_functor (fmor comprehension_functor m).
  Proof. exact (iscartesian_pullback _ (cm_pullback (cs_mor S) m Hm)). Qed.

End Functor.

(** * 3. Comprehension categories; the codomain one, full *)

Record ComprehensionCat (B : PreCategory) := {
  cc_tot : PreCategory ;
  cc_p : Functor cc_tot B ;
  cc_cleaving : Cleaving cc_p ;
  cc_str : ComprehensionStr cc_p }.

Arguments cc_tot {B} T : rename.
Arguments cc_p {B} T : rename.
Arguments cc_cleaving {B} T : rename.
Arguments cc_str {B} T : rename.

Definition IsFullComprehension {B : PreCategory} (T : ComprehensionCat B) : Type
  := fully_faithful (comprehension_functor (cc_str T)).

Section Codomain.

  Context {B : PreCategory}.

  (** Over the codomain fibration, an arrow is its own extension and
      projection. *)
  Definition codomain_compmor
    : CompMor (@codomain_functor B) (fun e => e.1) (fun e => e.2.2).
  Proof.
    snapply Build_CompMor.
    - intros e' e m. exact (fst m.1).
    - intros e' e m. exact m.2.
    - intro e. reflexivity.
    - intros e e' e'' m n. reflexivity.
    - intros e' e m Hm. exact (pullback_iscartesian m.2 Hm).
  Defined. (* data: its maps are computed with *)

  Definition codomain_comprehension_str : ComprehensionStr (@codomain_functor B)
    := @Build_ComprehensionStr _ _ codomain_functor (fun e => e.1) (fun e => e.2.2) codomain_compmor.

  Example codomain_comprehension_mor {e' e : arrow_category B} (m : hom e' e)
    : cm_mor (cs_mor codomain_comprehension_str) m = fst m.1 := idpath.

  Definition codomain_comprehension_cat
    (pb : forall (a b c : B) (f : hom a c) (g : hom b c),
      {P : B & {p₁ : hom P a & {p₂ : hom P b & IsPullback f g p₁ p₂}}})
    : ComprehensionCat B
    := Build_ComprehensionCat B (arrow_category B) codomain_functor (cleaving_codomain pb)
         codomain_comprehension_str.

  (** Its comprehension functor is the identity, so it is full. *)
  Lemma isfull_codomain_comprehension_cat pb : IsFullComprehension (codomain_comprehension_cat pb).
  Proof. intros a b. exact (isequiv_idmap _). Qed.

End Codomain.
