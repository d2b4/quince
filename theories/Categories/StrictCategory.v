(** Strict, discrete and indiscrete precategories. A strict category is
    a precategory whose objects form a set (the HoTT Book's definition
    9.1.13). The discrete precategory of a set has the paths as its
    morphisms; it is strict and univalent. The indiscrete precategory of
    a type has exactly one morphism between any two objects; it is
    strict when the type is a set and univalent when the type is a
    proposition, and a functor into it is a map on objects.

    Re-proved from Coq-HoTT Categories.Category.Strict
    ([IsStrictCategory], [StrictCategory]),
    Categories.DiscreteCategory ([discrete_category]) and
    Categories.IndiscreteCategory ([indiscrete_category],
    [isstrict_indiscrete_category], [iscategory_indiscrete_category],
    [Functors.to]); Jason Gross. Coq-HoTT defines the discrete category
    as the groupoid category of a set; it is built directly here, and
    proved univalent, since groupoid precategories are a later node of
    the concept map.

    Contents:
    1. Strict categories
    2. The discrete precategory of a set
    3. The indiscrete precategory of a type

    Layer: Categories.
    Dependencies: Category, Iso, Univalent, Functor; HoTT Basics, Types.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Iso Univalent Functor.

(** * 1. Strict categories *)

(** A precategory is strict when its objects form a set. *)
Notation IsStrictCategory C := (IsHSet (cat_ob C)).

Record StrictCategory := {
  strict_precategory :> PreCategory ;
  strict_ishset :: IsStrictCategory strict_precategory }.

(** The one-object precategory is strict. *)
Definition unit_strict_category : StrictCategory
  := Build_StrictCategory unit_precategory _.

Example unit_strict_category_ob : cat_ob unit_strict_category = Unit := idpath.

(** * 2. The discrete precategory of a set *)

Section Discrete.

  Context (X : Type) `{IsHSet X}.

  Local Definition DiscreteOb : Type := X.

  #[local] Instance hom_discrete : Hom DiscreteOb := fun a b => a = b.
  #[local] Instance catid_discrete : CatId DiscreteOb := fun a => idpath a.
  #[local] Instance catcomp_discrete : CatComp DiscreteOb := fun a b c p q => p @ q.

  #[local] Instance isprecategory_discrete : IsPreCategory DiscreteOb.
  Proof.
    snapply Build_IsPreCategory.
    - intros a b. exact _.
    - intros a b p. exact (concat_1p p).
    - intros a b p. exact (concat_p1 p).
    - intros a b c d p q r. exact (concat_p_pp p q r).
  Qed.

  (** The precategory whose morphisms are the paths of [X]. *)
  Definition discrete_precategory : PreCategory := Build_PreCategory DiscreteOb _ _ _ _.

  Example discrete_precategory_comp (a b c : X) (p : a = b) (q : b = c)
    : @cat_comp discrete_precategory _ _ a b c p q = p @ q := idpath.

  Definition discrete_strict_category : StrictCategory
    := Build_StrictCategory discrete_precategory _.

  (** Every morphism of the discrete precategory is an isomorphism. *)
  Definition discrete_iso {a b : discrete_precategory} (p : hom a b) : Iso a b
    := Build_Iso discrete_precategory a b p
         (Build_IsIso discrete_precategory a b p (p^ : @hom discrete_precategory _ b a)
            (concat_pV p) (concat_Vp p)).

  Lemma idtomor_discrete {a b : discrete_precategory} (p : a = b) : idtomor p = p.
  Proof. destruct p. reflexivity. Qed.

  Theorem isunivalent_discrete : IsUnivalent discrete_precategory.
  Proof.
    intros a b.
    snapply (isequiv_adjointify _ (fun s : Iso a b => (iso_mor s : a = b))).
    - intro s. apply path_iso. exact (idtoiso_mor _ @ idtomor_discrete _).
    - intro p. exact (idtoiso_mor p @ idtomor_discrete p).
  Qed.

End Discrete.

(** * 3. The indiscrete precategory of a type *)

Section Indiscrete.

  Context (X : Type).

  Local Definition IndiscreteOb : Type := X.

  #[local] Instance hom_indiscrete : Hom IndiscreteOb := fun _ _ => Unit.
  #[local] Instance catid_indiscrete : CatId IndiscreteOb := fun _ => tt.
  #[local] Instance catcomp_indiscrete : CatComp IndiscreteOb := fun _ _ _ _ _ => tt.

  #[local] Instance isprecategory_indiscrete : IsPreCategory IndiscreteOb.
  Proof.
    snapply Build_IsPreCategory.
    - intros a b. exact _.
    - intros a b []. reflexivity.
    - intros a b []. reflexivity.
    - intros a b c d f g h. reflexivity.
  Qed.

  (** The precategory with exactly one morphism between any two
      objects. *)
  Definition indiscrete_precategory : PreCategory := Build_PreCategory IndiscreteOb _ _ _ _.

  Example indiscrete_precategory_hom (a b : X) : @hom indiscrete_precategory _ a b = Unit
    := idpath.

  Global Instance contr_iso_indiscrete (a b : indiscrete_precategory) : Contr (Iso a b).
  Proof.
    snapply Build_Contr.
    - exact (Build_Iso indiscrete_precategory a b tt
               (Build_IsIso indiscrete_precategory a b tt tt idpath idpath)).
    - intro s. apply path_iso. apply path_contr.
  Defined. (* data: the center is an isomorphism computed with *)

  (** A functor into the indiscrete precategory is a map on objects. *)
  Definition functor_to_indiscrete (C : PreCategory) (f : C -> X)
    : Functor C indiscrete_precategory.
  Proof.
    snapply (Build_Functor C indiscrete_precategory f (fun _ _ _ => tt)).
    - intro a. reflexivity.
    - intros a b c g h. reflexivity.
  Defined. (* data: its value is computed with *)

  Example functor_to_indiscrete_fobj (C : PreCategory) (f : C -> X) (a : C)
    : functor_to_indiscrete C f a = f a := idpath.

End Indiscrete.

Definition indiscrete_strict_category (X : Type) `{IsHSet X} : StrictCategory
  := Build_StrictCategory (indiscrete_precategory X) _.

(** The indiscrete precategory of a proposition is univalent: both paths
    and isomorphisms are contractible. *)
Theorem isunivalent_indiscrete (X : Type) `{IsHProp X}
  : IsUnivalent (indiscrete_precategory X).
Proof.
  intros a b. pose proof (contr_inhabited_hprop (a = b :> X) (path_ishprop a b)).
  exact (isequiv_contr_contr _).
Qed.
