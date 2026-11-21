(** The precategory of precategories: over a family [P] of
    precategories whose types of functors are sets, the precategory of
    precategories satisfying [P] and functors between them; the strict
    categories form one. The empty precategory is initial and the unit
    precategory terminal, among precategories and in such a precategory.
    The opposite is a functor on it when [P] is closed under opposites,
    and the opposite of the opposite is the precategory itself.

    Re-proved from Coq-HoTT Categories.Cat.Core ([sub_pre_cat],
    [strict_cat], [is_terminal_object__is_terminal_category],
    [is_initial_object__is_initial_category]),
    Categories.InitialTerminalCategory.Core, .Functors and
    .NaturalTransformations ([to_terminal], [from_terminal], [from_initial], their
    contractibility, the natural transformations into the terminal
    and out of the initial precategory) and Categories.DualFunctor
    ([opposite_functor], [opposite_functor_involutive]); Jason Gross.
    The initial and terminal precategories are the empty and unit
    precategories, where Coq-HoTT takes any precategory with the
    property; the involution of the opposite is the path
    [opposite_opposite] of precategories and the conversion
    [functor_opp_opp_fmor] on functors, where Coq-HoTT, whose opposite
    is involutive by conversion, states a path of functors.

    Contents:
    1. The precategory of precategories
    2. The empty and unit precategories
    3. Initial and terminal objects
    4. The opposite as a functor

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Cat.Core, Cat.Morphisms,
    InitialTerminalCategory.Core, .Functors, .NaturalTransformations,
    DualFunctor; commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 394 upstream
    lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorPath Terminal
  StrictCategory SectionCategory.

(** * 1. The precategory of precategories *)

Section CatPrecategory.

  Context `{Funext} (P : PreCategory -> Type)
    (HF : forall C D : PreCategory, P C -> P D -> IsHSet (Functor C D)).

  Local Definition CatOb : Type := {C : PreCategory & P C}.

  #[local] Instance hom_cat : Hom CatOb := fun C D => Functor C.1 D.1.
  #[local] Instance catid_cat : CatId CatOb := fun C => functor_identity C.1.
  #[local] Instance catcomp_cat : CatComp CatOb := fun C D E F G => functor_compose F G.

  #[local] Instance isprecategory_cat : IsPreCategory CatOb.
  Proof.
    snapply Build_IsPreCategory.
    - intros C D. exact (HF C.1 D.1 C.2 D.2).
    - intros C D F. exact (functor_compose_id_left F).
    - intros C D F. exact (functor_compose_id_right F).
    - intros B C D E F G K. exact (functor_compose_assoc F G K).
  Qed.

  (** The precategory of the precategories satisfying [P]. *)
  Definition cat_precategory : PreCategory := Build_PreCategory CatOb _ _ _ _.

  Example cat_precategory_comp (C D E : cat_precategory) (F : hom C D) (G : hom D E)
    : cat_comp F G = functor_compose F G := idpath.

End CatPrecategory.

(** The precategory of strict categories. *)
Definition strict_cat `{Funext} : PreCategory
  := cat_precategory (fun C => IsStrictCategory C) (fun C D _ hD => @ishset_functor _ C D hD).

Example strict_cat_hom `{Funext} (C D : strict_cat) : hom C D = Functor C.1 D.1 := idpath.

(** * 2. The empty and unit precategories *)

(** The precategory with no objects. *)
Definition empty_precategory : PreCategory.
Proof.
  refine {| cat_ob := Empty ; cat_hom := fun a _ => match a with end ;
            cat_idm := fun a => match a with end ;
            cat_compm := fun a _ _ _ _ => match a with end |}.
  snapply Build_IsPreCategory; intros [].
Defined. (* data: its value is computed with *)

Example empty_precategory_ob : cat_ob empty_precategory = Empty := idpath.

Global Instance isstrict_empty_precategory : IsStrictCategory empty_precategory.
Proof. exact _. Qed.

Global Instance isstrict_unit_precategory : IsStrictCategory unit_precategory.
Proof. exact _. Qed.

(** The functor into the unit precategory. *)
Definition functor_to_unit (C : PreCategory) : Functor C unit_precategory.
Proof.
  snapply (Build_Functor C unit_precategory (fun _ => tt) (fun _ _ _ => tt)).
  - intro a. reflexivity.
  - intros a b c f g. reflexivity.
Defined. (* data: its value is computed with *)

(** The functor out of the empty precategory. *)
Definition functor_from_empty (C : PreCategory) : Functor empty_precategory C.
Proof.
  snapply (Build_Functor empty_precategory C (fun a => match a with end)
             (fun a _ _ => match a with end)); intros [].
Defined. (* data: its value is computed with *)

(** The functor out of the unit precategory picking an object. *)
Definition functor_from_unit {C : PreCategory} (c : C) : Functor unit_precategory C.
Proof.
  refine (Build_Functor unit_precategory C (fun _ => c) (fun _ _ _ => cat_id c) _ _).
  - intro a. reflexivity.
  - intros a b d f g. exact (id_left _)^.
Defined. (* data: its value is computed with *)

Example functor_from_unit_fobj {C : PreCategory} (c : C) : functor_from_unit c tt = c := idpath.

Example functor_to_unit_fobj (C : PreCategory) (a : C) : functor_to_unit C a = tt := idpath.

Section Unique.

  Context `{Funext} (C : PreCategory).

  Global Instance contr_functor_to_unit : Contr (Functor C unit_precategory).
  Proof.
    apply (Build_Contr _ (functor_to_unit C)). intro F.
    refine (path_functor (functor_to_unit C) F (fun a => path_contr _ _) _).
    intros a b f. apply path_contr.
  Qed.

  Global Instance contr_functor_from_empty : Contr (Functor empty_precategory C).
  Proof.
    apply (Build_Contr _ (functor_from_empty C)). intro F.
    refine (path_functor (functor_from_empty C) F (fun a => match a with end) _). intros [].
  Qed.

  (** Between functors into the unit precategory, or out of the empty
      one, there is exactly one natural transformation. *)
  Global Instance contr_nattrans_to_unit (F G : Functor C unit_precategory)
    : Contr (NatTrans F G).
  Proof.
    apply (Build_Contr _ (Build_NatTrans _ _ F G (fun _ => tt) (fun _ _ _ => idpath))).
    intro T. apply path_nattrans. intro a. apply path_contr.
  Qed.

  Global Instance contr_nattrans_from_empty (F G : Functor empty_precategory C)
    : Contr (NatTrans F G).
  Proof.
    srefine (Build_Contr _ (Build_NatTrans _ _ F G _ _) _); [intros [] | intros [] |].
    intro T. apply path_nattrans. intros [].
  Qed.

End Unique.

(** * 3. Initial and terminal objects *)

Section Objects.

  Context `{Funext} (P : PreCategory -> Type)
    (HF : forall C D : PreCategory, P C -> P D -> IsHSet (Functor C D)).

  Lemma isterminal_unit_cat (HT : P unit_precategory)
    : IsTerminal (C := cat_precategory P HF) (unit_precategory; HT).
  Proof. intro C. exact (contr_functor_to_unit C.1). Qed.

  Lemma isinitial_empty_cat (HI : P empty_precategory)
    : IsInitial (C := cat_precategory P HF) (empty_precategory; HI).
  Proof. intro C. exact (contr_functor_from_empty C.1). Qed.

End Objects.

(** * 4. The opposite as a functor *)

(** The opposite of the opposite is the precategory itself. *)
Lemma opposite_opposite `{Funext} (C : PreCategory) : opposite (opposite C) = C.
Proof.
  destruct C as [ob h i c isp]. unfold opposite; cbn.
  exact (ap (Build_PreCategory ob h i c) (path_ishprop _ _)).
Qed.

Lemma functor_opp_opp_fmor {C D : PreCategory} (F : Functor C D) {a b : C} (f : hom a b)
  : fmor (functor_opp (functor_opp F)) f = fmor F f.
Proof. reflexivity. Qed.

Section OppositeFunctor.

  Context `{Funext} (P : PreCategory -> Type)
    (HF : forall C D : PreCategory, P C -> P D -> IsHSet (Functor C D))
    (HP : forall C : PreCategory, P C -> P (opposite C)).

  (** [C ↦ Cᵒᵖ] and [F ↦ Fᵒᵖ], a functor on the precategory of
      precategories satisfying [P]. *)
  Definition opposite_functor : Functor (cat_precategory P HF) (cat_precategory P HF).
  Proof.
    snapply (Build_Functor (cat_precategory P HF) (cat_precategory P HF)
               (fun C => (opposite C.1; HP C.1 C.2)) (fun C D F => functor_opp F)).
    - intro C. path_functor_refl. reflexivity.
    - intros B C D F G. path_functor_refl. reflexivity.
  Defined. (* data: its value is computed with *)

  Example opposite_functor_fobj (C : cat_precategory P HF)
    : (opposite_functor C).1 = opposite C.1 := idpath.

End OppositeFunctor.
