(** Σ-precategories: a precategory whose objects are those of [A]
    carrying extra data over a family [Pobj], and whose morphisms are
    those of [A] carrying extra data over a family [Pmor], with an
    identity and a composite of the extra data that satisfy the laws.
    The construction is a type-theoretic Grothendieck construction, and
    with families of propositions it gives subcategories.

    It is built in two steps. A full subcategory, extra data on objects
    alone, is [Category.induced_precategory] along the first projection,
    so it is not defined again here; extra data on morphisms alone over
    a precategory [A] gives the wide precategory [wide_precategory].
    The Σ-precategory over both is the wide precategory of the full
    subcategory, whose morphisms are those of [A] by conversion. With
    families of propositions the laws hold by themselves and the
    precategories are [wide_subcategory] and [subcategory].

    Re-proved from Coq-HoTT Categories.Category.Sigma.Core ([sig'],
    [sig], [pr1'], [proj1_sig]), Category.Sigma.OnObjects ([sig_obj],
    [pr1_obj]),
    Category.Sigma.OnMorphisms ([sig_mor'], [sig_mor], [pr1_mor]),
    Category.Subcategory.Full ([full]) and Category.Subcategory.Wide
    ([wide]); Jason Gross. Composition is in diagrammatic order, and
    the Σ-precategory over both families is the wide one over the full
    subcategory by definition, where Coq-HoTT defines each separately.
    Coq-HoTT's comparison on morphisms ([sig_mor_eq]: the Σ-precategory
    with [Unit] data on objects against the wide one, by two paths of
    functors) is not stated here; the comparison on objects is in
    [SigmaCategoryIso].

    Contents:
    1. Wide precategories: extra data on morphisms
    2. Wide subcategories: families of propositions on morphisms
    3. Full subcategories and Σ-precategories

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Category.Sigma.Core,
    Sigma.OnObjects, Sigma.OnMorphisms, Subcategory.Full, Subcategory.Wide;
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 414 upstream lines;
    reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Iso Functor FullyFaithful.

(** * 1. Wide precategories: extra data on morphisms *)

Section Wide.

  Context (A : PreCategory) (Pmor : forall a b : A, hom a b -> Type)
    `{HPmor : forall a b : A, IsHSet (sig (Pmor a b))}
    (Pid : forall a : A, Pmor a a (cat_id a))
    (Pcomp : forall (a b c : A) (f : hom a b) (g : hom b c),
        Pmor a b f -> Pmor b c g -> Pmor a c (cat_comp f g)).

  Local Notation mor a b := (sig (Pmor a b)).
  Local Notation wid a := (cat_id a; Pid a).
  Local Notation wcomp f g := (cat_comp f.1 g.1; Pcomp _ _ _ f.1 g.1 f.2 g.2).

  Context
    (P_id_left : forall (a b : A) (f : mor a b), wcomp (wid a) f = f)
    (P_id_right : forall (a b : A) (f : mor a b), wcomp f (wid b) = f)
    (P_assoc : forall (a b c d : A) (f : mor a b) (g : mor b c) (h : mor c d),
        wcomp f (wcomp g h) = wcomp (wcomp f g) h).

  Local Definition WideOb : Type := cat_ob A.

  #[local] Instance hom_wide : Hom WideOb := fun a b => mor a b.
  #[local] Instance catid_wide : CatId WideOb := fun a => wid a.
  #[local] Instance catcomp_wide : CatComp WideOb := fun a b c f g => wcomp f g.

  #[local] Instance isprecategory_wide : IsPreCategory WideOb.
  Proof.
    snapply Build_IsPreCategory.
    - exact HPmor.
    - exact P_id_left.
    - exact P_id_right.
    - exact P_assoc.
  Defined. (* computes: [wide_subcategory] and [SigmaUnivalent] unfold the laws *)

  (** The precategory with the objects of [A] and the morphisms of [A]
      carrying data over [Pmor]. *)
  Definition wide_precategory : PreCategory := Build_PreCategory WideOb _ _ _ _.

  Example wide_precategory_comp (a b c : wide_precategory) (f : hom a b) (g : hom b c)
    : (cat_comp f g).1 = @cat_comp A _ _ a b c f.1 g.1 := idpath.

  (** Forgetting the extra data. *)
  Definition wide_pr1 : Functor wide_precategory A.
  Proof.
    snapply (Build_Functor wide_precategory A idmap (fun a b f => f.1)).
    - intro a. reflexivity.
    - intros a b c f g. reflexivity.
  Defined. (* data: the Example below computes with it *)

  Example wide_pr1_fmor (a b : wide_precategory) (f : hom a b) : fmor wide_pr1 f = f.1
    := idpath.

End Wide.

(** * 2. Wide subcategories: families of propositions on morphisms *)

Section WideSub.

  Context (A : PreCategory) (Pmor : forall a b : A, hom a b -> Type)
    `{forall (a b : A) (f : hom a b), IsHProp (Pmor a b f)}
    (Pid : forall a : A, Pmor a a (cat_id a))
    (Pcomp : forall (a b c : A) (f : hom a b) (g : hom b c),
        Pmor a b f -> Pmor b c g -> Pmor a c (cat_comp f g)).

  (** The wide subcategory of the morphisms satisfying [Pmor], closed
      under identities and composites. *)
  Definition wide_subcategory : PreCategory.
  Proof.
    snapply (wide_precategory A Pmor Pid Pcomp).
    - intros a b. exact _.
    - intros a b f. apply path_sigma_hprop. exact (id_left f.1).
    - intros a b f. apply path_sigma_hprop. exact (id_right f.1).
    - intros a b c d f g h. apply path_sigma_hprop. exact (assoc f.1 g.1 h.1).
  Defined. (* data: its value is computed with *)

  Example wide_subcategory_ob : cat_ob wide_subcategory = cat_ob A := idpath.

  Definition wide_subcategory_pr1 : Functor wide_subcategory A := wide_pr1 A Pmor Pid Pcomp _ _ _.

  (** Forgetting is faithful: a morphism of the subcategory is
      determined by its underlying morphism. *)
  Lemma wide_subcategory_faithful (a b : wide_subcategory) (f g : hom a b)
    : fmor wide_subcategory_pr1 f = fmor wide_subcategory_pr1 g -> f = g.
  Proof. exact (path_sigma_hprop f g). Qed.

End WideSub.

(** The wide subcategory of the isomorphisms, the core of [A]. *)
Definition core_precategory (A : PreCategory) : PreCategory
  := wide_subcategory A (fun a b f => @IsIso A a b f) (fun a => iso_is_iso (iso_id a))
       (fun a b c f g s t => iso_is_iso (iso_comp (Build_Iso A a b f s) (Build_Iso A b c g t))).

Example core_precategory_hom (A : PreCategory) (a b : A)
  : @hom (core_precategory A) _ a b = {f : hom a b & IsIso f} := idpath.

(** * 3. Full subcategories and Σ-precategories *)

(** The full subcategory over a family [Pobj] on objects: objects carry
    data over [Pobj], and morphisms are those of [A]. For a family of
    propositions it is the full subcategory on the objects satisfying
    it. *)
Definition full_subcategory (A : PreCategory) (Pobj : A -> Type) : PreCategory
  := induced_precategory A (@pr1 A Pobj).

Example full_subcategory_hom (A : PreCategory) (Pobj : A -> Type)
  (s d : full_subcategory A Pobj) : hom s d = @hom A _ s.1 d.1 := idpath.

(** The inclusion of an induced precategory, the identity on morphisms. *)
Definition induced_functor (A : PreCategory) {X : Type} (j : X -> A)
  : Functor (induced_precategory A j) A.
Proof.
  snapply (Build_Functor (induced_precategory A j) A j (fun a b f => f)).
  - intro a. reflexivity.
  - intros a b c f g. reflexivity.
Defined. (* data: its value is computed with *)

Example induced_functor_fmor (A : PreCategory) {X : Type} (j : X -> A) (a b : X)
  (f : @hom A _ (j a) (j b)) : @fmor (induced_precategory A j) A (induced_functor A j) a b f = f
  := idpath.

Definition full_subcategory_pr1 (A : PreCategory) (Pobj : A -> Type)
  : Functor (full_subcategory A Pobj) A
  := induced_functor A pr1.

Lemma full_subcategory_pr1_fully_faithful (A : PreCategory) (Pobj : A -> Type)
  : fully_faithful (full_subcategory_pr1 A Pobj).
Proof. intros s d. exact (isequiv_idmap _). Qed.

Section Sigma.

  Context (A : PreCategory) (Pobj : A -> Type).

  Local Notation obj := (sig Pobj).

  Context (Pmor : forall s d : obj, @hom A _ s.1 d.1 -> Type)
    `{HPmor : forall s d : obj, IsHSet (sig (Pmor s d))}
    (Pid : forall s : obj, Pmor s s (cat_id s.1))
    (Pcomp : forall (s d e : obj) (f : @hom A _ s.1 d.1) (g : @hom A _ d.1 e.1),
        Pmor s d f -> Pmor d e g -> Pmor s e (cat_comp f g)).

  Local Notation mor s d := (sig (Pmor s d)).
  Local Notation sid s := (cat_id s.1; Pid s).
  Local Notation scomp f g := (cat_comp f.1 g.1; Pcomp _ _ _ f.1 g.1 f.2 g.2).

  Context
    (P_id_left : forall (s d : obj) (f : mor s d), scomp (sid s) f = f)
    (P_id_right : forall (s d : obj) (f : mor s d), scomp f (sid d) = f)
    (P_assoc : forall (s d e t : obj) (f : mor s d) (g : mor d e) (h : mor e t),
        scomp f (scomp g h) = scomp (scomp f g) h).

  (** The Σ-precategory: objects of [A] with data over [Pobj], morphisms
      of [A] with data over [Pmor]. *)
  Definition sigma_precategory : PreCategory
    := wide_precategory (full_subcategory A Pobj) Pmor Pid Pcomp P_id_left P_id_right P_assoc.

  Example sigma_precategory_comp (s d e : sigma_precategory) (f : hom s d) (g : hom d e)
    : (cat_comp f g).1 = @cat_comp A _ _ s.1 d.1 e.1 f.1 g.1 := idpath.

  Definition sigma_pr1 : Functor sigma_precategory A
    := functor_compose (wide_pr1 _ _ _ _ _ _ _) (full_subcategory_pr1 A Pobj).

  Example sigma_pr1_fobj (s : sigma_precategory) : sigma_pr1 s = s.1 := idpath.

End Sigma.

(** With families of propositions on morphisms, the laws hold by
    themselves: the subcategory of [A] over [Pobj] and [Pmor]. *)
Definition subcategory (A : PreCategory) (Pobj : A -> Type)
  (Pmor : forall s d : sig Pobj, @hom A _ s.1 d.1 -> Type)
  `{forall (s d : sig Pobj) (f : @hom A _ s.1 d.1), IsHProp (Pmor s d f)}
  (Pid : forall s : sig Pobj, Pmor s s (cat_id s.1))
  (Pcomp : forall (s d e : sig Pobj) (f : @hom A _ s.1 d.1) (g : @hom A _ d.1 e.1),
      Pmor s d f -> Pmor d e g -> Pmor s e (cat_comp f g))
  : PreCategory
  := wide_subcategory (full_subcategory A Pobj) Pmor Pid Pcomp.

Example subcategory_hom (A : PreCategory) (Pobj : A -> Type)
  (Pmor : forall s d : sig Pobj, @hom A _ s.1 d.1 -> Type)
  `{forall (s d : sig Pobj) (f : @hom A _ s.1 d.1), IsHProp (Pmor s d f)}
  Pid Pcomp (s d : sig Pobj)
  : @hom (subcategory A Pobj Pmor Pid Pcomp) _ s d = sig (Pmor s d) := idpath.
