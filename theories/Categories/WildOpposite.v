(** Opposite and induced wild categories. The opposite [wild_op A] has
    the objects of [A] and the morphisms reversed, with composites taken
    in the other order and the 2-cells of [A]; the associativity and
    unit laws exchange, and so do initial and terminal objects. A
    functor is a functor of the opposites. The wild category induced
    along a map [f : A -> B] has the objects of [A] and the morphisms of
    [B] between their images; [f] is then a 1-functor that is the
    identity on morphisms. Section 7's [opposite] and
    [induced_precategory] are the precategory cases.

    [wild_op] is opaque to typeclass search, so the instances of [A]
    are not found for [wild_op A]. The induced structures are
    definitions, since an instance for every map would be found for
    every type.

    Re-proved from Coq-HoTT WildCat.Opposite ([op], [isgraph_op],
    [is01cat_op], [is2graph_op], [is1cat_op], [is1cat_strong_op],
    [is0gpd_op], [op0gpd_fun], [is0functor_op], [is1functor_op],
    [is0functor_op'], [is1functor_op'], [hasmorext_op],
    [isinitial_op_isterminal], [isterminal_op_isinitial]) and
    WildCat.Induced ([isgraph_induced], [is01cat_induced],
    [is0gpd_induced], [is0functor_induced], [is2graph_induced],
    [is1cat_induced], [is1functor_induced], [hasmorext_induced]); the
    modules name no author. [hasequivs_induced] is in
    [WildEquivInstances].

    Contents:
    1. The opposite wild category
    2. Functors of opposites
    3. Induced wild categories

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Opposite, WildCat.Induced;
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 213 upstream lines;
    adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildInitialTerminal WildStrong.

Local Open Scope wild_scope.

(** * 1. The opposite wild category *)

Definition wild_op (A : Type) : Type := A.
#[global] Typeclasses Opaque wild_op.

Global Instance hom_op {A : Type} `{Hom A} : Hom (wild_op A)
  := fun a b : A => hom b a.

Global Instance catid_op {A : Type} {H : Hom A} {I : CatId A} : CatId (wild_op A)
  := fun a : A => @cat_id A H I a.

Global Instance catcomp_op {A : Type} {H : Hom A} {C : CatComp A} : CatComp (wild_op A)
  := fun (a b c : A) (f : hom b a) (g : hom c b) => @cat_comp A H C c b a g f.

Example cat_comp_op {A : Type} `{CatComp A} {a b c : A} (f : hom b a) (g : hom c b)
  : @cat_comp (wild_op A) _ _ a b c f g = cat_comp g f
  := idpath.

Global Instance is2graph_op {A : Type} `{Is2Graph A} : Is2Graph (wild_op A)
  := fun a b : A => is2graph_hom b a.

Global Instance is0gpd_op {A : Type} `{Is0Gpd A} : Is0Gpd (wild_op A)
  := fun (a b : A) (f : hom b a) => f^$.

Global Instance is1cat_op {A : Type} `{Is1Cat A} : Is1Cat (wild_op A).
Proof.
  snapply Build_Is1Cat; unfold wild_op in *.
  - intros a b; exact (is1cat_hom_id b a).
  - intros a b; exact (is1cat_hom_comp b a).
  - intros a b; exact (is0gpd_hom b a).
  - intros a b c g; exact (is0functor_precomp c b a g).
  - intros a b c f; exact (is0functor_postcomp c b a f).
  - intros a b c d f g h; exact (@cat_assoc_opp A _ _ _ _ _ d c b a h g f).
  - intros a b c d f g h; exact (@cat_assoc A _ _ _ _ _ d c b a h g f).
  - intros a b f; exact (@cat_idr A _ _ _ _ _ b a f).
  - intros a b f; exact (@cat_idl A _ _ _ _ _ b a f).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance is1cat_strong_op {A : Type} `{Is1Cat_Strong A} : Is1Cat_Strong (wild_op A).
Proof.
  snapply Build_Is1Cat_Strong; unfold wild_op in *.
  - intros a b; exact (is1cat_hom_id_strong b a).
  - intros a b; exact (is1cat_hom_comp_strong b a).
  - intros a b; exact (is0gpd_hom_strong b a).
  - intros a b c g; exact (is0functor_precomp_strong c b a g).
  - intros a b c f; exact (is0functor_postcomp_strong c b a f).
  - intros a b c d f g h; exact (@cat_assoc_opp_strong A _ _ _ _ _ d c b a h g f).
  - intros a b c d f g h; exact (@cat_assoc_strong A _ _ _ _ _ d c b a h g f).
  - intros a b f; exact (@cat_idr_strong A _ _ _ _ _ b a f).
  - intros a b f; exact (@cat_idl_strong A _ _ _ _ _ b a f).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance hasmorext_op {A : Type} `{HasMorExt A} : HasMorExt (wild_op A)
  := fun a b : A => isequiv_hom_path b a.

Global Instance isinitial_op_isterminal {A : Type} `{Is1Cat A} (x : A)
  {t : IsWildTerminal x} : IsWildInitial (A := wild_op A) x
  := t.

Global Instance isterminal_op_isinitial {A : Type} `{Is1Cat A} (x : A)
  {i : IsWildInitial x} : IsWildTerminal (A := wild_op A) x
  := i.

(** * 2. Functors of opposites *)

(** In a 0-groupoid, reversal is a functor from the opposite. *)
Global Instance op0gpd_fun {A : Type} `{Is0Gpd A}
  : Is0Functor ((fun x => x) : wild_op A -> A)
  := fun (a b : A) (f : hom b a) => f^$.

Global Instance is0functor_op {A B : Type} `{Hom A} `{Hom B} (F : A -> B) `{!Is0Functor F}
  : Is0Functor (F : wild_op A -> wild_op B)
  := fun (a b : A) (f : hom b a) => fmap F f.

Global Instance is1functor_op {A B : Type} `{Is1Cat A} `{Is1Cat B}
  (F : A -> B) `{!Is0Functor F, !Is1Functor F}
  : Is1Functor (F : wild_op A -> wild_op B).
Proof.
  snapply Build_Is1Functor.
  - intros a b f g p; exact (@fmap2 A B _ _ _ _ _ _ _ _ _ _ F _ _ b a f g p).
  - intro a; exact (@fmap_id A B H Is2Graph0 CatId0 CatComp0 H0 H1 Is2Graph1 CatId1 CatComp1 H2 F _ _ a).
  - intros a b c f g; exact (@fmap_comp A B H Is2Graph0 CatId0 CatComp0 H0 H1 Is2Graph1 CatId1 CatComp1 H2 F _ _ c b a g f).
Defined. (* data: a wild-category structure or cell, computed with *)

Definition is0functor_op' {A B : Type} `{Hom A} `{Hom B}
  (F : wild_op A -> wild_op B) `{!Is0Functor F}
  : Is0Functor (F : A -> B)
  := @is0functor_op (wild_op A) (wild_op B) _ _ F _.

Definition is1functor_op' {A B : Type} `{Is1Cat A} `{Is1Cat B}
  (F : wild_op A -> wild_op B) `{!Is0Functor F, !Is1Functor F}
  : @Is1Functor A B _ _ _ _ _ _ _ _ _ _ F (is0functor_op' F)
  := @is1functor_op (wild_op A) (wild_op B) _ _ _ _ _ _ _ _ _ _ F _ _.

Example fmap_op {A B : Type} `{Hom A} `{Hom B} (F : A -> B) `{!Is0Functor F}
  {a b : A} (f : hom b a)
  : @fmap (wild_op A) (wild_op B) _ _ F _ a b f = fmap F f
  := idpath.

(** * 3. Induced wild categories *)

Section Induced.

  Context {A B : Type} (f : A -> B).

  Definition hom_induced `{Hom B} : Hom A := fun a1 a2 => hom (f a1) (f a2).

  Local Existing Instance hom_induced.

  Definition catid_induced `{CatId B} : CatId A := fun a => cat_id (f a).

  Definition catcomp_induced `{CatComp B} : CatComp A
    := fun a1 a2 a3 => @cat_comp B _ _ (f a1) (f a2) (f a3).

  Definition is0gpd_induced `{Is0Gpd B} : @Is0Gpd A _ catid_induced catcomp_induced
    := fun a1 a2 g => @gpd_rev B _ _ _ _ (f a1) (f a2) g.

  Definition is0functor_induced `{Hom B} : Is0Functor f := fun a1 a2 g => g.

  Definition is2graph_induced `{Is2Graph B} : Is2Graph A
    := fun a1 a2 => is2graph_hom (f a1) (f a2).

  Local Existing Instances catid_induced catcomp_induced is0gpd_induced
    is0functor_induced is2graph_induced.

  Definition is1cat_induced `{Is1Cat B} : Is1Cat A.
  Proof.
    snapply Build_Is1Cat.
    - intros a1 a2; exact (is1cat_hom_id (f a1) (f a2)).
    - intros a1 a2; exact (is1cat_hom_comp (f a1) (f a2)).
    - intros a1 a2; exact (is0gpd_hom (f a1) (f a2)).
    - intros a1 a2 a3 g; exact (is0functor_postcomp (f a1) (f a2) (f a3) g).
    - intros a1 a2 a3 g; exact (is0functor_precomp (f a1) (f a2) (f a3) g).
    - intros a1 a2 a3 a4 g h k;
        exact (@cat_assoc B _ _ _ _ _ (f a1) (f a2) (f a3) (f a4) g h k).
    - intros a1 a2 a3 a4 g h k;
        exact (@cat_assoc_opp B _ _ _ _ _ (f a1) (f a2) (f a3) (f a4) g h k).
    - intros a1 a2 g; exact (@cat_idl B _ _ _ _ _ (f a1) (f a2) g).
    - intros a1 a2 g; exact (@cat_idr B _ _ _ _ _ (f a1) (f a2) g).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Local Existing Instance is1cat_induced.

  Definition is1functor_induced `{Is1Cat B} : Is1Functor f.
  Proof.
    snapply Build_Is1Functor.
    - intros a1 a2 g h p; exact p.
    - intro a; reflexivity.
    - intros a1 a2 a3 g h; reflexivity.
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition hasmorext_induced `{HasMorExt B} : HasMorExt A
    := fun a1 a2 => isequiv_hom_path (f a1) (f a2).

  Example fmap_induced `{Hom B} {a1 a2 : A} (g : hom (f a1) (f a2))
    : @fmap A B hom_induced _ f is0functor_induced a1 a2 g = g
    := idpath.

End Induced.
