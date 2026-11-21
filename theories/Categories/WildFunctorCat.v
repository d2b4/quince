(** Functor categories of wild categories. The 0-functors from a graph
    [A] to a wild 1-category [B] form a wild 1-category [Fun01 A B]:
    its morphisms are the natural transformations of [WildNatTrans],
    its 2-cells pointwise 2-cells between their components, so the
    structure is only as coherent as the 2-cells of [B] allow. Its
    equivalences are the natural equivalences of [WildNatEquiv]. The
    1-functors between wild 1-categories form [Fun11 A B], with the
    structure induced from [Fun01]. Identity and composite functors,
    and postcomposition with a 1-functor, a 1-functor of functor
    categories. Graphs carry 0-functors as morphisms and
    transformations as 2-cells, with identities and composition and
    no laws proved. Wild 1-categories carry 1-functors as morphisms,
    natural transformations as 2-cells and their pointwise 2-cells as
    3-cells: the cells only, with neither identities nor composition,
    as upstream, whose [Category] leaves a bicategory as a TODO.

    Composition is diagrammatic: [fun01_compose F G] and
    [fun11_compose F G] are [F] then [G], the map [G o F], where
    Coq-HoTT writes the arguments the other way round.

    Re-proved from Coq-HoTT WildCat.FunctorCat ([Fun01],
    [Build_Fun01'], [issig_Fun01], [isgraph_fun01], [is01cat_fun01],
    [is2graph_fun01], [is1cat_fun01], [hasequivs_fun01], [fun01_op],
    [Fun11], [fun01_fun11], [isgraph_fun11], [is01cat_fun11],
    [is2graph_fun11], [is1cat_fun11], [hasequivs_fun11], [fun01_id],
    [fun11_id], [fun01_compose], [fun01_postcomp],
    [is0functor_fun01_postcomp], [is1functor_fun01_postcomp],
    [fun11_fun01_postcomp], [fun11_compose]), WildCat.Graph ([Graph],
    [isgraph_graph], [is2graph_graph], [is01cat_graph]) and
    WildCat.Category ([Category], [isgraph_cat], [is2graph_cat],
    [is3graph_cat]); the modules name no author. [Graph] and
    [Category] are [WildGraph] and [WildCategory], since
    Combinatorics/Graph and section 7 use those names. Coq-HoTT's
    [is01cat_fun01] is [catid_fun01] and [catcomp_fun01].

    Contents:
    1. 0-functors and their functor category
    2. 1-functors, identities and composites
    3. The cells of graphs and of wild 1-categories

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.FunctorCat, Graph, Category;
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 272 upstream lines;
    adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildOpposite WildEquiv
  WildEquivInstances WildNatTrans WildNatEquiv.

Local Open Scope wild_scope.

(** * 1. 0-functors and their functor category *)

Record Fun01 (A B : Type) `{Hom A} `{Hom B} := {
  fun01_F : A -> B ;
  fun01_is0functor :: Is0Functor fun01_F }.

Coercion fun01_F : Fun01 >-> Funclass.

Arguments Build_Fun01 {A B _ _} fun01_F {fun01_is0functor}.
Arguments fun01_F {A B _ _} _ _.

(** A constructor that takes the action on morphisms. *)
Definition Build_Fun01' {A B : Type} `{Hom A} `{Hom B}
  (F : A -> B) (fm : forall a b : A, hom a b -> hom (F a) (F b))
  : Fun01 A B
  := Build_Fun01 F (fun01_is0functor := fm).

Definition issig_Fun01 (A B : Type) `{Hom A} `{Hom B}
  : {F : A -> B & Is0Functor F} <~> Fun01 A B
  := ltac:(issig).

Section FunctorCategory.

  Context {A B : Type} `{Hom A} `{Is1Cat B}.

  Global Instance hom_fun01 : Hom (Fun01 A B) := fun F G => WildNatTrans F G.

  Global Instance catid_fun01 : CatId (Fun01 A B) := fun F => wild_nattrans_id F.

  Global Instance catcomp_fun01 : CatComp (Fun01 A B)
    := fun F G K (alpha : WildNatTrans F G) (gamma : WildNatTrans G K) =>
         wild_nattrans_comp alpha gamma.

  (** A 2-cell is a pointwise 2-cell, subject to no coherence. *)
  Global Instance is2graph_fun01 : Is2Graph (Fun01 A B)
    := fun F G (alpha gamma : WildNatTrans F G) => forall a, alpha a $== gamma a.

  Global Instance is1cat_fun01 : Is1Cat (Fun01 A B).
  Proof.
    snapply Build_Is1Cat.
    - intros F G alpha a; exact (cat_id (trans_nattrans alpha a)).
    - intros F G alpha beta gamma nu mu a; exact (nu a $@ mu a).
    - intros F G alpha beta nu a; exact (nu a)^$.
    - intros F G K gamma alpha alpha' nu a; exact (nu a $@R trans_nattrans gamma a).
    - intros F G K alpha gamma gamma' nu a; exact (trans_nattrans alpha a $@L nu a).
    - intros F G K L alpha beta gamma a; exact (cat_assoc (alpha a) (beta a) (gamma a)).
    - intros F G K L alpha beta gamma a; exact (cat_assoc_opp (alpha a) (beta a) (gamma a)).
    - intros F G alpha a; exact (cat_idl (trans_nattrans alpha a)).
    - intros F G alpha a; exact (cat_idr (trans_nattrans alpha a)).
  Defined. (* data: a wild-category structure or cell, computed with *)

End FunctorCategory.

(** The equivalences of a functor category are the natural
    equivalences. *)
Global Instance hasequivs_fun01 {A B : Type} `{Hom A} `{HasEquivs B}
  : HasEquivs (Fun01 A B).
Proof.
  snapply Build_HasEquivs.
  - exact (fun F G => NatEquiv F G).
  - exact (fun F G (alpha : WildNatTrans F G) => forall a, CatIsEquiv (alpha a)).
  - exact (fun F G (e : NatEquiv F G) => wild_nattrans_natequiv e).
  - exact (fun F G (e : NatEquiv F G) a => cate_isequiv (e a)).
  - exact (fun F G (alpha : WildNatTrans F G) ie => Build_NatEquiv' alpha (ie := ie)).
  - exact (fun F G (alpha : WildNatTrans F G) ie a => cate_buildequiv_fun (alpha a)).
  - exact (fun F G (e : NatEquiv F G) => wild_nattrans_natequiv (natequiv_inverse e)).
  - exact (fun F G (e : NatEquiv F G) a => cate_issect (e a)).
  - exact (fun F G (e : NatEquiv F G) a => cate_isretr (e a)).
  - exact (fun F G (alpha : WildNatTrans F G) (gamma : WildNatTrans G F) r s a =>
             catie_adjointify (alpha a) (gamma a) (r a) (s a)).
Defined. (* data: a wild-category structure or cell, computed with *)

Definition fun01_op (A B : Type) `{Hom A} `{Hom B}
  : Fun01 A B -> Fun01 (wild_op A) (wild_op B)
  := fun F => Build_Fun01 (F : wild_op A -> wild_op B).

Example cat_comp_fun01 {A B : Type} `{Hom A} `{Is1Cat B} {F G K : Fun01 A B}
  (alpha : hom F G) (gamma : hom G K) (a : A)
  : trans_nattrans (cat_comp alpha gamma) a
    = cat_comp (trans_nattrans alpha a) (trans_nattrans gamma a)
  := idpath.

(** * 2. 1-functors, identities and composites *)

Record Fun11 (A B : Type) `{Is1Cat A} `{Is1Cat B} := {
  fun11_fun : A -> B ;
  is0functor_fun11 :: Is0Functor fun11_fun ;
  is1functor_fun11 :: Is1Functor fun11_fun }.

Coercion fun11_fun : Fun11 >-> Funclass.

Arguments Build_Fun11 A B {_ _ _ _ _ _ _ _ _ _} fun11_fun {is0functor_fun11 is1functor_fun11}.
Arguments fun11_fun {A B _ _ _ _ _ _ _ _ _ _} _ _.

Definition fun01_fun11 {A B : Type} `{Is1Cat A} `{Is1Cat B} (F : Fun11 A B)
  : Fun01 A B
  := Build_Fun01 F.

Coercion fun01_fun11 : Fun11 >-> Fun01.

Global Instance hom_fun11 {A B : Type} `{Is1Cat A} `{Is1Cat B} : Hom (Fun11 A B)
  := hom_induced fun01_fun11.

Global Instance catid_fun11 {A B : Type} `{Is1Cat A} `{Is1Cat B} : CatId (Fun11 A B)
  := catid_induced fun01_fun11.

Global Instance catcomp_fun11 {A B : Type} `{Is1Cat A} `{Is1Cat B} : CatComp (Fun11 A B)
  := catcomp_induced fun01_fun11.

Global Instance is2graph_fun11 {A B : Type} `{Is1Cat A} `{Is1Cat B} : Is2Graph (Fun11 A B)
  := is2graph_induced fun01_fun11.

Global Instance is1cat_fun11 {A B : Type} `{Is1Cat A} `{Is1Cat B} : Is1Cat (Fun11 A B)
  := is1cat_induced fun01_fun11.

Global Instance hasequivs_fun11 {A B : Type} `{Is1Cat A} `{HasEquivs B}
  : HasEquivs (Fun11 A B)
  := hasequivs_induced fun01_fun11.

Definition fun01_id {A : Type} `{Hom A} : Fun01 A A := Build_Fun01 idmap.

Definition fun11_id {A : Type} `{Is1Cat A} : Fun11 A A := Build_Fun11 _ _ idmap.

(** [F] then [G]. *)
Definition fun01_compose {A B C : Type} `{Hom A} `{Hom B} `{Hom C}
  : Fun01 A B -> Fun01 B C -> Fun01 A C
  := fun F G => Build_Fun01 (G o F).

Definition fun01_postcomp {A B C : Type} `{Hom A} `{Is1Cat B} `{Is1Cat C}
  (F : Fun11 B C)
  : Fun01 A B -> Fun01 A C
  := fun G => fun01_compose G F.

(** Postcomposition with a 1-functor acts on natural transformations;
    [F] must be a 1-functor for the whiskering to be natural. *)
Global Instance is0functor_fun01_postcomp {A B C : Type} `{Hom A} `{Is1Cat B} `{Is1Cat C}
  (F : Fun11 B C)
  : Is0Functor (fun01_postcomp (A := A) F)
  := fun G G' (alpha : WildNatTrans G G') => wild_nattrans_postwhisker F alpha.

Global Instance is1functor_fun01_postcomp {A B C : Type} `{Hom A} `{Is1Cat B} `{Is1Cat C}
  (F : Fun11 B C)
  : Is1Functor (fun01_postcomp (A := A) F).
Proof.
  snapply Build_Is1Functor.
  - intros G G' alpha beta p x; exact (fmap2 F (p x)).
  - intros G x; exact (fmap_id F (G x)).
  - intros G G' G'' alpha beta x; exact (fmap_comp F (alpha x) (beta x)).
Defined. (* data: a wild-category structure or cell, computed with *)

Definition fun11_fun01_postcomp {A B C : Type} `{Hom A} `{Is1Cat B} `{Is1Cat C}
  (F : Fun11 B C)
  : Fun11 (Fun01 A B) (Fun01 A C)
  := Build_Fun11 _ _ (fun01_postcomp F).

(** [F] then [G]. *)
Definition fun11_compose {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  : Fun11 A B -> Fun11 B C -> Fun11 A C
  := fun F G => Build_Fun11 _ _ (G o F).

Example fun11_compose_apply {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : Fun11 A B) (G : Fun11 B C) (a : A)
  : fun11_compose F G a = G (F a)
  := idpath.

(** * 3. The cells of graphs and of wild 1-categories *)

Record WildGraph := {
  graph_carrier :> Type ;
  hom_graph_carrier :: Hom graph_carrier }.

(** Graph homomorphisms are 0-functors, and a 2-cell between two of
    them is a transformation, subject to no naturality. *)
Global Instance hom_wildgraph : Hom WildGraph := fun A B => Fun01 A B.

Global Instance is2graph_wildgraph : Is2Graph WildGraph
  := fun A B (F G : Fun01 A B) => F $=> G.

Global Instance catid_wildgraph : CatId WildGraph := fun A => fun01_id.

Global Instance catcomp_wildgraph : CatComp WildGraph
  := fun A B C (F : Fun01 A B) (G : Fun01 B C) => fun01_compose F G.

Record WildCategory := {
  category_carrier :> Type ;
  hom_category_carrier :: Hom category_carrier ;
  is2graph_category_carrier :: Is2Graph category_carrier ;
  catid_category_carrier :: CatId category_carrier ;
  catcomp_category_carrier :: CatComp category_carrier ;
  is1cat_category_carrier :: Is1Cat category_carrier }.

(** Morphisms are 1-functors, 2-cells natural transformations, and
    3-cells their pointwise 2-cells, the data of a modification with no
    coherence. *)
Global Instance hom_wildcategory : Hom WildCategory := fun A B => Fun11 A B.

Global Instance is2graph_wildcategory : Is2Graph WildCategory
  := fun A B => @hom_fun11 A B _ _ _ _ _ _ _ _ _ _.

Global Instance is3graph_wildcategory : Is3Graph WildCategory
  := fun A B => @is2graph_fun11 A B _ _ _ _ _ _ _ _ _ _.

Example cat_comp_wildgraph (A B C : WildGraph) (F : hom A B) (G : hom B C) (a : A)
  : (cat_comp F G : Fun01 A C) a = G (F a)
  := idpath.
