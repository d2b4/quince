(** The universe as a wild category: types, functions, and homotopies
    between functions as 2-cells, with homotopies between homotopies as
    3-cells. Composition is [g o f] for [f] then [g]; the laws hold by
    [idpath], so the universe is a strong wild 1-category, and under
    function extensionality it has morphism extensionality. The empty
    type is initial and the unit type terminal. Each hom-type [A -> B]
    is itself a wild 1-groupoid, and composition with a fixed function
    is a 1-functor on it.

    Re-proved from Coq-HoTT WildCat.Universe ([isgraph_type],
    [is01cat_type], [is2graph_type], [is01cat_arrow], [is0gpd_arrow],
    [is0functor_type_postcomp], [is0functor_type_precomp],
    [is1cat_strong_type], [hasmorext_type], [isinitial_zero],
    [isterminal_unit], [is3graph_type], [is1cat_type_hom],
    [is1gpd_type_hom], [is1functor_cat_postcomp],
    [is1functor_cat_precomp]; the module names no author), with
    [isinitial_zero] and [isterminal_unit] renamed
    [isinitial_empty_type] and [isterminal_unit_type]. The
    equivalences of the universe ([hasequivs_type], [catie_isequiv]) are in
    [WildEquivInstances], and its (2,1)-category structure
    ([is21cat_type]) is in [WildTwoOneCat]. Upstream's
    [hasmorext_core_type] is not ported.

    Contents:
    1. Types and functions
    2. Homotopies as 2-cells
    3. Initial and terminal types
    4. Hom-types are wild 1-groupoids

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Universe; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 170 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildInitialTerminal WildStrong WildGroupoid.

Local Open Scope wild_scope.

(** * 1. Types and functions *)

Global Instance hom_type : Hom Type := fun a b => a -> b.

Global Instance catid_type : CatId Type := fun a (x : a) => x.

Global Instance catcomp_type : CatComp Type := fun a b c f g => g o f.

Example cat_comp_type {A B C : Type} (f : A -> B) (g : B -> C)
  : @cat_comp Type _ _ A B C f g = g o f
  := idpath.

(** * 2. Homotopies as 2-cells *)

Global Instance is2graph_type : Is2Graph Type := fun A B (f g : A -> B) => f == g.

Global Instance catid_arrow {A B : Type} : CatId (hom A B)
  := fun (f : A -> B) a => idpath.

Global Instance catcomp_arrow {A B : Type} : CatComp (hom A B)
  := fun (f g h : A -> B) (p : f == g) (q : g == h) a => p a @ q a.

Global Instance is0gpd_arrow {A B : Type} : Is0Gpd (hom A B)
  := fun (f g : A -> B) (p : f == g) a => (p a)^.

Global Instance is0functor_type_postcomp {A B C : Type} (h : hom B C)
  : Is0Functor (cat_postcomp A h)
  := fun (f g : A -> B) (p : f == g) a => ap h (p a).

Global Instance is0functor_type_precomp {A B C : Type} (h : hom A B)
  : Is0Functor (cat_precomp C h)
  := fun (f g : B -> C) (p : f == g) a => p (h a).

Global Instance is1cat_strong_type : Is1Cat_Strong Type.
Proof.
  srapply Build_Is1Cat_Strong; cbn; intros; reflexivity.
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance hasmorext_type `{Funext} : HasMorExt Type.
Proof.
  intros A B f g.
  refine (isequiv_homotopic (@apD10 A (fun _ => B) f g) _).
  intros p; destruct p; reflexivity.
Defined. (* data: a wild-category structure or cell, computed with *)

Example cat_idl_strong_type {A B : Type} (f : A -> B)
  : @cat_idl_strong Type _ _ _ _ _ A B f = idpath
  := idpath.

(** * 3. Initial and terminal types *)

Global Instance isinitial_empty_type : IsWildInitial (A := Type) Empty.
Proof.
  intro A.
  exists (Empty_rec _).
  intros g; rapply Empty_ind.
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance isterminal_unit_type : IsWildTerminal (A := Type) Unit.
Proof.
  intro A.
  exists (fun _ => tt).
  intros f x; by destruct (f x).
Defined. (* data: a wild-category structure or cell, computed with *)

(** * 4. Hom-types are wild 1-groupoids *)

Global Instance is3graph_type : Is3Graph Type
  := fun A B (f g : A -> B) (p q : f == g) => p == q.

Global Instance is1cat_type_hom (A B : Type) : Is1Cat (hom A B).
Proof.
  snapply Build_Is1Cat.
  - intros f g x; exact (fun a => idpath).
  - intros f g; exact (fun p q r s t a => s a @ t a).
  - intros f g; exact (fun p q s a => (s a)^).
  - intros f g h q; exact (fun p p' s a => whiskerR (s a) (q a)).
  - intros f g h p; exact (fun q q' s a => whiskerL (p a) (s a)).
  - intros f g h k p q r a; exact (concat_p_pp _ _ _).
  - intros f g h k p q r a; exact (concat_pp_p _ _ _).
  - intros f g p a; exact (concat_1p _).
  - intros f g p a; exact (concat_p1 _).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance is1gpd_type_hom (A B : Type) : Is1Gpd (hom A B).
Proof.
  snapply Build_Is1Gpd.
  - intros f g p a; exact (concat_pV _).
  - intros f g p a; exact (concat_Vp _).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance is1functor_cat_postcomp {A B C : Type} (g : hom B C)
  : Is1Functor (cat_postcomp A g).
Proof.
  snapply Build_Is1Functor.
  - intros f h p q s a; exact (ap (ap g) (s a)).
  - intros f a; reflexivity.
  - intros f h k p q a; exact (ap_pp g (p a) (q a)).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance is1functor_cat_precomp {A B C : Type} (f : hom A B)
  : Is1Functor (cat_precomp C f).
Proof.
  snapply Build_Is1Functor.
  - intros g h p q s a; exact (s (f a)).
  - intros g a; reflexivity.
  - intros g h k p q a; reflexivity.
Defined. (* data: a wild-category structure or cell, computed with *)
