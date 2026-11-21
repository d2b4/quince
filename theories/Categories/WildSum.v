(** The empty and the unit wild categories, and sums of wild
    categories, with no morphisms between the summands.

    Re-proved from Coq-HoTT WildCat.EmptyCat, WildCat.UnitCat and
    WildCat.Sum (the graph, (0,1)-category, 2-graph and 1-category
    instances of each, and the 0-groupoid instances of the first two;
    the modules name no author). Sum has no 0-groupoid instance of its
    own; [is0gpd_sum] is new here.

    Contents:
    1. The empty and the unit wild categories
    2. Sums

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.EmptyCat, UnitCat, Sum; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 144 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore.

Local Open Scope wild_scope.

(** * 1. The empty and the unit wild categories *)

Global Instance hom_empty : Hom Empty := fun x y => Empty.
Global Instance catid_empty : CatId Empty := fun x => match x with end.
Global Instance catcomp_empty : CatComp Empty := fun x => match x with end.
Global Instance is0gpd_empty : Is0Gpd Empty := fun x => match x with end.
Global Instance is2graph_empty : Is2Graph Empty := fun x => match x with end.

Global Instance is1cat_empty : Is1Cat Empty.
Proof. snapply Build_Is1Cat; intros []. Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance hom_unit : Hom Unit := fun x y => Unit.
Global Instance catid_unit : CatId Unit := fun x => tt.
Global Instance catcomp_unit : CatComp Unit := fun x y z f g => tt.
Global Instance is0gpd_unit : Is0Gpd Unit := fun x y f => tt.
Global Instance is2graph_unit : Is2Graph Unit := fun x y => hom_unit.

Global Instance is1cat_unit : Is1Cat Unit.
Proof.
  snapply Build_Is1Cat; intros; repeat intro; exact tt.
Defined. (* data: a wild-category structure or cell, computed with *)

Example cat_comp_unit : @cat_comp Unit _ _ tt tt tt tt tt = tt := idpath.

(** * 2. Sums *)

Section Sum.

  Context {A B : Type}.

  Global Instance hom_sum `{Hom A} `{Hom B} : Hom (A + B)
    := fun x y => match x, y with
         | inl a1, inl a2 => hom a1 a2
         | inr b1, inr b2 => hom b1 b2
         | _, _ => Empty
       end.

  Global Instance catid_sum `{Hom A} `{Hom B} `{!CatId A} `{!CatId B} : CatId (A + B)
    := fun x => match x with inl a => cat_id a | inr b => cat_id b end.

  Global Instance catcomp_sum `{Hom A} `{Hom B} `{!CatComp A} `{!CatComp B} : CatComp (A + B).
  Proof.
    intros [a1 | b1] [a2 | b2] [a3 | b3]; cbn; try contradiction.
    - exact cat_comp.
    - exact cat_comp.
  Defined. (* data: a wild-category structure or cell, computed with *)

  Global Instance is0gpd_sum `{Is0Gpd A} `{Is0Gpd B} : Is0Gpd (A + B).
  Proof.
    intros [a1 | b1] [a2 | b2]; cbn; try contradiction.
    - exact gpd_rev.
    - exact gpd_rev.
  Defined. (* data: a wild-category structure or cell, computed with *)

  Global Instance is2graph_sum `{Is2Graph A} `{Is2Graph B} : Is2Graph (A + B).
  Proof.
    intros [a1 | b1] [a2 | b2]; cbn.
    - exact (is2graph_hom a1 a2).
    - exact (fun _ _ => Empty).
    - exact (fun _ _ => Empty).
    - exact (is2graph_hom b1 b2).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Global Instance is1cat_sum `{Is1Cat A} `{Is1Cat B} : Is1Cat (A + B).
  Proof.
    snapply Build_Is1Cat.
    - intros [a1 | b1] [a2 | b2]; cbn; try exact (fun x => match x with end).
      + exact (is1cat_hom_id a1 a2).
      + exact (is1cat_hom_id b1 b2).
    - intros [a1 | b1] [a2 | b2]; cbn; try exact (fun x => match x with end).
      + exact (is1cat_hom_comp a1 a2).
      + exact (is1cat_hom_comp b1 b2).
    - intros [a1 | b1] [a2 | b2]; cbn; try exact (fun x => match x with end).
      + exact (is0gpd_hom a1 a2).
      + exact (is0gpd_hom b1 b2).
    - intros [a1 | b1] [a2 | b2] [a3 | b3] h; cbn in *; try contradiction;
        intros f g p; cbn in *; try contradiction.
      + exact (p $@R h).
      + exact (p $@R h).
    - intros [a1 | b1] [a2 | b2] [a3 | b3] h; cbn in *; try contradiction;
        intros f g p; cbn in *; try contradiction.
      + exact (h $@L p).
      + exact (h $@L p).
    - intros [a1 | b1] [a2 | b2] [a3 | b3] [a4 | b4] f g h; cbn in *; try contradiction.
      + exact (cat_assoc f g h).
      + exact (cat_assoc f g h).
    - intros [a1 | b1] [a2 | b2] [a3 | b3] [a4 | b4] f g h; cbn in *; try contradiction.
      + exact (cat_assoc_opp f g h).
      + exact (cat_assoc_opp f g h).
    - intros [a1 | b1] [a2 | b2] f; cbn in *; try contradiction.
      + exact (cat_idl f).
      + exact (cat_idl f).
    - intros [a1 | b1] [a2 | b2] f; cbn in *; try contradiction.
      + exact (cat_idr f).
      + exact (cat_idr f).
  Defined. (* data: a wild-category structure or cell, computed with *)

End Sum.

Example hom_sum_inl_inr {A B : Type} `{Hom A} `{Hom B} (a : A) (b : B)
  : hom (inl a : A + B) (inr b) = Empty
  := idpath.
