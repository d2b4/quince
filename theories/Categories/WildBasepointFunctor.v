(** Basepoint-preserving functors between pointed graphs with
    identities and composition: a 0-functor with a morphism from the
    image of the basepoint to the basepoint, and their composites.

    Re-proved from Coq-HoTT WildCat.Core ([BasepointPreservingFunctor],
    [bp_pointed], [basepointpreservingfunctor_compose]; the module names
    no author). Pointed transformations between them are in
    [WildNatEquiv].

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Core (basepoint-preserving
    functors); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 723 upstream
    lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore.

Local Open Scope wild_scope.


Record BasepointPreservingFunctor (B C : Type) `{Hom B} `{!CatId B, !CatComp B}
  `{Hom C} `{!CatId C, !CatComp C} `{IsPointed B} `{IsPointed C} := {
  bp_map :> B -> C ;
  bp_is0functor :: Is0Functor bp_map ;
  bp_pointed : hom (bp_map (point B)) (point C) }.

Arguments bp_pointed {B C _ _ _ _ _ _ _ _} b.

Definition basepointpreservingfunctor_compose {B C D : Type}
  `{Hom B} `{!CatId B, !CatComp B} `{Hom C} `{!CatId C, !CatComp C}
  `{Hom D} `{!CatId D, !CatComp D}
  `{IsPointed B} `{IsPointed C} `{IsPointed D}
  (F : BasepointPreservingFunctor B C) (G : BasepointPreservingFunctor C D)
  : BasepointPreservingFunctor B D.
Proof.
  snapply Build_BasepointPreservingFunctor.
  - exact (G o F).
  - exact _.
  - exact (cat_comp (fmap G (bp_pointed F)) (bp_pointed G)).
Defined. (* data: a wild-category structure or cell, computed with *)
