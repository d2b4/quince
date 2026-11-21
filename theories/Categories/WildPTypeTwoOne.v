(** Pointed types as a wild (2,1)-category. The 2-cells of [pType] are
    pointed homotopies and its 3-cells pointed homotopies between them
    ([is3graph_ptype]); composing with a pointed map on either side is a
    1-functor of hom-types, whiskerings commute, the associator and
    unitors are natural, and the pentagon and triangle hold
    ([is21cat_ptype]). Each 2-cell is built pointwise and its pointedness
    by eliminating the pointed maps and homotopies involved ([pelim]).

    Adapted from Coq-HoTT (commit fd312335), module Pointed.Core (lines
    627-703); the Coq-HoTT contributors. The module is in the closed core
    of Coq-HoTT and is imported (docs/standards/kernel.md), but these
    instances are named in Coq-HoTT's WildCat, above the kernel line, so
    they are re-proved here onto [WildTwoOneCat] with upstream's proofs.
    Composition is diagrammatic, as in [WildCore], so the fields are the
    mirrors of upstream's: [is1natural_cat_assoc_l] varies the last
    factor, and a pointed map composed before the varying one is
    eliminated before the homotopy.

    Contents:
    1. The (2,1)-category of pointed types

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Pointed.Core (lines 627–703:
    is3graph_ptype, is21cat_ptype); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 76 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Pointed.Core.
From Quince.Categories Require Import WildCore WildNatTrans WildTwoOneCat
  WildPType.

Local Open Scope pointed_scope.
Local Open Scope wild_scope.

(** * 1. The (2,1)-category of pointed types *)

Global Instance is3graph_ptype : Is3Graph pType
  := fun f g => is2graph_pforall _ _.

Example hom_hom_ptype {X Y : pType} {f g : X ->* Y} (p q : f ==* g)
  : (p $== q) = (p ==* q)
  := idpath.

Global Instance is21cat_ptype : Is21Cat pType.
Proof.
  snapply Build_Is21Cat.
  1, 2: exact _.
  - intros A B C f; snapply Build_Is1Functor.
    + intros g h p q r.
      srapply Build_pHomotopy.
      1: exact (fun _ => ap _ (r _)).
      by pelim r p q g h f.
    + intros g.
      srapply Build_pHomotopy.
      1: reflexivity.
      by pelim g f.
    + intros g h i p q.
      srapply Build_pHomotopy.
      1: cbn; exact (fun _ => ap_pp _ _ _).
      by pelim p q g h i f.
  - intros A B C f; snapply Build_Is1Functor.
    + intros g h p q r.
      srapply Build_pHomotopy.
      1: intro; exact (r _).
      by pelim f r p q g h.
    + intros g.
      srapply Build_pHomotopy.
      1: reflexivity.
      by pelim f g.
    + intros g h i p q.
      srapply Build_pHomotopy.
      1: reflexivity.
      by pelim f p q i g h.
  - intros A B C f f' g g' p p'.
    snapply Build_pHomotopy.
    + intros x. exact (concat_Ap p' _)^.
    + by pelim p f f' p' g g'.
  - intros A B C D f g; snapply Build_Is1Natural.
    intros r1 r2 s1.
    srapply Build_pHomotopy.
    1: exact (fun _ => concat_p1 _ @ (concat_1p _)^).
    by pelim f g s1 r1 r2.
  - intros A B C D f h; snapply Build_Is1Natural.
    intros r1 r2 s1.
    srapply Build_pHomotopy.
    1: exact (fun _ => concat_p1 _ @ (concat_1p _)^).
    by pelim f s1 r1 r2 h.
  - intros A B C D g h; snapply Build_Is1Natural.
    intros r1 r2 s1.
    srapply Build_pHomotopy.
    1: cbn; exact (fun _ => concat_p1 _ @ ap_compose _ _ _ @ (concat_1p _)^).
    by pelim s1 r1 r2 g h.
  - intros A B; snapply Build_Is1Natural.
    intros r1 r2 s1.
    srapply Build_pHomotopy.
    1: exact (fun _ => concat_p1 _ @ ap_idmap _ @ (concat_1p _)^).
    by pelim s1 r1 r2.
  - intros A B; snapply Build_Is1Natural.
    intros r1 r2 s1.
    srapply Build_pHomotopy.
    1: exact (fun _ => concat_p1 _ @ (concat_1p _)^).
    simpl; by pelim s1 r1 r2.
  - intros A B C D E f g h k.
    srapply Build_pHomotopy.
    1: reflexivity.
    by pelim f g h k.
  - intros A B C f g.
    srapply Build_pHomotopy.
    1: reflexivity.
    by pelim f g.
Defined. (* data: a wild-category structure or cell, computed with *)

Example cat_pentagon_ptype {A B C D E : pType} (f : A ->* B) (g : B ->* C) (h : C ->* D)
  (k : D ->* E) (x : A)
  : cat_pentagon (A := pType) A B C D E f g h k x = idpath
  := idpath.

Example cat_tril_ptype {A B C : pType} (f : A ->* B) (g : B ->* C) (x : A)
  : cat_tril (A := pType) A B C f g x = idpath
  := idpath.
