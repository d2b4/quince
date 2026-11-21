(** Equivalences under functors, and univalent wild 1-categories. A
    1-functor sends an equivalence to an equivalence, its image [emap],
    which preserves identities, composites and inverses up to 2-cells.
    A path of objects gives an equivalence, and a univalent wild
    1-category is one where this is an equivalence of types.

    Re-proved from Coq-HoTT WildCat.Equiv ([iemap], [emap], [emap_id],
    [emap_compose], [emap_compose'], [emap_inv], [emap_inv'],
    [cat_equiv_path], [IsUnivalent1Cat], [cat_path_equiv]; the module
    names no author). The rest of the module is in [WildEquiv] and
    [WildEquivCore].

    Contents:
    1. Functors on equivalences
    2. Univalent wild 1-categories

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Equiv (functors on equivalences,
    univalent wild 1-categories); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 719 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildEquiv.

Local Open Scope wild_scope.

(** * 1. Functors on equivalences *)

Section Functors.

  Context {A B : Type} `{HasEquivs A} `{HasEquivs B} (F : A -> B)
    `{!Is0Functor F, !Is1Functor F}.

  Global Instance iemap {a b : A} (f : a $<~> b) : CatIsEquiv (fmap F (cate_fun f))
    := catie_adjointify (fmap F (cate_fun f)) (fmap F (cate_fun f^-1$))
         ((fmap_comp F _ _)^$ $@ fmap2 F (cate_isretr f) $@ fmap_id F b)
         ((fmap_comp F _ _)^$ $@ fmap2 F (cate_issect f) $@ fmap_id F a).

  Definition emap {a b : A} (f : a $<~> b) : F a $<~> F b
    := Build_CatEquiv (fmap F (cate_fun f)).

  Definition emap_id {a : A} : cate_fun (emap (id_cate a)) $== cate_fun (id_cate (F a))
    := cate_buildequiv_fun _ $@ fmap2 F (id_cate_fun a) $@ fmap_id F a
         $@ (id_cate_fun (F a))^$.

  Definition emap_compose {a b c : A} (f : a $<~> b) (g : b $<~> c)
    : cate_fun (emap (compose_cate f g)) $== cat_comp (fmap F (cate_fun f)) (fmap F (cate_fun g))
    := cate_buildequiv_fun _ $@ fmap2 F (compose_cate_fun f g) $@ fmap_comp F _ _.

  Definition emap_compose' {a b c : A} (f : a $<~> b) (g : b $<~> c)
    : cate_fun (emap (compose_cate f g)) $== cate_fun (compose_cate (emap f) (emap g))
    := emap_compose f g
         $@ ((compose_cate_fun _ _) $@ (cate_buildequiv_fun _ $@@ cate_buildequiv_fun _))^$.

  Definition emap_inv {a b : A} (e : a $<~> b)
    : cate_fun (emap e)^-1$ $== cate_fun (emap e^-1$)
    := cate_inv_adjointify _ _ _ _ $@ (cate_buildequiv_fun _)^$.

  Definition emap_inv' {a b : A} (e : a $<~> b)
    : cate_fun (emap e)^-1$ $== fmap F (cate_fun e^-1$)
    := emap_inv e $@ cate_buildequiv_fun _.

End Functors.

(** * 2. Univalent wild 1-categories *)

Definition cat_equiv_path {A : Type} `{HasEquivs A} (a b : A) : a = b -> a $<~> b
  := fun p => match p with idpath => id_cate a end.

Example cat_equiv_path_idpath {A : Type} `{HasEquivs A} (a : A)
  : cat_equiv_path a a idpath = id_cate a
  := idpath.

Class IsUnivalent1Cat (A : Type) `{HasEquivs A}
  := isequiv_cat_equiv_path :: forall a b : A, IsEquiv (cat_equiv_path a b).

Definition cat_path_equiv {A : Type} `{IsUnivalent1Cat A} (a b : A) : a $<~> b -> a = b
  := (cat_equiv_path a b)^-1.
