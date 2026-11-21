(** The recursion data of a triple join form a 0-groupoid, whose
    morphisms are [TriJoinRecPath]s, and [TriJoinRecData A B C] is a
    1-functor from [Type] to 0-groupoids. TriJoinRecNat shows that
    restricting a map to its data is a natural equivalence.

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.TriJoin (lines 534-650); the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md) and imports Coq-HoTT's WildCat, above
    the kernel line, so it is re-proved here onto Quince's wild
    categories, with upstream's proofs, as JoinRecGpd is for the
    two-variable case. Composition is diagrammatic, as in [WildCore]:
    the composite of [k1 : f1 $-> f2] and [k2 : f2 $-> f3] is
    [cat_comp k1 k2], where Coq-HoTT writes [k2 $o k1].

    Contents:
    1. The 0-groupoid of recursion data
    2. A 1-functor from types to 0-groupoids

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Join.TriJoin (lines 534–650:
    the 0-groupoid of TriJoinRecData, its 1-functor to 0-groupoids,
    trijoinrecdata_0gpd_fun); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    106 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildStrong WildUniverse
  WildFunctorCat WildZeroGpd.
From Quince.SyntheticHomotopy Require Import TriJoinRec TriJoinRecPath
  TriJoinPrism.

Local Open Scope path_scope.
Local Open Scope wild_scope.


(** * 1. The 0-groupoid of recursion data *)

(** We begin by showing that [TriJoinRecData A B C P] is a 0-groupoid,
    one piece at a time. *)
Global Instance hom_trijoinrecdata (A B C P : Type)
  : Hom (TriJoinRecData A B C P)
  := TriJoinRecPath.

Global Instance catid_trijoinrecdata (A B C P : Type)
  : CatId (TriJoinRecData A B C P).
Proof.
  intro f.
  bundle_trijoinrecpath.
  1, 2, 3: reflexivity.
  intros a b c; cbn beta.
  unfold prism'.
  cbn.
  apply concat_p1_1p.
Defined. (* data: a wild-category structure or cell *)

Global Instance catcomp_trijoinrecdata (A B C P : Type)
  : CatComp (TriJoinRecData A B C P).
Proof.
  intros f1 f2 f3 k1 k2.
  snapply Build_TriJoinRecPath; intros; cbn beta.
  + exact (h1 k1 a @ h1 k2 a).
  + exact (h2 k1 b @ h2 k2 b).
  + exact (h3 k1 c @ h3 k2 c).
  + prism_ind_two f3 k2 a b _X_.
    prism_ind_two f2 k1 a b _X_.
    by triangle_ind_two f1 a b _X_.
  + prism_ind_two f3 k2 a _X_ c.
    prism_ind_two f2 k1 a _X_ c.
    by triangle_ind_two f1 a _X_ c.
  + prism_ind_two f3 k2 _X_ b c.
    prism_ind_two f2 k1 _X_ b c.
    by triangle_ind_two f1 _X_ b c.
  + cbn beta. prism_ind f3 k2 a b c.
    prism_ind f2 k1 a b c.
    by triangle_ind f1 a b c.
Defined. (* data: a wild-category structure or cell *)

Global Instance is0gpd_trijoinrecdata (A B C P : Type)
  : Is0Gpd (TriJoinRecData A B C P).
Proof.
  intros f g h.
  snapply Build_TriJoinRecPath; intros; cbn beta.
  + exact (h1 h a)^.
  + exact (h2 h b)^.
  + exact (h3 h c)^.
  + prism_ind_two g h a b _X_.
    by triangle_ind_two f a b _X_.
  + prism_ind_two g h a _X_ c.
    by triangle_ind_two f a _X_ c.
  + prism_ind_two g h _X_ b c.
    by triangle_ind_two f _X_ b c.
  + prism_ind g h a b c.
    by triangle_ind f a b c.
Defined. (* data: a wild-category structure or cell *)

Definition trijoinrecdata_0gpd (A B C P : Type) : ZeroGpd
  := Build_ZeroGpd (TriJoinRecData A B C P) _ _ _ _.

(** The composite of two paths of data composes their components. *)
Example h3_cat_comp_trijoinrecdata {A B C P : Type}
  {f1 f2 f3 : TriJoinRecData A B C P} (k1 : f1 $-> f2) (k2 : f2 $-> f3)
  (c : C)
  : h3 (cat_comp k1 k2) c = h3 k1 c @ h3 k2 c
  := idpath.

(** * 2. A 1-functor from types to 0-groupoids *)

(** [trijoinrecdata_0gpd A B C] is a 1-functor that lands in [ZeroGpd],
    and the morphisms of [ZeroGpd] are 0-functors, so it's easy to get
    confused about the levels. First we need to show that the induced
    map is a morphism in [ZeroGpd], i.e. that it is a 0-functor. *)
Global Instance is0functor_trijoinrecdata_fun {A B C P Q : Type}
  (g : P -> Q)
  : Is0Functor (@trijoinrecdata_fun A B C P Q g).
Proof.
  intros f1 f2 h.
  snapply Build_TriJoinRecPath; intros; cbn.
  1, 2, 3: apply (ap g).
  1: apply (h1 h).
  1: apply (h2 h).
  1: apply (h3 h).
  1, 2, 3: refine ((ap_pp g _ _)^ @ _ @ ap_pp g _ _); apply (ap (ap g)).
  1: apply (h12 h).
  1: apply (h13 h).
  1: apply (h23 h).
  prism_ind f2 h a b c.
  triangle_ind f1 a b c; cbn.
  reflexivity.
Defined. (* data: a wild-category structure or cell *)

(** [trijoinrecdata_0gpd A B C] is a 0-functor from [Type] to [ZeroGpd]
    (one level up). *)
Global Instance is0functor_trijoinrecdata_0gpd (A B C : Type)
  : Is0Functor (trijoinrecdata_0gpd A B C).
Proof.
  intros P Q g.
  exact (Build_Fun01 (trijoinrecdata_fun g)).
Defined. (* data: a wild-category structure or cell *)

(** [trijoinrecdata_0gpd A B C] is a 1-functor from [Type] to
    [ZeroGpd]. *)
Global Instance is1functor_trijoinrecdata_0gpd (A B C : Type)
  : Is1Functor (trijoinrecdata_0gpd A B C).
Proof.
  snapply Build_Is1Functor.
  (* If [g1 g2 : P -> Q] are homotopic, then the induced maps are
     homotopic: *)
  - intros P Q g1 g2 h f; cbn in *.
    snapply Build_TriJoinRecPath; intros; cbn.
    1, 2, 3: apply h.
    1, 2, 3: apply concat_Ap.
    triangle_ind f a b c; cbn.
    by induction (h f).
  (* The identity map [P -> P] is sent to a map homotopic to the
     identity. *)
  - intros P f; cbn.
    bundle_trijoinrecpath; intros; cbn.
    1, 2, 3: apply ap_idmap.
    by triangle_ind f a b c.
  (* It respects composition. *)
  - intros P Q R g1 g2 f; cbn.
    bundle_trijoinrecpath; intros; cbn.
    1, 2, 3: exact (ap_compose g1 g2 _).
    by triangle_ind f a b c.
Defined. (* data: a wild-category structure or cell *)

Definition trijoinrecdata_0gpd_fun (A B C : Type) : Fun11 Type ZeroGpd
  := Build_Fun11 _ _ (trijoinrecdata_0gpd A B C).
