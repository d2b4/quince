(** The recursion data of a join form a 0-groupoid, whose morphisms are
    [JoinRecPath]s, and [JoinRecData A B] is a 1-functor from [Type] to
    0-groupoids. Restricting a map out of [JoinT A B] to its data is a
    natural equivalence of 0-groupoids ([join_rec_inv_natequiv]), from
    the 0-groupoid of maps [JoinT A B -> P] under homotopy; its inverse
    is [join_rec]. So [join_rec] carries paths of data to homotopies
    ([Join_rec_homotopic]) and is natural in the codomain
    ([Join_rec_nat]), all without function extensionality.

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.Core (lines 296-448); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md) and imports Coq-HoTT's WildCat, above
    the kernel line, so it is re-proved here onto Quince's wild
    categories, with upstream's proofs. Composition is diagrammatic,
    as in [WildCore]: the composite of [h1 : f1 $-> f2] and
    [h2 : f2 $-> f3] is [cat_comp h1 h2], where Coq-HoTT writes
    [h2 $o h1].

    Contents:
    1. The 0-groupoid of recursion data
    2. A 1-functor from types to 0-groupoids
    3. [join_rec] as a natural equivalence of 0-groupoids

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Join.Core (lines 296–448: the
    0-groupoid of JoinRecData, joinrecdata_0gpd_fun, join_rec_inv_natequiv,
    join_rec_natequiv, join_rec_nat, Join_rec_homotopic, Join_rec_nat); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 134 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildStrong WildUniverse
  WildNatTrans WildFunctorCat WildEquivGpd WildZeroGpd
  WildYonedaZeroGpd WildNatEquiv.
From Quince.SyntheticHomotopy Require Import JoinCore JoinRecData.

Local Open Scope path_scope.
Local Open Scope wild_scope.

(** * 1. The 0-groupoid of recursion data *)

(** We begin by showing that [JoinRecData A B P] is a 0-groupoid, one
    piece at a time. *)
Global Instance hom_joinrecdata (A B P : Type) : Hom (JoinRecData A B P)
  := JoinRecPath.

Global Instance catid_joinrecdata (A B P : Type)
  : CatId (JoinRecData A B P).
Proof.
  intro f.
  bundle_joinrecpath.
  reflexivity.
Defined. (* data: a wild-category structure or cell *)

Global Instance catcomp_joinrecdata (A B P : Type)
  : CatComp (JoinRecData A B P).
Proof.
  intros f1 f2 f3 h1 h2.
  snapply Build_JoinRecPath; intros; cbn beta.
  + exact (hl h1 a @ hl h2 a).
  + exact (hr h1 b @ hr h2 b).
  + (* Some simple path algebra works as well. *)
    square_ind f3 h2 a b.
    square_ind f2 h1 a b.
    by interval_ind f1 a b.
Defined. (* data: a wild-category structure or cell *)

Global Instance is0gpd_joinrecdata (A B P : Type)
  : Is0Gpd (JoinRecData A B P).
Proof.
  intros f g h.
  snapply Build_JoinRecPath; intros; cbn beta.
  + exact (hl h a)^.
  + exact (hr h b)^.
  + (* Some simple path algebra works as well. *)
    square_ind g h a b.
    by interval_ind f a b.
Defined. (* data: a wild-category structure or cell *)

Definition joinrecdata_0gpd (A B P : Type) : ZeroGpd
  := Build_ZeroGpd (JoinRecData A B P) _ _ _ _.

(** The composite of two paths of data composes their components. *)
Example hl_cat_comp_joinrecdata {A B P : Type}
  {f1 f2 f3 : JoinRecData A B P} (h1 : f1 $-> f2) (h2 : f2 $-> f3) (a : A)
  : hl (cat_comp h1 h2) a = hl h1 a @ hl h2 a
  := idpath.

(** * 2. A 1-functor from types to 0-groupoids *)

(** [joinrecdata_0gpd A B] is a 1-functor that lands in [ZeroGpd], and
    the morphisms of [ZeroGpd] are 0-functors, so it's easy to get
    confused about the levels. First we need to show that the induced
    map is a morphism in [ZeroGpd], i.e. that it is a 0-functor. *)
Global Instance is0functor_joinrecdata_fun {A B P Q : Type} (g : P -> Q)
  : Is0Functor (@joinrecdata_fun A B P Q g).
Proof.
  intros f1 f2 h.
  snapply Build_JoinRecPath; intros; cbn.
  - exact (ap g (hl h a)).
  - exact (ap g (hr h b)).
  - square_ind f2 h a b.
    by interval_ind f1 a b.
Defined. (* data: a wild-category structure or cell *)

(** [joinrecdata_0gpd A B] is a 0-functor from [Type] to [ZeroGpd] (one
    level up). *)
Global Instance is0functor_joinrecdata_0gpd (A B : Type)
  : Is0Functor (joinrecdata_0gpd A B).
Proof.
  intros P Q g.
  exact (Build_Fun01 (joinrecdata_fun g)).
Defined. (* data: a wild-category structure or cell *)

(** [joinrecdata_0gpd A B] is a 1-functor from [Type] to [ZeroGpd]. *)
Global Instance is1functor_joinrecdata_0gpd (A B : Type)
  : Is1Functor (joinrecdata_0gpd A B).
Proof.
  snapply Build_Is1Functor.
  (* If [g1 g2 : P -> Q] are homotopic, then the induced maps are homotopic: *)
  - intros P Q g1 g2 h f; cbn in *.
    snapply Build_JoinRecPath; intros; cbn.
    1, 2: apply h.
    interval_ind f a b; cbn.
    apply concat_1p_p1.
  (* The identity map [P -> P] is sent to a map homotopic to the identity. *)
  - intros P f; cbn.
    bundle_joinrecpath; intros; cbn.
    apply ap_idmap.
  (* It respects composition. *)
  - intros P Q R g1 g2 f; cbn.
    bundle_joinrecpath; intros; cbn.
    exact (ap_compose g1 g2 _).
Defined. (* data: a wild-category structure or cell *)

Definition joinrecdata_0gpd_fun (A B : Type) : Fun11 Type ZeroGpd
  := Build_Fun11 _ _ (joinrecdata_0gpd A B).

(** * 3. [join_rec] as a natural equivalence of 0-groupoids *)

(** By the Yoneda lemma, it follows from [JoinRecData] being a
    1-functor that given [JoinRecData] in [J], we get a map
    [(J -> P) $-> (JoinRecData A B P)] of 0-groupoids which is natural
    in [P]. Below we will specialize to the case where [J] is
    [JoinT A B] with the canonical [JoinRecData]. *)
Definition join_nattrans_recdata {A B J : Type} (f : JoinRecData A B J)
  : WildNatTrans (opyon_0gpd J) (joinrecdata_0gpd_fun A B).
Proof.
  snapply Build_WildNatTrans.
  1: rapply opyoneda_0gpd.
  2: exact _.
  exact f.
Defined. (* data: a natural transformation *)

(** Thus we get a map [(JoinT A B -> P) $-> (JoinRecData A B P)] of
    0-groupoids, natural in [P]. The underlying map is
    [join_rec_inv A B P]. *)
Definition join_rec_inv_nattrans (A B : Type)
  : WildNatTrans (opyon_0gpd (JoinT A B)) (joinrecdata_0gpd_fun A B)
  := join_nattrans_recdata (joinrecdata_join A B).

Example join_rec_inv_nattrans_jl {A B P : Type} (f : JoinT A B -> P) (a : A)
  : jl (join_rec_inv_nattrans A B P f) a = f (joinl a)
  := idpath.

(** This natural transformation is in fact a natural equivalence of
    0-groupoids. *)
Definition join_rec_inv_natequiv (A B : Type)
  : NatEquiv (opyon_0gpd (JoinT A B)) (joinrecdata_0gpd_fun A B).
Proof.
  snapply Build_NatEquiv'.
  1: apply join_rec_inv_nattrans.
  intro P.
  apply isequiv_0gpd_issurjinj.
  snapply Build_IsSurjInj.
  - intros f; cbn in f.
    exists (join_rec f).
    apply join_rec_beta.
  - exact (@isinj_join_rec_inv A B P).
Defined. (* data: an equivalence of 0-groupoids *)

(** It will be handy to name the inverse natural equivalence. *)
Definition join_rec_natequiv (A B : Type)
  := natequiv_inverse (join_rec_inv_natequiv A B).

(** [join_rec_natequiv A B P] is an equivalence of 0-groupoids whose
    underlying function is definitionally [join_rec]. *)
Example join_rec_natequiv_check (A B P : Type)
  : equiv_fun_0gpd (join_rec_natequiv A B P) = @join_rec A B P
  := idpath.

(** It follows that [join_rec A B P] is a 0-functor. *)
Global Instance is0functor_join_rec (A B P : Type)
  : Is0Functor (B := hom (JoinT A B) P) (@join_rec A B P).
Proof.
  change (Is0Functor (equiv_fun_0gpd (join_rec_natequiv A B P))).
  exact _.
Defined. (* data: the action on paths of data *)

(** And that [join_rec A B] is natural. The [$==] in the statement is
    just [==], but we use wild notation so that we can invert and
    compose these with wild notation. *)
Definition join_rec_nat (A B : Type) {P Q : Type} (g : P -> Q)
  (f : JoinRecData A B P)
  : (join_rec (joinrecdata_fun g f) : hom (JoinT A B) Q) $== g o join_rec f.
Proof.
  exact (isnat (join_rec_natequiv A B) g f).
Defined. (* data: a homotopy, composed by later proofs *)

(** We restate the previous two results using [Join_rec] for
    convenience. *)
Definition Join_rec_homotopic (A B : Type) {P : Type}
  (fl  : A -> P) (fr  : B -> P) (fg  : forall a b, fl  a = fr  b)
  (fl' : A -> P) (fr' : B -> P) (fg' : forall a b, fl' a = fr' b)
  (hl : forall a, fl a = fl' a)
  (hr : forall b, fr b = fr' b)
  (hg : forall a b, fg a b @ hr b = hl a @ fg' a b)
  : Join_rec fl fr fg == Join_rec fl' fr' fg'
  := fmap (B := hom (JoinT A B) P) join_rec (Build_JoinRecPath _ _ _
      {| jl:=fl; jr:=fr; jg:=fg |} {| jl:=fl'; jr:=fr'; jg:=fg' |} hl hr hg).

Definition Join_rec_nat (A B : Type) {P Q : Type} (g : P -> Q)
  (fl : A -> P) (fr : B -> P) (fg : forall a b, fl a = fr b)
  : Join_rec (g o fl) (g o fr) (fun a b => ap g (fg a b))
    == g o Join_rec fl fr fg
  := join_rec_nat _ _ g {| jl:=fl; jr:=fr; jg:=fg |}.
