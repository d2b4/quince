(** Functoriality of the join: [functor_join f g] maps
    [JoinT A B -> JoinT C D], it respects composition, identities and
    homotopies, so it preserves equivalences, and the join is a
    1-bifunctor on [Type].

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.Core (lines 574-676); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md) and imports Coq-HoTT's WildCat, above
    the kernel line, so it is re-proved here onto Quince's wild
    categories, with upstream's proofs. [Build_Is0Bifunctor'] and
    [Build_Is1Bifunctor'] build the bifunctor from the functor on
    pairs, as upstream's do.

    Contents:
    1. The functor and its laws
    2. Equivalences
    3. The join as a bifunctor

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Join.Core (lines 574–676:
    section FunctorJoin, functor_join, its laws, equiv_functor_join, the
    bifunctor instances); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 91
    upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import WildCore WildStrong
  WildUniverse WildProd WildBifunctor.
From Quince.SyntheticHomotopy Require Import JoinCore JoinRecData JoinPaths.

Local Open Scope path_scope.
Local Open Scope wild_scope.

(** * 1. The functor and its laws *)

(** In some cases, we'll need to refer to the recursion data that
    defines [functor_join], so we make it a separate definition. *)
Definition functor_join_recdata {A B C D} (f : A -> C) (g : B -> D)
  : JoinRecData A B (JoinT C D)
  := {| jl := joinl o f; jr := joinr o g;
        jg := fun a b => jglue (f a) (g b); |}.

Definition functor_join {A B C D} (f : A -> C) (g : B -> D)
  : JoinT A B -> JoinT C D
  := join_rec (functor_join_recdata f g).

Example functor_join_joinl {A B C D} (f : A -> C) (g : B -> D) (a : A)
  : functor_join f g (joinl a) = joinl (f a)
  := idpath.

Definition functor_join_beta_jglue {A B C D : Type} (f : A -> C)
  (g : B -> D) (a : A) (b : B)
  : ap (functor_join f g) (jglue a b) = jglue (f a) (g b)
  := join_rec_beta_jg _ a b.

Definition functor_join_beta_zigzag {A B C D : Type} (f : A -> C)
  (g : B -> D) (a a' : A) (b : B)
  : ap (functor_join f g) (zigzag a a' b) = zigzag (f a) (f a') (g b)
  := Join_rec_beta_zigzag _ _ _ a a' b.

Definition functor_join_compose {A B C D E F}
  (f : A -> C) (g : B -> D) (h : C -> E) (i : D -> F)
  : functor_join (h o f) (i o g) == functor_join h i o functor_join f g.
Proof.
  snapply Join_ind_FlFFr.
  1,2: reflexivity.
  intros a b.
  simpl.
  apply equiv_p1_1q.
  lhs napply functor_join_beta_jglue; symmetry.
  lhs nrefine (ap _ (functor_join_beta_jglue _ _ _ _)).
  napply (functor_join_beta_jglue _ _ (f a) (g b)).
Defined. (* data: a homotopy, the bifunctor's cell *)

Definition functor_join_idmap {A B}
  : functor_join idmap idmap == (idmap : JoinT A B -> JoinT A B).
Proof.
  snapply Join_ind_FlFr.
  1,2: reflexivity.
  intros a b.
  simpl.
  apply equiv_p1_1q.
  lhs napply functor_join_beta_jglue.
  symmetry; apply ap_idmap.
Defined. (* data: a homotopy, the bifunctor's cell *)

Definition functor2_join {A B C D} {f f' : A -> C} {g g' : B -> D}
  (h : f == f') (k : g == g')
  : functor_join f g == functor_join f' g'.
Proof.
  srapply Join_ind_FlFr.
  - simpl; intros; apply ap, h.
  - simpl; intros; apply ap, k.
  - intros a b; cbn beta.
    lhs napply (functor_join_beta_jglue _ _ _ _ @@ 1).
    symmetry.
    lhs napply (1 @@ functor_join_beta_jglue _ _ _ _).
    apply join_natsq.
Defined. (* data: a homotopy, the bifunctor's cell *)

(** * 2. Equivalences *)

Global Instance isequiv_functor_join {A B C D}
  (f : A -> C) `{!IsEquiv f} (g : B -> D) `{!IsEquiv g}
  : IsEquiv (functor_join f g).
Proof.
  snapply isequiv_adjointify.
  - exact (functor_join f^-1 g^-1).
  - etransitivity.
    1: symmetry; apply functor_join_compose.
    etransitivity.
    1: exact (functor2_join (eisretr f) (eisretr g)).
    exact functor_join_idmap.
  - etransitivity.
    1: symmetry; apply functor_join_compose.
    etransitivity.
    1: exact (functor2_join (eissect f) (eissect g)).
    apply functor_join_idmap.
Defined. (* computes: its inverse is functor_join of the inverses *)

Definition equiv_functor_join {A B C D} (f : A <~> C) (g : B <~> D)
  : JoinT A B <~> JoinT C D := Build_Equiv _ _ (functor_join f g) _.

Example equiv_functor_join_joinr {A B C D} (f : A <~> C) (g : B <~> D)
  (b : B)
  : equiv_functor_join f g (joinr b) = joinr (g b)
  := idpath.

(** * 3. The join as a bifunctor *)

Global Instance is0functor_join_uncurried
  : Is0Functor (uncurry JoinT).
Proof.
  intros A B [f g].
  exact (functor_join f g).
Defined. (* data: a wild-category structure or cell *)

Global Instance is0bifunctor_join : Is0Bifunctor JoinT
  := Build_Is0Bifunctor' JoinT.

Global Instance is1functor_join_uncurried
  : Is1Functor (uncurry JoinT).
Proof.
  snapply Build_Is1Functor.
  - intros A B f g [p q].
    exact (functor2_join p q).
  - intros A; exact functor_join_idmap.
  - intros A B C [f g] [h k].
    exact (functor_join_compose f g h k).
Defined. (* data: a wild-category structure or cell *)

Global Instance is1bifunctor_join : Is1Bifunctor JoinT
  := Build_Is1Bifunctor' JoinT.
