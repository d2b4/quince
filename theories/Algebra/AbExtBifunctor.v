(** Extensions as a bifunctor. The set [abext B A] of classes of short
    exact sequences, the same set pointed at the class of the split
    sequence, [pabext B A], and the abelian group [ab_ext B A] are each
    a bifunctor on [wild_op AbGroup × AbGroup]: contravariant in [B] by
    pulling back, covariant in [A] by pushing out, with homotopic maps
    acting by homotopic maps. Since [abext B A] is a set, a pointed
    homotopy into it is a homotopy.

    Re-proved from Coq-HoTT Algebra.AbSES.Ext ([is0bifunctor_ext] to
    [is1bifunctor_abext]). Coq-HoTT's [Ext'] (the set truncation of
    [AbSES']) is Quince's [AbExt.abext], its [Ext] (the pointed set
    truncation of [AbSES]) is [pabext] here, and its [ab_ext] is
    [AbExt.ab_ext]. Coq-HoTT obtains the bifunctors on [Ext] and
    [Ext'] by composing those on [AbSES] and [AbSES'] with the
    truncation functor ([is1bifunctor_postcompose]); here each is built
    from [AbExt]'s laws, since Quince's wild categories have no
    truncation functor. The bifunctor on [ab_ext] lands in
    [AbGroupWild]'s category.

    Contents:
    1. Homotopic maps
    2. The set of extensions
    3. The pointed set of extensions
    4. The group of extensions

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbSES.Ext (`is0bifunctor_ext` to
    `is1bifunctor_abext`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 85
    upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Truncations.Core.
From Quince.Hierarchy Require Import AlgebraStructures.
From Quince.Categories Require Import WildCore WildStrong WildUniverse WildOpposite
  WildPType WildBifunctor.
From Quince.Algebra Require Import GroupHom AbGroupWild AbSES AbSESPullback AbSESPullbackFunctor
  AbSESPullbackComplex AbSESPushout AbSESPushoutFunctor AbSESPushoutLaws AbExt.

Local Open Scope pointed_scope.
Local Open Scope wild_scope.

(** * 1. Homotopic maps *)

Section Homotopic.

  Context `{Univalence}.

  Lemma ab_ext_pullback_homotopic {A B B' : AbGroup} (f f' : B' -> B)
    `{!IsGroupHom (abgroup_op B') (abgroup_op B) f}
    `{!IsGroupHom (abgroup_op B') (abgroup_op B) f'} (p : f == f')
    : ab_ext_pullback (A := A) f == ab_ext_pullback f'.
  Proof.
    intro x; strip_truncations.
    exact (ap tr (abses_pullback_homotopic f f' p x)).
  Qed.

  Lemma ab_ext_pushout_homotopic {A A' B : AbGroup} (f f' : A -> A')
    `{!IsGroupHom (abgroup_op A) (abgroup_op A') f}
    `{!IsGroupHom (abgroup_op A) (abgroup_op A') f'} (p : f == f')
    : ab_ext_pushout (B := B) f == ab_ext_pushout f'.
  Proof.
    intro x; strip_truncations.
    exact (ap tr (abses_pushout_homotopic f f' p x)).
  Qed.

End Homotopic.

(** * 2. The set of extensions *)

Global Instance is0functor_abext10 `{Univalence} (A : AbGroup)
  : Is0Functor (fun B : wild_op AbGroup => abext B A)
  := fun B B' f => ab_ext_pullback f.1 (IsGroupHom0 := f.2).

Global Instance is1functor_abext10 `{Univalence} (A : AbGroup)
  : Is1Functor (fun B : wild_op AbGroup => abext B A).
Proof.
  snapply Build_Is1Functor.
  - intros B B' f g p; exact (ab_ext_pullback_homotopic _ _ p).
  - intros B; exact ab_ext_pullback_id.
  - intros B0 B1 B2 f g x; exact (ab_ext_pullback_compose g.1 f.1 x)^.
Defined. (* data: the functor's cells, computed with *)

Global Instance is0functor_abext01 `{Univalence} (B : AbGroup)
  : Is0Functor (abext B)
  := fun A A' f => ab_ext_pushout f.1 (IsGroupHom0 := f.2).

Global Instance is1functor_abext01 `{Univalence} (B : AbGroup)
  : Is1Functor (abext B).
Proof.
  snapply Build_Is1Functor.
  - intros A A' f g p; exact (ab_ext_pushout_homotopic _ _ p).
  - intros A; exact ab_ext_pushout_id.
  - intros A0 A1 A2 f g; exact (ab_ext_pushout_compose f.1 g.1).
Defined. (* data: the functor's cells, computed with *)

Global Instance is0bifunctor_abext `{Univalence}
  : Is0Bifunctor (abext : wild_op AbGroup -> AbGroup -> Type)
  := @Build_Is0Bifunctor'' _ _ _ _ _ _ _ abext (fun B => is0functor_abext01 B)
       (fun A => is0functor_abext10 A).

Global Instance is1bifunctor_abext `{Univalence}
  : Is1Bifunctor (abext : wild_op AbGroup -> AbGroup -> Type).
Proof.
  snapply Build_Is1Bifunctor''.
  - exact (fun B => is1functor_abext01 B).
  - exact (fun A => is1functor_abext10 A).
  - intros B B' g A A' f; exact (ab_ext_pushout_pullback f.1 g.1).
Defined. (* data: the bifunctor's interchange cells, computed with *)

Example fmap_abext01 `{Univalence} {A A' B : AbGroup} (f : A $-> A') (E : AbSES B A)
  : @fmap _ _ _ _ (abext B) (is0functor_abext01 B) A A' f (tr E)
    = tr (abses_pushout f.1 (IsGroupHom0 := f.2) E)
  := idpath.

(** * 3. The pointed set of extensions *)

(** [abext B A] pointed at the class of the split sequence. *)
Definition pabext (B A : AbGroup) : pType
  := Build_pType (abext B A) (abext_zero B A).

Example pabext_point (B A : AbGroup) : point (pabext B A) = tr (abses_split B A)
  := idpath.

(** A pointed homotopy into [pabext B A] is a homotopy, since it is a set. *)
Definition phomotopy_pabext {X : pType} {B A : AbGroup} {f g : X ->* pabext B A}
  (h : f == g) : f ==* g
  := Build_pHomotopy h (path_ishprop _ _).

Section Pointed.

  Context `{Univalence}.

  Definition pabext_pullback {A B B' : AbGroup} (f : B' $-> B) : pabext B A ->* pabext B' A
    := Build_pMap (ab_ext_pullback f.1 (IsGroupHom0 := f.2))
         (ap tr (point_eq (abses_pullback_pmap f.1 (IsGroupHom0 := f.2)))).

  Definition pabext_pushout {A A' B : AbGroup} (f : A $-> A') : pabext B A ->* pabext B A'
    := Build_pMap (ab_ext_pushout f.1 (IsGroupHom0 := f.2))
         (ap tr (point_eq (abses_pushout_pmap f.1 (IsGroupHom0 := f.2)))).

  Example pabext_pushout_tr {A A' B : AbGroup} (f : A $-> A') (E : AbSES B A)
    : pabext_pushout f (tr E) = tr (abses_pushout f.1 (IsGroupHom0 := f.2) E)
    := idpath.

  Example pabext_pullback_tr {A B B' : AbGroup} (f : B' $-> B) (E : AbSES B A)
    : pabext_pullback f (tr E) = tr (abses_pullback f.1 (IsGroupHom0 := f.2) E)
    := idpath.

  Global Instance is0functor_pabext10 (A : AbGroup)
    : Is0Functor (fun B : wild_op AbGroup => pabext B A)
    := fun B B' f => pabext_pullback f.

  Global Instance is1functor_pabext10 (A : AbGroup)
    : Is1Functor (fun B : wild_op AbGroup => pabext B A).
  Proof.
    snapply Build_Is1Functor.
    - intros B B' f g p; apply phomotopy_pabext.
      exact (ab_ext_pullback_homotopic _ _ p).
    - intros B; apply phomotopy_pabext; exact ab_ext_pullback_id.
    - intros B0 B1 B2 f g; apply phomotopy_pabext.
      exact (fun x => (ab_ext_pullback_compose g.1 f.1 x)^).
  Defined. (* data: the functor's cells, computed with *)

  Global Instance is0functor_pabext01 (B : AbGroup) : Is0Functor (pabext B)
    := fun A A' f => pabext_pushout f.

  Global Instance is1functor_pabext01 (B : AbGroup) : Is1Functor (pabext B).
  Proof.
    snapply Build_Is1Functor.
    - intros A A' f g p; apply phomotopy_pabext.
      exact (ab_ext_pushout_homotopic _ _ p).
    - intros A; apply phomotopy_pabext; exact ab_ext_pushout_id.
    - intros A0 A1 A2 f g; apply phomotopy_pabext.
      exact (ab_ext_pushout_compose f.1 g.1).
  Defined. (* data: the functor's cells, computed with *)

  Global Instance is0bifunctor_pabext
    : Is0Bifunctor (pabext : wild_op AbGroup -> AbGroup -> pType)
    := @Build_Is0Bifunctor'' _ _ _ _ _ _ _ pabext (fun B => is0functor_pabext01 B)
         (fun A => is0functor_pabext10 A).

  Global Instance is1bifunctor_pabext
    : Is1Bifunctor (pabext : wild_op AbGroup -> AbGroup -> pType).
  Proof.
    snapply Build_Is1Bifunctor''.
    - exact (fun B => is1functor_pabext01 B).
    - exact (fun A => is1functor_pabext10 A).
    - intros B B' g A A' f; apply phomotopy_pabext.
      exact (ab_ext_pushout_pullback f.1 g.1).
  Defined. (* data: the bifunctor's interchange cells, computed with *)

End Pointed.

(** * 4. The group of extensions *)

Section Group.

  Context `{Univalence}.

  Global Instance is0functor_ab_ext10 (A : AbGroup)
    : Is0Functor (fun B : wild_op AbGroup => ab_ext B A)
    := fun B B' f => abgroup_hom (A := ab_ext B A) (B := ab_ext B' A) (ab_ext_pullback f.1 (IsGroupHom0 := f.2))
         (hf := isgrouphom_ab_ext_pullback f.1 (IsGroupHom0 := f.2)).

  Global Instance is1functor_ab_ext10 (A : AbGroup)
    : Is1Functor (fun B : wild_op AbGroup => ab_ext B A).
  Proof.
    snapply Build_Is1Functor.
    - intros B B' f g p; exact (ab_ext_pullback_homotopic _ _ p).
    - intros B; exact ab_ext_pullback_id.
    - intros B0 B1 B2 f g x; exact (ab_ext_pullback_compose g.1 f.1 x)^.
  Defined. (* data: the functor's cells, computed with *)

  Global Instance is0functor_ab_ext01 (B : AbGroup) : Is0Functor (ab_ext B)
    := fun A A' f => abgroup_hom (A := ab_ext B A) (B := ab_ext B A') (ab_ext_pushout f.1 (IsGroupHom0 := f.2))
         (hf := isgrouphom_ab_ext_pushout f.1 (IsGroupHom0 := f.2)).

  Global Instance is1functor_ab_ext01 (B : AbGroup) : Is1Functor (ab_ext B).
  Proof.
    snapply Build_Is1Functor.
    - intros A A' f g p; exact (ab_ext_pushout_homotopic _ _ p).
    - intros A; exact ab_ext_pushout_id.
    - intros A0 A1 A2 f g; exact (ab_ext_pushout_compose f.1 g.1).
  Defined. (* data: the functor's cells, computed with *)

  Global Instance is0bifunctor_ab_ext
    : Is0Bifunctor (ab_ext : wild_op AbGroup -> AbGroup -> AbGroup)
    := @Build_Is0Bifunctor'' _ _ _ _ _ _ _ ab_ext (fun B => is0functor_ab_ext01 B)
         (fun A => is0functor_ab_ext10 A).

  Global Instance is1bifunctor_ab_ext
    : Is1Bifunctor (ab_ext : wild_op AbGroup -> AbGroup -> AbGroup).
  Proof.
    snapply Build_Is1Bifunctor''.
    - exact (fun B => is1functor_ab_ext01 B).
    - exact (fun A => is1functor_ab_ext10 A).
    - intros B B' g A A' f; exact (ab_ext_pushout_pullback f.1 g.1).
  Defined. (* data: the bifunctor's interchange cells, computed with *)

  Example fmap_ab_ext01 {A A' B : AbGroup} (f : A $-> A') (E : AbSES B A)
    : (@fmap _ _ _ _ (ab_ext B) (is0functor_ab_ext01 B) A A' f).1 (tr E)
      = tr (abses_pushout f.1 (IsGroupHom0 := f.2) E)
    := idpath.

End Group.
