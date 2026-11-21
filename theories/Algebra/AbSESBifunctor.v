(** Short exact sequences of abelian groups as a bifunctor. Pulling
    back along [B' -> B] makes [AbSES B A] a contravariant functor of
    [B], pushing out along [A -> A'] makes it a covariant functor of
    [A], both as types and, with the split sequence as base point, as
    pointed types; homotopic maps act by homotopic maps. Since pushing
    out and pulling back commute, the unpointed sequences are a
    bifunctor [wild_op AbGroup -> AbGroup -> Type]. The pointed
    bifunctor needs the Baer sum's H-space structure, and is in
    [SyntheticHomotopy.AbSESHSpace].

    Re-proved from Coq-HoTT Algebra.AbSES.Pullback
    ([is0functor_abses'10] to [is1functor_abses10]),
    Algebra.AbSES.Pushout ([is0functor_abses'01] to
    [is1functor_abses01]) and Algebra.AbSES.BaerSum
    ([is0bifunctor_abses'], [is1bifunctor_abses']). Coq-HoTT's
    [AbSES'] and [AbSES] are Quince's [AbSES] and
    [AbSESPathData.pabses]; the wild category of abelian groups is
    [AbGroupWild]'s, and its opposite [WildOpposite.wild_op].

    Contents:
    1. Functoriality in the first variable, by pulling back
    2. Functoriality in the second variable, by pushing out
    3. The bifunctor

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbSES.Pullback
    (`is0functor_abses'10` to `is1functor_abses10`), AbSES.Pushout
    (`is0functor_abses'01` to `is1functor_abses01`), AbSES.BaerSum
    (`is0bifunctor_abses'`, `is1bifunctor_abses'`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 69 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import AlgebraStructures.
From Quince.Categories Require Import WildCore WildStrong WildUniverse WildOpposite
  WildPType WildBifunctor.
From Quince.Algebra Require Import AbGroupWild AbSES AbSESPathData AbSESPullback
  AbSESPullbackFunctor AbSESPullbackLaws AbSESPullbackComplex AbSESPushout AbSESPushoutFunctor
  AbSESPushoutLaws AbSESBaerSum.

Local Open Scope wild_scope.

(** * 1. Functoriality in the first variable, by pulling back *)

Global Instance is0functor_abses10 (A : AbGroup)
  : Is0Functor (fun B : wild_op AbGroup => AbSES B A)
  := fun B B' f => abses_pullback f.1 (IsGroupHom0 := f.2).

Global Instance is1functor_abses10 `{Univalence} (A : AbGroup)
  : Is1Functor (fun B : wild_op AbGroup => AbSES B A).
Proof.
  snapply Build_Is1Functor.
  - intros B B' f g p; exact (abses_pullback_homotopic _ _ p).
  - intros B; exact abses_pullback_id.
  - intros B0 B1 B2 f g E; exact (abses_pullback_compose g.1 f.1 E)^.
Defined. (* data: the functor's cells, computed with *)

Global Instance is0functor_pabses10 `{Univalence} (A : AbGroup)
  : Is0Functor (fun B : wild_op AbGroup => pabses B A)
  := fun B B' f => abses_pullback_pmap f.1 (IsGroupHom0 := f.2).

Global Instance is1functor_pabses10 `{Univalence} (A : AbGroup)
  : Is1Functor (fun B : wild_op AbGroup => pabses B A).
Proof.
  snapply Build_Is1Functor.
  - intros B B' f g p; exact (abses_pullback_phomotopic _ _ p).
  - intros B; exact abses_pullback_pmap_id.
  - intros B0 B1 B2 f g; exact (abses_pullback_pcompose g.1 f.1)^$.
Defined. (* data: the functor's cells, computed with *)

Example fmap_abses10 {A B B' : AbGroup} (f : B' $-> B) (E : AbSES B A)
  : fmap (fun B : wild_op AbGroup => AbSES B A) (a := B) (b := B') f E
    = abses_pullback f.1 (IsGroupHom0 := f.2) E
  := idpath.

(** * 2. Functoriality in the second variable, by pushing out *)

Global Instance is0functor_abses01 `{Univalence} (B : AbGroup)
  : Is0Functor (AbSES B)
  := fun A A' f => abses_pushout f.1 (IsGroupHom0 := f.2).

Global Instance is1functor_abses01 `{Univalence} (B : AbGroup)
  : Is1Functor (AbSES B).
Proof.
  snapply Build_Is1Functor.
  - intros A A' f g p; exact (abses_pushout_homotopic _ _ p).
  - intros A; exact abses_pushout_id.
  - intros A0 A1 A2 f g; exact (abses_pushout_compose f.1 g.1).
Defined. (* data: the functor's cells, computed with *)

Global Instance is0functor_pabses01 `{Univalence} (B : AbGroup)
  : Is0Functor (pabses B)
  := fun A A' f => abses_pushout_pmap f.1 (IsGroupHom0 := f.2).

Global Instance is1functor_pabses01 `{Univalence} (B : AbGroup)
  : Is1Functor (pabses B).
Proof.
  snapply Build_Is1Functor.
  - intros A A' f g p; exact (abses_pushout_phomotopic _ _ p).
  - intros A; exact abses_pushout_pmap_id.
  - intros A0 A1 A2 f g; exact (abses_pushout_pcompose f.1 g.1).
Defined. (* data: the functor's cells, computed with *)

Example fmap_abses01 `{Univalence} {A A' B : AbGroup} (f : A $-> A') (E : AbSES B A)
  : (fmap (AbSES B) f : AbSES B A -> AbSES B A') E = abses_pushout f.1 (IsGroupHom0 := f.2) E
  := idpath.

(** * 3. The bifunctor *)

Global Instance is0bifunctor_abses `{Univalence}
  : Is0Bifunctor (AbSES : wild_op AbGroup -> AbGroup -> Type)
  := @Build_Is0Bifunctor'' _ _ _ _ _ _ _ AbSES (fun B => is0functor_abses01 B)
       (fun A => is0functor_abses10 A).

Global Instance is1bifunctor_abses `{Univalence}
  : Is1Bifunctor (AbSES : wild_op AbGroup -> AbGroup -> Type).
Proof.
  snapply Build_Is1Bifunctor''.
  - exact (fun B => is1functor_abses01 B).
  - exact (fun A => is1functor_abses10 A).
  - intros B B' g A A' f E; cbn.
    exact (abses_pushout_pullback_reorder E f.1 g.1).
Defined. (* data: the bifunctor's interchange cells, computed with *)
