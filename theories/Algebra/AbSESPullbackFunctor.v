(** Pullback of short exact sequences along a homomorphism as a
    functor of wild 1-groupoids, and as a pointed map. Path data
    [E -> F] give path data between the pullbacks along [f : B' -> B],
    which makes pulling back a 1-functor, so its action on paths is
    computed by its action on path data. The pullback of the split
    sequence is the split sequence, so pulling back is a
    basepoint-preserving functor and a pointed map.

    Re-proved from Coq-HoTT Algebra.AbSES.Pullback
    ([is0functor_abses_pullback] to [abses_pullback_pmap]). The action
    on paths, [ap_abses_pullback_data], is [AbSESPathData.abses_ap_fmap]
    at [abses_pullback f]; the isomorphism of the split sequence's
    pullback with the split sequence is written out, where Coq-HoTT
    builds it from [ab_biprod_corec] and [grp_pullback_corec].

    Contents:
    1. The action on path data
    2. The action on paths
    3. The split sequence

    Layer: Algebra.
    Dependencies: GroupHom, Biproduct, GroupPullback, AbPullback,
    AbGroupPath, AbSES, AbSESPath, AbSESWild, AbSESPathData,
    AbSESPullback; Categories WildCore, WildBasepointFunctor; Hierarchy
    Operations, Notations, Monoid, Group, AlgebraStructures; HoTT
    Basics, Types, Pointed.Core.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Categories Require Import WildCore WildBasepointFunctor.
From Quince.Algebra Require Import GroupHom Biproduct GroupPullback AbPullback AbGroupPath
  AbSES AbSESPath AbSESWild AbSESPathData AbSESPullback.

Local Open Scope wild_scope.
Local Open Scope pointed_scope.

(** * 1. The action on path data *)

Section Fmap.

  Context {A B B' : AbGroup} (f : B' -> B) `{!IsGroupHom (abgroup_op B') (abgroup_op B) f}.

  (** [(e, b') ↦ (phi e, b')]. *)
  Definition abses_pullback_fmap_map {E F : AbSES B A} (p : abses_path_data_iso E F)
    : abses_pullback f E -> abses_pullback f F
    := functor_grp_pullback (abses_projection E) f (abses_projection F) f idmap p.1 idmap
         (fun e => (snd p.2 e)^) (fun _ => idpath).

  Definition abses_pullback_fmap {E F : AbSES B A} (p : abses_path_data_iso E F)
    : abses_path_data_iso (abses_pullback f E) (abses_pullback f F).
  Proof.
    snrefine ((Build_Equiv _ _ (abses_pullback_fmap_map p) _; _); (_, _)).
    - exact (isequiv_functor_grp_pullback _ _ _ _ _ _ _ _ _).
    - exact (isgrouphom_functor_grp_pullback _ _ _ _ _ _ _ _ _).
    - intro a; apply path_sigma_hprop; cbn.
      exact (path_prod' (fst p.2 a) idpath).
    - intro x; reflexivity.
  Defined. (* data: path data, read by is0functor_abses_pullback *)

  Global Instance is0functor_abses_pullback : Is0Functor (abses_pullback (A := A) f)
    := fun E F p => abses_pullback_fmap p.

  Global Instance is1functor_abses_pullback : Is1Functor (abses_pullback (A := A) f).
  Proof.
    snapply Build_Is1Functor.
    - intros E F p q h x; apply path_sigma_hprop; cbn.
      exact (path_prod' (h _) idpath).
    - intros E x; apply path_sigma_hprop; reflexivity.
    - intros E F G p q x; apply path_sigma_hprop; reflexivity.
  Defined. (* data: a wild-category structure or cell, computed with *)

End Fmap.

Example abses_pullback_fmap_pr1 {A B B' : AbGroup} (f : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f} {E F : AbSES B A}
  (p : abses_path_data_iso E F) (x : abses_pullback f E)
  : grp_pullback_pr1 (abses_projection F) f (abses_pullback_fmap_map f p x)
    = p.1 (grp_pullback_pr1 (abses_projection E) f x)
  := idpath.

(** * 2. The action on paths *)

Definition ap_abses_pullback_data `{Univalence} {A B B' : AbGroup} (f : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f} {E F : AbSES B A}
  (p : abses_path_data_iso E F)
  : ap (abses_pullback f) (equiv_path_abses_iso p)
    = equiv_path_abses_iso (fmap (abses_pullback f) p)
  := abses_ap_fmap (abses_pullback f) p.

Lemma ap_abses_pullback `{Univalence} {A B B' : AbGroup} (f : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f} {E F : AbSES B A} (p : E = F)
  : ap (abses_pullback f) p
    = equiv_path_abses_iso (fmap (abses_pullback f) (equiv_path_abses_iso^-1 p)).
Proof.
  refine (_ @ ap_abses_pullback_data f _).
  exact (ap (ap (abses_pullback f)) (eisretr _ p)^).
Defined. (* data: a path between paths, computed with *)

(** * 3. The split sequence *)

Section Point.

  Context {A B B' : AbGroup} (f : B' -> B) `{!IsGroupHom (abgroup_op B') (abgroup_op B) f}.

  Local Notation P := (abses_pullback (A := A) f (abses_split B A)).

  (** [((a, b), b') ↦ (a, b')]. *)
  Definition abses_pullback_point_map (x : P) : abses_split B' A
    := (fst (grp_pullback_pr1 _ _ x), grp_pullback_pr2 _ _ x).

  Definition abses_pullback_point_inv (y : abses_split B' A) : P
    := (((fst y, f (snd y)), snd y); idpath).

  Global Instance isequiv_abses_pullback_point_map : IsEquiv abses_pullback_point_map.
  Proof.
    snapply isequiv_adjointify.
    - exact abses_pullback_point_inv.
    - intro y; reflexivity.
    - intros [[[a b] b'] c]; apply path_sigma_hprop; cbn in c |- *.
      exact (path_prod' (path_prod' idpath c^) idpath).
  Defined. (* data: an equivalence, read by abses_pullback_point' *)

  (** Path data from the pullback of the split sequence to the split
      sequence. *)
  Global Instance isgrouphom_abses_pullback_point_map
    : IsGroupHom (abgroup_op P) (abgroup_op (abses_split B' A)) abses_pullback_point_map.
  Proof.
    constructor; intros x y; reflexivity.
  Defined. (* data: a homomorphism proof, read by abses_pullback_point' *)

  Definition abses_pullback_point'
    : abses_path_data_iso P (abses_split B' A)
    := ((Build_Equiv _ _ abses_pullback_point_map _; isgrouphom_abses_pullback_point_map);
        (fun _ => idpath, fun _ => idpath)).

  Definition abses_pullback_point `{Univalence} : P = abses_split B' A
    := equiv_path_abses_iso abses_pullback_point'.

  (** Pulling back as a basepoint-preserving functor. *)
  Definition abses_pullback' : BasepointPreservingFunctor (AbSES B A) (AbSES B' A).
  Proof.
    snapply Build_BasepointPreservingFunctor.
    - exact (abses_pullback f).
    - exact _.
    - exact abses_pullback_point'.
  Defined. (* data: a basepoint-preserving functor, computed with *)

  (** Pulling back as a pointed map. *)
  Definition abses_pullback_pmap `{Univalence} : pabses B A ->* pabses B' A
    := to_pointed abses_pullback'.

End Point.

Example abses_pullback_point_map_inclusion {A B B' : AbGroup} (f : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f} (a : A)
  : abses_pullback_point_map f (abses_inclusion (abses_pullback f (abses_split B A)) a)
    = (a, abgroup_unit B')
  := idpath.

Example abses_pullback_point_inv_pr2 {A B B' : AbGroup} (f : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f} (a : A) (b : B')
  : grp_pullback_pr2 _ _ (abses_pullback_point_inv (A := A) f (a, b)) = b
  := idpath.

Example abses_pullback'_apply {A B B' : AbGroup} (f : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f} (E : AbSES B A)
  : abses_pullback' f E = abses_pullback f E
  := idpath.
