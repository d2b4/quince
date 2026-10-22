(** Pushout of short exact sequences along a homomorphism as a
    functor of wild 1-groupoids, and as a pointed map. Path data
    [E -> F] give path data between the pushouts along [f : A -> A'],
    which makes pushing out a 1-functor, so its action on paths is
    computed by its action on path data. The pushout of the split
    sequence is the split sequence, so pushing out is a
    basepoint-preserving functor and a pointed map.

    Re-proved from Coq-HoTT Algebra.AbSES.Pushout
    ([is0functor_abses_pushout] to [abses_pushout_pmap]). The action on
    paths, [ap_abses_pushout_data], is [AbSESPathData.abses_ap_fmap] at
    [abses_pushout f], as in [AbSESPullbackFunctor];
    [abses_pushout_path_data_1] is [fmap_id] through [path_mor], where
    Coq-HoTT moves across a coset; the 2-cells are checked on
    representatives of the pushout.

    Contents:
    1. The action on path data
    2. The action on paths
    3. The split sequence

    Layer: Algebra.
    Dependencies: GroupHom, QuotientGroup, Biproduct, BiprodFunctor,
    AbPushout, AbPushoutMaps, AbGroupPath, AbSES, AbSESPath, AbSESWild,
    AbSESPathData, AbSESPullback, AbSESPushout; Categories Category, WildCore,
    WildStrong, WildBasepointFunctor; Hierarchy Operations, Notations,
    Monoid, Group, AlgebraStructures; HoTT Basics, Types, Truncations,
    Colimits.Quotient, Pointed.Core.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Pointed.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Categories Require Import Category WildCore WildBasepointFunctor WildStrong.
From Quince.Algebra Require Import GroupHom QuotientGroup Biproduct BiprodFunctor AbPushout
  AbPushoutMaps AbGroupPath AbSES AbSESPath AbSESWild AbSESPathData AbSESPullback AbSESPushout.

Local Open Scope wild_scope.
Local Open Scope pointed_scope.

#[local] Existing Instance abgroup_const.

(** * 1. The action on path data *)

Section Fmap.

  Context `{Univalence} {A A' B : AbGroup} (f : A -> A')
    `{!IsGroupHom (abgroup_op A) (abgroup_op A') f}.

  (** [[(a', e)] ↦ [(a', phi e)]]. *)
  Definition abses_pushout_fmap_map {E F : AbSES B A} (p : abses_path_data_iso E F)
    : abses_pushout f E -> abses_pushout f F
    := functor_ab_pushout f (abses_inclusion E) f (abses_inclusion F) idmap idmap p.1
         (fun _ => idpath) (fun a => (fst p.2 a)^).

  Definition abses_pushout_fmap {E F : AbSES B A} (p : abses_path_data_iso E F)
    : abses_path_data_iso (abses_pushout f E) (abses_pushout f F).
  Proof.
    refine (abses_path_data_to_iso (abses_pushout_fmap_map p; (_, _, _))).
    - intro a'; apply functor_ab_pushout_inl.
    - srapply Quotient_ind_hprop; intros [a' e]; cbn.
      exact (ap (abgroup_op B _) (snd p.2 e @ ap (abses_projection F) (monoid_unit_l _)^)).
  Defined. (* data: path data, read by is0functor_abses_pushout *)

  Global Instance is0functor_abses_pushout : Is0Functor (abses_pushout (B := B) f)
    := fun E F p => abses_pushout_fmap p.

  Global Instance is1functor_abses_pushout : Is1Functor (abses_pushout (B := B) f).
  Proof.
    snapply Build_Is1Functor.
    - intros E F p q h; srapply Quotient_ind_hprop; intros [a' e]; cbn.
      exact (ap (fun w => qclass _ (abgroup_op A' a' (abgroup_unit A'),
                                    abgroup_op F (abgroup_unit F) w)) (h e)).
    - intro E; srapply Quotient_ind_hprop; intros [a' e]; cbn.
      exact (ap (qclass _) (path_prod' (monoid_unit_r _) (monoid_unit_l _))).
    - intros E F G p q; srapply Quotient_ind_hprop; intros [a' e]; cbn.
      exact (ap (qclass _) (path_prod' (monoid_unit_r _)^
               (ap (abgroup_op G (abgroup_unit G)) (ap q.1 (monoid_unit_l _)^)))).
  Defined. (* data: a wild-category structure or cell, computed with *)

  (** The action on the identity path data is the identity. *)
  Definition abses_pushout_path_data_1 {E : AbSES B A}
    : fmap (abses_pushout f) (cat_id E) = cat_id (abses_pushout f E)
    := path_mor (fmap_id (abses_pushout f) E).

End Fmap.

Example abses_pushout_fmap_map_class `{Univalence} {A A' B : AbGroup} (f : A -> A')
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} {E F : AbSES B A}
  (p : abses_path_data_iso E F) (a' : A') (e : E)
  : abses_pushout_fmap_map f p (qclass _ (a', e))
    = qclass _ (abgroup_op A' a' (abgroup_unit A'), abgroup_op F (abgroup_unit F) (p.1 e))
  := idpath.

(** * 2. The action on paths *)

Definition ap_abses_pushout_data `{Univalence} {A A' B : AbGroup} (f : A -> A')
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} {E F : AbSES B A}
  (p : abses_path_data_iso E F)
  : ap (abses_pushout f) (equiv_path_abses_iso p)
    = equiv_path_abses_iso (fmap (abses_pushout f) p)
  := abses_ap_fmap (abses_pushout f) p.

Lemma ap_abses_pushout `{Univalence} {A A' B : AbGroup} (f : A -> A')
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} {E F : AbSES B A} (p : E = F)
  : ap (abses_pushout f) p
    = equiv_path_abses_iso (fmap (abses_pushout f) (equiv_path_abses_iso^-1 p)).
Proof.
  refine (_ @ ap_abses_pushout_data f _).
  exact (ap (ap (abses_pushout f)) (eisretr _ p)^).
Defined. (* data: a path between paths, computed with *)

(** * 3. The split sequence *)

Section Point.

  Context `{Univalence} {A A' B : AbGroup} (f : A -> A')
    `{!IsGroupHom (abgroup_op A) (abgroup_op A') f}.

  Local Notation P := (abses_pushout (B := B) f (abses_split B A)).

  (** [[(a', (a, b))] ↦ (a' + f a, b)]. *)
  Definition abses_pushout_point_map : P -> abses_split B A'
    := ab_pushout_rec f (abses_inclusion (abses_split B A))
         (opY := abgroup_op (abses_split B A')) (abses_inclusion (abses_split B A'))
         (functor_prod f idmap) (fun _ => idpath).

  (** Path data from the pushout of the split sequence to the split
      sequence. *)
  Definition abses_pushout_point' : abses_path_data_iso P (abses_split B A').
  Proof.
    refine (abses_path_data_to_iso (abses_pushout_point_map; (_, _, _))).
    - intro a'; apply ab_pushout_rec_beta_inl.
    - srapply Quotient_ind_hprop; intros [a' [a b]]; reflexivity.
  Defined. (* data: path data, read by abses_pushout' *)

  Definition abses_pushout_point : P = abses_split B A'
    := equiv_path_abses_iso abses_pushout_point'.

  (** Pushing out as a basepoint-preserving functor. *)
  Definition abses_pushout' : BasepointPreservingFunctor (AbSES B A) (AbSES B A').
  Proof.
    snapply Build_BasepointPreservingFunctor.
    - exact (abses_pushout f).
    - exact _.
    - exact abses_pushout_point'.
  Defined. (* data: a basepoint-preserving functor, computed with *)

  (** Pushing out as a pointed map. *)
  Definition abses_pushout_pmap : pabses B A ->* pabses B A'
    := to_pointed abses_pushout'.

End Point.

Example abses_pushout_point_map_class `{Univalence} {A A' B : AbGroup} (f : A -> A')
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} (a' : A') (a : A) (b : B)
  : abses_pushout_point_map f (qclass _ (a', (a, b)))
    = (abgroup_op A' a' (f a), abgroup_op B (abgroup_unit B) b)
  := idpath.

Example abses_pushout'_apply `{Univalence} {A A' B : AbGroup} (f : A -> A')
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} (E : AbSES B A)
  : abses_pushout' f E = abses_pushout f E
  := idpath.
