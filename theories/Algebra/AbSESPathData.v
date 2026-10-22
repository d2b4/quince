(** Path data of short exact sequences against paths, and the loops
    of the split sequence. Under univalence the path read from path
    data ([AbSESPath.equiv_path_abses_iso]) sends the identity, the
    inverse and the composite of [AbSESWild] to [idpath], the inverse
    and the concatenation of paths, and a 1-functor's action on path
    data to its action on paths. A basepoint-preserving functor between
    types of sequences is then a pointed map ([to_pointed]), and its
    pointed transformations are the pointed homotopies of those maps.
    [AbSESLoops] computes the loops at the split sequence.

    Re-proved from Coq-HoTT Algebra.AbSES.Core ([equiv_path_abses_1],
    [equiv_path_absesV_1], [abses_path_data_V],
    [abses_path_compose_beta], [abses_path_data_compose_beta],
    [equiv_path_data_homotopy], [pmap_abses_const], [to_pointed],
    [pmap_abses_const_to_pointed], [abses_ap_fmap],
    [to_pointed_compose], [equiv_ptransformation_phomotopy]). The
    pointed type of sequences is [pabses B A], as the record [AbSES] is
    a type here.

    Contents:
    1. Path data against paths
    2. Pointed functors and transformations

    Layer: Algebra.
    Dependencies: AbGroupPath, AbSES, AbSESPath, AbSESWild; Categories
    Category, WildCore, WildStrong, WildBasepointFunctor, WildGroupoid,
    WildNatTrans, WildNatEquiv; Hierarchy Operations, Notations, Monoid,
    Group, AlgebraStructures; HoTT Basics, Types, Pointed.Core.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Categories Require Import Category WildCore WildBasepointFunctor WildStrong
  WildGroupoid WildNatTrans WildNatEquiv.
From Quince.Algebra Require Import AbGroupPath AbSES AbSESPath AbSESWild.

Local Open Scope wild_scope.
Local Open Scope pointed_scope.

(** * 1. Path data against paths *)

Section PathData.

  Context `{Univalence} {B A : AbGroup}.

  Definition equiv_path_abses_1 {E : AbSES B A}
    : equiv_path_abses_iso (cat_id E) = idpath
    := eisretr equiv_path_abses_iso idpath.

  Definition equiv_path_absesV_1 {E : AbSES B A}
    : equiv_path_abses_iso^-1 (idpath E) = cat_id E
    := idpath.

  Definition abses_path_data_V {E F : AbSES B A} (p : E $-> F)
    : (equiv_path_abses_iso p)^ = equiv_path_abses_iso p^$.
  Proof.
    revert p.
    equiv_intro (equiv_path_abses_iso (E := E) (F := F))^-1 p; induction p.
    refine (ap _ (eisretr _ _) @ _).
    exact (equiv_path_abses_1^ @ ap equiv_path_abses_iso (path_mor (fun e => idpath))).
  Defined. (* data: a path between paths, computed with *)

  (** Concatenation of paths is composition of path data. *)
  Definition abses_path_compose_beta {E F G : AbSES B A} (p : E = F) (q : F = G)
    : p @ q = equiv_path_abses_iso
                (cat_comp (equiv_path_abses_iso^-1 p) (equiv_path_abses_iso^-1 q)).
  Proof.
    induction p, q.
    exact (equiv_path_abses_1^ @ ap equiv_path_abses_iso (path_mor (fun e => idpath))).
  Defined. (* data: a path between paths, computed with *)

  Definition abses_path_data_compose_beta {E F G : AbSES B A} (p : E $-> F) (q : F $-> G)
    : equiv_path_abses_iso p @ equiv_path_abses_iso q = equiv_path_abses_iso (cat_comp p q).
  Proof.
    revert p q.
    equiv_intro (equiv_path_abses_iso (E := E) (F := F))^-1 x.
    equiv_intro (equiv_path_abses_iso (E := F) (F := G))^-1 y.
    exact ((eisretr _ _ @@ eisretr _ _) @ abses_path_compose_beta x y).
  Defined. (* data: a path between paths, computed with *)

  (** Transformations between families of sequences are homotopies. *)
  Definition equiv_path_data_homotopy {X : Type} (f g : X -> AbSES B A)
    : (f $=> g) <~> f == g
    := equiv_functor_forall_id (fun x => equiv_path_abses_iso).

End PathData.

Example equiv_path_abses_1_split `{Univalence} (B A : AbGroup)
  : equiv_path_abses_iso (cat_id (abses_split B A)) = idpath
  := equiv_path_abses_1.

(** * 2. Pointed functors and transformations *)

(** The pointed type of sequences, at the split sequence. *)
Definition pabses (B A : AbGroup) : pType := [AbSES B A, abses_split B A].

Definition pmap_abses_const {B' A' B A : AbGroup}
  : BasepointPreservingFunctor (AbSES B A) (AbSES B' A').
Proof.
  snapply Build_BasepointPreservingFunctor.
  - exact (fun _ => abses_split B' A').
  - exact _.
  - exact (cat_id (abses_split B' A')).
Defined. (* data: a basepoint-preserving functor, computed with *)

Definition to_pointed `{Univalence} {B' A' B A : AbGroup}
  (f : BasepointPreservingFunctor (AbSES B A) (AbSES B' A'))
  : pabses B A ->* pabses B' A'
  := Build_pMap f (equiv_path_abses_iso (bp_pointed f)).

Lemma pmap_abses_const_to_pointed `{Univalence} {B' A' B A : AbGroup}
  : pconst ==* to_pointed (@pmap_abses_const B' A' B A).
Proof.
  snapply Build_pHomotopy.
  1: reflexivity.
  apply moveL_pV.
  refine (concat_1p _ @ _).
  exact equiv_path_abses_1.
Defined. (* data: a pointed homotopy, computed with *)

Lemma abses_ap_fmap `{Univalence} {B0 B1 A0 A1 : AbGroup}
  (f : AbSES B0 A0 -> AbSES B1 A1) `{!Is0Functor f, !Is1Functor f}
  {E F : AbSES B0 A0} (p : E $-> F)
  : ap f (equiv_path_abses_iso p) = equiv_path_abses_iso (fmap f p).
Proof.
  revert p.
  equiv_intro (equiv_path_abses_iso (E := E) (F := F))^-1 p; induction p.
  refine (ap (ap f) (eisretr _ _) @ _).
  exact (equiv_path_abses_1^ @ ap equiv_path_abses_iso (path_mor (fmap_id f E))^).
Defined. (* data: a path between paths, computed with *)

Definition to_pointed_compose `{Univalence} {B0 B1 B2 A0 A1 A2 : AbGroup}
  (f : BasepointPreservingFunctor (AbSES B0 A0) (AbSES B1 A1))
  (g : BasepointPreservingFunctor (AbSES B1 A1) (AbSES B2 A2))
  `{!Is1Functor f, !Is1Functor g}
  : to_pointed g o* to_pointed f ==* to_pointed (basepointpreservingfunctor_compose f g).
Proof.
  snapply Build_pHomotopy.
  1: reflexivity.
  apply moveL_pV.
  refine (concat_1p _ @ _).
  exact (whiskerR (abses_ap_fmap g _) _ @ abses_path_data_compose_beta _ _)^.
Defined. (* data: a pointed homotopy, computed with *)

(** Pointed transformations are pointed homotopies of the pointed
    maps. *)
Definition equiv_ptransformation_phomotopy `{Univalence} {B' A' B A : AbGroup}
  {f g : BasepointPreservingFunctor (AbSES B A) (AbSES B' A')}
  : f $=>* g <~> to_pointed f ==* to_pointed g.
Proof.
  refine (issig_pforall _ _ oE _).
  snapply (equiv_functor_sigma' (equiv_path_data_homotopy f g)); intro h.
  refine (equiv_concat_r _ _ oE _).
  1: exact ((abses_path_data_compose_beta _ _)^
              @ ap (fun x => _ @ x) (abses_path_data_V _)^).
  refine (equiv_ap' equiv_path_abses_iso _ _ oE _).
  exact (Build_Equiv _ _ Hom_path _)^-1%equiv.
Defined. (* data: an equivalence, computed with *)
