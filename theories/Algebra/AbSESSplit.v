(** Split short exact sequences of abelian groups. A sequence
    [A -> E -> B] is the split sequence [A -> A * B -> B] exactly when
    its projection has a section [s], a homomorphism with
    [p (s b) = b] ([iff_abses_trivial_split]). Given [s], the map
    [(a, b) |-> i a + s b] commutes with both maps, so by the short five
    lemma it is an isomorphism ([projection_split_iso] is its inverse);
    conversely a path to the split sequence gives the section
    [b |-> phi^-1 (0, b)].

    Re-proved from Coq-HoTT Algebra.AbSES.Core ([projection_split_iso],
    [projection_split_beta], [iff_abses_trivial_split]). Coq-HoTT builds
    the isomorphism [E -> A * B] as a composite through the kernel of
    the projection ([projection_split_to_kernel],
    [projection_split_to_kernel_beta], [projection_split_iso1]); here
    it is the inverse of [(a, b) |-> i a + s b], an equivalence by
    [AbSES.short_five_lemma_abses]; those three are in
    [AbSESSplitKernel].

    Contents:
    1. The isomorphism of a section
    2. Split sequences

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbSES.Core
    (`projection_split_iso` to `iff_abses_trivial_split`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 753 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom Biproduct AbGroupPath AbSES AbSESPath.

(** * 1. The isomorphism of a section *)

Section Section.

  Context {B A : AbGroup} (E : AbSES B A) (s : B -> E)
    `{!IsGroupHom (abgroup_op B) (abgroup_op E) s}
    (h : forall b, abses_projection E (s b) = b).

  (** [(a, b) |-> i a + s b]. *)
  Definition abses_section_map (x : abses_split B A) : E
    := abgroup_op E (abses_inclusion E (fst x)) (s (snd x)).

  Definition abses_section_data : abses_path_data (abses_split B A) E.
  Proof.
    snrefine (abses_section_map; (_, _, _)).
    - constructor; intros [a b] [a' b']; unfold abses_section_map; cbn.
      refine (ap011 (abgroup_op E) (grouphom_op (abses_inclusion E) a a')
                (grouphom_op s b b') @ _).
      exact (abgroup_interchange _ _ _ _).
    - intro a; unfold abses_section_map; cbn.
      exact (ap (abgroup_op E _) (grouphom_unit s) @ monoid_unit_r _).
    - intros [a b]; unfold abses_section_map; cbn; symmetry.
      refine (grouphom_op (abses_projection E) _ _ @ _).
      refine (ap011 (abgroup_op B) (iscomplex_abses E a) (h b) @ _).
      exact (monoid_unit_l b).
  Defined. (* data: path data, computed with *)

  (** The isomorphism [E -> A * B] of the section. *)
  Definition projection_split_iso : AbGroupIso E (abses_split B A)
    := abgroup_iso_inverse (abses_path_data_to_iso abses_section_data).1.

  Proposition projection_split_beta (a : A)
    : projection_split_iso (abses_inclusion E a) = (a, abgroup_unit B).
  Proof.
    apply moveR_equiv_V.
    exact (snd (fst abses_section_data.2) a)^.
  Defined. (* data: a path, computed with *)

  Proposition projection_split_beta_projection (e : E)
    : snd (projection_split_iso e) = abses_projection E e.
  Proof.
    refine (snd abses_section_data.2 _ @ _).
    exact (ap (abses_projection E) (eisretr (abses_path_data_to_iso abses_section_data).1 e)).
  Defined. (* data: a path, computed with *)

End Section.

Example abses_section_map_apply {B A : AbGroup} (E : AbSES B A) (s : B -> E) (a : A) (b : B)
  : abses_section_map E s (a, b) = abgroup_op E (abses_inclusion E a) (s b)
  := idpath.

(** * 2. Split sequences *)

(** A sequence is the split sequence exactly when its projection has a
    section. *)
Proposition iff_abses_trivial_split `{Univalence} {B A : AbGroup} (E : AbSES B A)
  : {s : B -> E & IsGroupHom (abgroup_op B) (abgroup_op E) s
       * (forall b, abses_projection E (s b) = b)}
    <-> E = abses_split B A.
Proof.
  split.
  - intros [s [hs h]].
    exact (equiv_path_abses (abses_section_data E s h))^.
  - intro q.
    destruct (equiv_path_abses_iso^-1 q) as [phi [g k]].
    exists (fun b => (abgroup_iso_inverse phi) (abgroup_unit A, b)).
    split.
    + exact _.
    + intro b.
      exact (k _ @ ap snd (eisretr phi _)).
Defined. (* data: a logical equivalence, computed with *)
