(** Pulling back short exact sequences along the identity, along a
    composite and along the zero map. Pulling back along the identity
    is the identity, pulling back along [f] after pulling back along
    [g] is pulling back along [g ∘ f], and pulling back along the zero
    map gives the split sequence; each as path data, as paths under
    univalence, and, for the pointed maps of [AbSESPullbackFunctor],
    as pointed transformations and pointed homotopies.

    Re-proved from Coq-HoTT Algebra.AbSES.Pullback ([abses_pullback_id]
    to [abses_pullback_pconst]). The isomorphisms are written out on
    elements of the pullbacks; pulling back along a composite is
    [GroupPullback.grp_pullback_compose_r], as Coq-HoTT's is
    [equiv_grp_pullback_compose_r].

    Contents:
    1. The identity
    2. Composites
    3. The zero map

    Layer: Algebra.
    Dependencies: GroupHom, Biproduct, GroupPullback, AbPullback,
    AbGroupPath, AbSES, AbSESPath, AbSESWild, AbSESPathData,
    AbSESPullback, AbSESPullbackFunctor; Categories WildCore,
    WildBasepointFunctor, WildNatTrans, WildNatEquiv; Hierarchy
    Operations, Notations, Monoid, Group, AlgebraStructures; HoTT
    Basics, Types, Pointed.Core.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Categories Require Import WildCore WildBasepointFunctor WildNatTrans WildNatEquiv.
From Quince.Algebra Require Import GroupHom Biproduct GroupPullback AbPullback AbGroupPath
  AbSES AbSESPath AbSESWild AbSESPathData AbSESPullback AbSESPullbackFunctor.

Local Open Scope wild_scope.
Local Open Scope pointed_scope.

#[local] Existing Instance abgroup_const.

(** * 1. The identity *)

Section Id.

  Context {A B : AbGroup} (E : AbSES B A).

  Local Notation P := (abses_pullback (A := A) (idmap : B -> B) E).

  Global Instance isequiv_abses_pullback_id_map
    : IsEquiv (grp_pullback_pr1 (abses_projection E) (idmap : B -> B)).
  Proof.
    snapply isequiv_adjointify.
    - exact (fun e => ((e, abses_projection E e); idpath)).
    - intro e; reflexivity.
    - intros [[e b] q]; apply path_sigma_hprop; exact (path_prod' idpath q).
  Defined. (* data: an equivalence, read by abses_pullback_id' *)

  (** [(e, b) ↦ e]. *)
  Definition abses_pullback_id' : abses_path_data_iso P E
    := ((Build_Equiv _ _ (grp_pullback_pr1 _ _) _; isgrouphom_grp_pullback_pr1 _ _);
        (fun _ => idpath, fun x => (grp_pullback_commsq _ _ x)^)).

End Id.

Definition abses_pullback_id `{Univalence} {A B : AbGroup} (E : AbSES B A)
  : abses_pullback (idmap : B -> B) E = E
  := equiv_path_abses_iso (abses_pullback_id' E).

Example abses_pullback_id'_apply {A B : AbGroup} (E : AbSES B A) (e : E) (b : B)
  (q : abses_projection E e = b)
  : (abses_pullback_id' E).1 ((e, b); q) = e
  := idpath.

Definition abses_pullback_pmap_id `{Univalence} {A B : AbGroup}
  : abses_pullback_pmap (A := A) (idmap : B -> B) ==* pmap_idmap.
Proof.
  snapply Build_pHomotopy.
  1: exact abses_pullback_id.
  refine (_ @ (concat_p1 _)^).
  apply (ap equiv_path_abses_iso), path_sigma_hprop, path_abgroup_iso.
  intros [[[a b] b'] p]; cbn in p |- *.
  exact (path_prod' idpath p).
Defined. (* data: a pointed homotopy, computed with *)

(** * 2. Composites *)

Section Compose.

  Context {A B0 B1 B2 : AbGroup} (f : B0 -> B1) (g : B1 -> B2)
    `{!IsGroupHom (abgroup_op B0) (abgroup_op B1) f} `{!IsGroupHom (abgroup_op B1) (abgroup_op B2) g}.

  (** [((e, b1), b0) ↦ (e, b0)]. *)
  Definition abses_pullback_compose'
    : abses_pullback (A := A) f o abses_pullback g $=> abses_pullback (g o f).
  Proof.
    intro E.
    snrefine ((Build_Equiv _ _ (grp_pullback_compose_r (abses_projection E) f g) _; _); (_, _)).
    - exact (isequiv_grp_pullback_compose_r _ _ _).
    - constructor; intros x y; apply path_sigma_hprop; reflexivity.
    - intro a; apply path_sigma_hprop; reflexivity.
    - intro x; reflexivity.
  Defined. (* data: path data, computed with *)

  Definition abses_pullback_compose `{Univalence}
    : abses_pullback (A := A) f o abses_pullback g == abses_pullback (g o f)
    := fun E => equiv_path_abses_iso (abses_pullback_compose' E).

  Definition abses_pullback_pcompose'
    : PointedTransformation
        (basepointpreservingfunctor_compose (abses_pullback' (A := A) g) (abses_pullback' f))
        (abses_pullback' (g o f)).
  Proof.
    exists abses_pullback_compose'.
    intros [[[[[a b2] b1] c] b0] c']; cbn in c, c'.
    apply path_sigma_hprop; cbn.
    exact (path_prod' (path_prod' idpath (c @ ap g c')) idpath).
  Defined. (* data: a pointed transformation, read by abses_pullback_pcompose *)

  Definition abses_pullback_pcompose `{Univalence}
    : abses_pullback_pmap (A := A) f o* abses_pullback_pmap g ==* abses_pullback_pmap (g o f).
  Proof.
    refine (to_pointed_compose _ _ @* _).
    exact (equiv_ptransformation_phomotopy abses_pullback_pcompose').
  Defined. (* data: a pointed homotopy, computed with *)

End Compose.

(** * 3. The zero map *)

Section Const.

  Context {A B B' : AbGroup}.

  Local Notation zero := (fun _ : B' => abgroup_unit B).

  (** [(a, b') ↦ (i a, b')]. *)
  Definition abses_pullback_const_map (E : AbSES B A)
    : abses_split B' A -> abses_pullback zero E
    := grp_pullback_corec (abses_projection E) zero (abses_inclusion E o fst) snd
         (fun y => iscomplex_abses E (fst y)).

  Definition abses_pullback_const'
    : (fun _ : AbSES B A => abses_split B' A) $=> abses_pullback zero.
  Proof.
    intro E.
    refine (abses_path_data_to_iso (abses_pullback_const_map E; (_, _, _))).
    - intro a; apply path_sigma_hprop; reflexivity.
    - intro y; reflexivity.
  Defined. (* data: path data, computed with *)

  Definition abses_pullback_const `{Univalence}
    : (fun _ : AbSES B A => abses_split B' A) == abses_pullback zero
    := fun E => equiv_path_abses_iso (abses_pullback_const' E).

  Definition abses_pullback_pconst'
    : PointedTransformation (@pmap_abses_const B' A B A) (abses_pullback' zero).
  Proof.
    exists abses_pullback_const'.
    intro x; reflexivity.
  Defined. (* data: a pointed transformation, read by abses_pullback_pconst *)

  Definition abses_pullback_pconst `{Univalence}
    : pconst ==* abses_pullback_pmap (A := A) zero
    := pmap_abses_const_to_pointed @* equiv_ptransformation_phomotopy abses_pullback_pconst'.

End Const.

Example abses_pullback_const_map_pr1 {A B B' : AbGroup} (E : AbSES B A) (a : A) (b : B')
  : grp_pullback_pr1 _ _ (abses_pullback_const_map (B' := B') E (a, b)) = abses_inclusion E a
  := idpath.
