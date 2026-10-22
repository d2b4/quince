(** The wild 1-groupoid of short exact sequences of abelian groups. A
    morphism [E $-> F] of [AbSES B A] is path data
    ([AbSESPath.abses_path_data_iso]): an isomorphism of the middles
    commuting with both maps. A 2-cell between two of them is a
    homotopy of their maps of middles. Composition, identities and
    inverses are those of the isomorphisms, and every law of a wild
    1-groupoid holds pointwise by [idpath], [eissect] or [eisretr];
    under [Funext] the hom-types are extensional ([HasMorExt]).

    Re-proved from Coq-HoTT Algebra.AbSES.Core
    ([isgraph_abses_path_data], [is01cat_abses_path_data],
    [is0gpd_abses_path_data], [isgraph_abses], [abses_path_data_1],
    [abses_path_data_compose], [is01cat_abses],
    [abses_path_data_inverse], [is0gpd_abses], [is2graph_abses],
    [is1cat_abses], [is1gpd_abses], [hasmorext_abses]). Coq-HoTT
    induces the 2-cells from the wild category of groups; here they are
    stated as homotopies of the maps, which is what that induction
    unfolds to. Composition is section 7's diagrammatic
    [cat_comp p q], [p] then [q].

    Contents:
    1. Path data as a 0-groupoid of 2-cells
    2. The wild 1-groupoid

    Layer: Algebra.
    Dependencies: GroupHom, AbGroupPath, AbSES, AbSESPath; Categories
    Category, WildCore, WildStrong, WildGroupoid; Hierarchy Operations,
    Notations, Monoid, Group, AlgebraStructures; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Categories Require Import Category WildCore WildStrong WildGroupoid.
From Quince.Algebra Require Import GroupHom AbGroupPath AbSES AbSESPath.

Local Open Scope wild_scope.

(** * 1. Path data as a 0-groupoid of 2-cells *)

Section PathDataGraph.

  Context {B A : AbGroup} (E F : AbSES B A).

  (** A 2-cell is a homotopy of the maps of middles. *)
  Global Instance hom_abses_path_data_iso : Hom (abses_path_data_iso E F)
    := fun p q => forall e, p.1 e = q.1 e.

  Global Instance catid_abses_path_data_iso : CatId (abses_path_data_iso E F)
    := fun p e => idpath.

  Global Instance catcomp_abses_path_data_iso : CatComp (abses_path_data_iso E F)
    := fun p q r h k e => h e @ k e.

  Global Instance is0gpd_abses_path_data_iso : Is0Gpd (abses_path_data_iso E F)
    := fun p q h e => (h e)^.

End PathDataGraph.

(** * 2. The wild 1-groupoid *)

Section Wild.

  Context {B A : AbGroup}.

  Global Instance hom_abses : Hom (AbSES B A) := abses_path_data_iso.

  Global Instance is2graph_abses : Is2Graph (AbSES B A)
    := fun E F => hom_abses_path_data_iso E F.

  (** The path data of [idpath]. *)
  Definition abses_path_data_1 (E : AbSES B A) : E $-> E := abses_path_data_iso_id E.

  Global Instance catid_abses : CatId (AbSES B A) := abses_path_data_1.

  (** [p] then [q]. *)
  Definition abses_path_data_compose {E F G : AbSES B A} (p : E $-> F) (q : F $-> G)
    : E $-> G
    := (abgroup_iso_compose q.1 p.1;
        (fun a => ap q.1 (fst p.2 a) @ fst q.2 a,
         fun e => snd p.2 e @ snd q.2 (p.1 e))).

  Global Instance catcomp_abses : CatComp (AbSES B A)
    := fun E F G p q => abses_path_data_compose p q.

  Definition abses_path_data_inverse {E F : AbSES B A} (p : E $-> F) : F $-> E
    := (abgroup_iso_inverse p.1;
        (fun a => ap p.1^-1 (fst p.2 a)^ @ eissect p.1 (abses_inclusion E a),
         fun e => ap (abses_projection F) (eisretr p.1 e)^ @ (snd p.2 (p.1^-1 e))^)).

  Global Instance is0gpd_abses : Is0Gpd (AbSES B A)
    := fun E F p => abses_path_data_inverse p.

  Global Instance is1cat_abses : Is1Cat (AbSES B A).
  Proof.
    snapply Build_Is1Cat'.
    - exact catid_abses_path_data_iso.
    - exact catcomp_abses_path_data_iso.
    - exact is0gpd_abses_path_data_iso.
    - intros E F G q p p' h e; exact (ap q.1 (h e)).
    - intros E F G p q q' h e; exact (h (p.1 e)).
    - intros E F G K p q r e; reflexivity.
    - intros E F p e; reflexivity.
    - intros E F p e; reflexivity.
  Defined. (* data: a wild-category structure or cell, computed with *)

  Global Instance is1gpd_abses : Is1Gpd (AbSES B A).
  Proof.
    snapply Build_Is1Gpd; intros E F p e.
    - exact (eissect p.1 e).
    - exact (eisretr p.1 e).
  Defined. (* data: a wild-category structure or cell, computed with *)

  (** Path data are equal when their maps are homotopic. *)
  Global Instance hasmorext_abses `{Funext} : HasMorExt (AbSES B A).
  Proof.
    intros E F p q.
    snapply isequiv_homotopic'.
    - exact (equiv_apD10 _ _ _ oE (equiv_path_equiv _ _)^-1%equiv
        oE (equiv_path_sigma_hprop p.1 q.1)^-1%equiv oE (equiv_path_sigma_hprop p q)^-1%equiv).
    - intros []; reflexivity.
  Defined. (* data: an equivalence, computed with *)

End Wild.

Example abses_path_data_compose_apply {B A : AbGroup} {E F G : AbSES B A}
  (p : E $-> F) (q : F $-> G) (e : E)
  : (cat_comp p q).1 e = q.1 (p.1 e)
  := idpath.
