(** Pointed maps. A map of unpointed types is a pointed map from any
    point to its image ([pmap_from_point]); composing with a constant
    pointed map gives a constant one; a fiberwise pointed map into a
    variable family may be assumed to respect the base points by
    reflexivity ([fiberwise_pointed_map_rec]); a pointed homotopy of
    maps into pointed sections is given by pointed homotopies of their
    values.

    Re-proved from Coq-HoTT (commit fd312335), module Pointed.pMap,
    lines 1–97; the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md), and Quince
    imports this file and Hierarchy/PointedForallFunctor, which has its
    functoriality of dependent pointed maps, in its place.

    Contents:
    1. Trivially pointed maps and constant maps
    2. Fiberwise pointed maps and homotopies into pointed sections
    3. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Pointed.pMap (lines 1–97:
    pmap_from_point, pmap_from_pointed, pforall_from_pointed,
    precompose_pconst, postcompose_pconst, pconst_factor,
    equiv_inverse_path_pmap_1, fiberwise_pointed_map_rec,
    Build_pHomotopy_pForall); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    85 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core.

Local Open Scope pointed_scope.

(** * 1. Trivially pointed maps and constant maps *)

(** Not infrequently we have a map between two unpointed types and want to consider it as a pointed map that trivially respects some given point in the domain. *)
Definition pmap_from_point {A B : Type} (f : A -> B) (a : A)
  : [A, a] ->* [B, f a]
  := Build_pMap f 1%path.

(** A variant of [pmap_from_point] where the domain is pointed, but the codomain is not. *)
Definition pmap_from_pointed {A : pType} {B : Type} (f : A -> B)
  : A ->* [B, f (point A)]
  := Build_pMap f 1%path.

(** The same, for a dependent pointed map. *)
Definition pforall_from_pointed {A : pType} {B : A -> Type} (f : forall x, B x)
  : pForall A (Build_pFam B (f (point A)))
  := Build_pForall A (Build_pFam B (f (point A))) f 1%path.

(* precomposing the zero map is the zero map *)
Lemma precompose_pconst {A B C : pType} (f : B ->* C)
  : f o* @pconst A B ==* pconst.
Proof.
  srapply Build_pHomotopy.
  1: intro; apply point_eq.
  exact (concat_p1 _ @ concat_1p _)^.
Defined. (* data: a pointed homotopy *)

(* postcomposing the zero map is the zero map *)
Lemma postcompose_pconst {A B C : pType} (f : A ->* B)
  : pconst o* f ==* @pconst A C.
Proof.
  srapply Build_pHomotopy.
  1: reflexivity.
  exact (concat_p1 _ @ concat_p1 _ @ ap_const _ _)^.
Defined. (* data: a pointed homotopy *)

Lemma pconst_factor {A B : pType} {f : pUnit ->* B} {g : A ->* pUnit}
  : f o* g ==* pconst.
Proof.
  refine (_ @* precompose_pconst f).
  apply pmap_postwhisker.
  symmetry.
  apply phomotopy_pconst_contr.
Defined. (* data: a pointed homotopy *)

(** * 2. Fiberwise pointed maps and homotopies into pointed sections *)

(* We note that the inverse of [path_pmap] computes definitionally on reflexivity, and hence [path_pmap] itself computes typally so.  *)
Definition equiv_inverse_path_pmap_1 `{Funext} {A B} {f : A ->* B}
  : (equiv_path_pforall f f)^-1%equiv 1%path = reflexivity f
  := 1.

(** If we have a fiberwise pointed map, with a variable as codomain, this is an
  induction principle that allows us to assume it respects all basepoints by
  reflexivity*)
Definition fiberwise_pointed_map_rec `{H0 : Funext} {A : Type} {B : A -> pType}
  (P : forall (C : A -> pType) (g : forall a, B a ->* C a), Type)
  (H : forall (C : A -> Type) (g : forall a, B a -> C a),
     P _ (fun a => pmap_from_pointed (g a)))
  : forall (C : A -> pType) (g : forall a, B a ->* C a), P C g.
Proof.
  equiv_intros (equiv_functor_arrow' (equiv_idmap A) issig_ptype oE
    equiv_sig_coind _ _) C.
  destruct C as [C c0].
  equiv_intros (@equiv_functor_forall_id _ A _ _
    (fun a => issig_pmap (B a) [C a, c0 a]) oE
    equiv_sig_coind _ _) g.
  simpl in *. destruct g as [g g0].
  unfold point in g0. unfold functor_forall, sig_coind_uncurried. simpl.
  (* now we need to apply path induction on the homotopy g0 *)
  pose (path_forall _ c0 g0).
  assert (p = path_forall (fun x : A => g x (ispointed_type (B x))) c0 g0).
  1: reflexivity.
  induction p.
  apply moveR_equiv_V in X. induction X.
  apply H.
Defined. (* computes: the induction principle on [pmap_from_pointed] *)

(** A alternative constructor to build a [pHomotopy] between maps into [pForall] *)
Definition Build_pHomotopy_pForall `{Funext} {A B : pType} {C : B -> pType}
  {f g : A ->* ppforall b, C b} (p : forall a, f a ==* g a)
  (q : p (point A) ==* phomotopy_path (point_eq f) @* (phomotopy_path (point_eq g))^*)
  : f ==* g.
Proof.
  snapply Build_pHomotopy.
  1: intro a; exact (path_pforall (p a)).
  hnf; rapply moveR_equiv_M'.
  refine (_^ @ ap10 _ _).
  2: exact path_equiv_path_pforall_phomotopy_path.
  apply path_pforall.
  refine (phomotopy_path_pp _ _ @* _ @* q^*).
  apply phomotopy_prewhisker.
  apply phomotopy_path_V.
Defined. (* data: a pointed homotopy *)

(** * 3. Examples *)

(** A trivially pointed map is the map itself, pointed by reflexivity. *)
Example pmap_from_point_apply {A B : Type} (f : A -> B) (a x : A)
  : pmap_from_point f a x = f x := idpath.

Example pmap_from_point_point_eq {A B : Type} (f : A -> B) (a : A)
  : point_eq (pmap_from_point f a) = idpath := idpath.

Example pmap_from_pointed_apply {A : pType} {B : Type} (f : A -> B) (x : A)
  : pmap_from_pointed f x = f x := idpath.

Example pforall_from_pointed_apply {A : pType} {B : A -> Type}
  (f : forall x, B x) (x : A)
  : pforall_from_pointed f x = f x := idpath.

(** Precomposing a constant map is constant at each point by the
    pointing path of the postcomposed map. *)
Example precompose_pconst_apply {A B C : pType} (f : B ->* C) (x : A)
  : precompose_pconst (A := A) f x = point_eq f := idpath.

Example postcompose_pconst_apply {A B C : pType} (f : A ->* B) (x : A)
  : postcompose_pconst (C := C) f x = idpath := idpath.
