(** Functoriality of dependent pointed maps. A fiberwise map of
    pointed families, pointed at the base point, acts on pointed
    sections ([functor_pforall_right]), as an equivalence when it is
    one; fiberwise pointed maps act on sections of pointed families
    ([pmap_compose_ppforall]), preserving the base section, composites
    and the identity, with the action on pointed homotopies and its
    laws.

    Re-proved from Coq-HoTT (commit fd312335), module Pointed.pMap,
    lines 98–end; the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md); the rest of it
    is Hierarchy/PointedMap.

    Contents:
    1. Functoriality of dependent pointed maps
    2. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Pointed.pMap (lines 98–end:
    functor_pforall_right, equiv_functor_pforall_id, functor2_pforall_right,
    functor2_pforall_right_refl, pmap_compose_ppforall and its laws); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 108 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core.
From Quince.Hierarchy Require Import PointedMap.

Local Open Scope pointed_scope.

(** * 1. Functoriality of dependent pointed maps *)

(* functorial action of [pForall A B] in [B] *)
Definition functor_pforall_right {A : pType} {B B' : pFam A}
  (f : forall a, B a -> B' a)
  (p : f (point A) (dpoint B) = dpoint B') (g : pForall A B)
    : pForall A B' :=
  Build_pForall A B' (fun a => f a (g a)) (ap (f (point A)) (dpoint_eq g) @ p).

Definition equiv_functor_pforall_id `{Funext} {A : pType} {B B' : pFam A}
  (f : forall a, B a <~> B' a) (p : f (point A) (dpoint B) = dpoint B')
  : pForall A B <~> pForall A B'.
Proof.
  refine (issig_pforall _ _ oE _ oE (issig_pforall _ _)^-1).
  srapply equiv_functor_sigma'.
  1: exact (equiv_functor_forall_id f).
  intro s; cbn.
  refine (equiv_concat_r p _ oE _).
  apply (equiv_ap' (f (point A))).
Defined. (* data: an equivalence, computing on points *)

Definition functor2_pforall_right {A : pType} {B C : pFam A}
  {g g' : forall (a : A), B a -> C a}
  {g₀ : g (point A) (dpoint B) = dpoint C}
  {g₀' : g' (point A) (dpoint B) = dpoint C} {f f' : pForall A B}
  (p : forall a, g a == g' a) (q : f ==* f')
  (r : p (point A) (dpoint B) @ g₀' = g₀)
  : functor_pforall_right g g₀ f ==* functor_pforall_right g' g₀' f'.
Proof.
  srapply Build_pHomotopy.
  1: { intro a. exact (p a (f a) @ ap (g' a) (q a)). }
  pointed_reduce_rewrite. symmetry. apply concat_Ap.
Defined. (* data: a pointed homotopy *)

Definition functor2_pforall_right_refl {A : pType} {B C : pFam A}
  (g : forall a, B a -> C a) (g₀ : g (point A) (dpoint B) = dpoint C)
  (f : pForall A B)
  : functor2_pforall_right (fun a => reflexivity (g a)) (phomotopy_reflexive f)
      (concat_1p _)
    ==* phomotopy_reflexive (functor_pforall_right g g₀ f).
Proof.
  pointed_reduce. reflexivity.
Defined. (* data: a pointed homotopy *)

(* functorial action of [pForall A (pointed_fam B)] in [B]. *)
Definition pmap_compose_ppforall {A : pType} {B B' : A -> pType}
  (g : forall a, B a ->* B' a) (f : ppforall a, B a) : ppforall a, B' a.
Proof.
  simple refine (functor_pforall_right _ _ f).
  + exact g.
  + exact (point_eq (g (point A))).
Defined. (* data: a pointed section, computing on points *)

Definition pmap_compose_ppforall_point {A : pType} {B B' : A -> pType}
  (g : forall a, B a ->* B' a)
  : pmap_compose_ppforall g (point_pforall B) ==* point_pforall B'.
Proof.
  srapply Build_pHomotopy.
  + intro x. exact (point_eq (g x)).
  + exact (concat_p1 _ @ concat_1p _)^.
Defined. (* data: a pointed homotopy *)

Definition pmap_compose_ppforall_compose {A : pType} {P Q R : A -> pType}
  (h : forall (a : A), Q a ->* R a) (g : forall (a : A), P a ->* Q a)
  (f : ppforall a, P a)
  : pmap_compose_ppforall (fun a => h a o* g a) f ==* pmap_compose_ppforall h (pmap_compose_ppforall g f).
Proof.
  srapply Build_pHomotopy.
  + reflexivity.
  + simpl. refine ((whiskerL _ (inverse2 _)) @ concat_pV _)^.
    refine (whiskerR _ _ @ concat_pp_p _ _ _).
    refine (ap_pp _ _ _ @ whiskerR (ap_compose _ _ _)^ _).
Defined. (* data: a pointed homotopy *)

Definition pmap_compose_ppforall2 {A : pType} {P Q : A -> pType} {g g' : forall (a : A), P a ->* Q a}
  {f f' : ppforall (a : A), P a} (p : forall a, g a ==* g' a) (q : f ==* f')
  : pmap_compose_ppforall g f ==* pmap_compose_ppforall g' f'.
Proof.
  srapply functor2_pforall_right.
  + exact p.
  + exact q.
  + exact (point_htpy (p (point A))).
Defined. (* data: a pointed homotopy *)

Definition pmap_compose_ppforall2_left {A : pType} {P Q : A -> pType} {g g' : forall (a : A), P a ->* Q a}
  (f : ppforall (a : A), P a) (p : forall a, g a ==* g' a)
  : pmap_compose_ppforall g f ==* pmap_compose_ppforall g' f :=
  pmap_compose_ppforall2 p (phomotopy_reflexive f).

Definition pmap_compose_ppforall2_right {A : pType} {P Q : A -> pType} (g : forall (a : A), P a ->* Q a)
  {f f' : ppforall (a : A), P a} (q : f ==* f')
  : pmap_compose_ppforall g f ==* pmap_compose_ppforall g f' :=
  pmap_compose_ppforall2 (fun a => phomotopy_reflexive (g a)) q.

Definition pmap_compose_ppforall2_refl `{Funext} {A : pType} {P Q : A -> pType}
  (g : forall (a : A), P a ->* Q a) (f : ppforall (a : A), P a)
  : pmap_compose_ppforall2 (fun a => phomotopy_reflexive (g a)) (phomotopy_reflexive f)
    ==* phomotopy_reflexive _.
Proof.
  unfold pmap_compose_ppforall2.
  revert Q g. refine (fiberwise_pointed_map_rec _ _). intros Q g.
  srapply functor2_pforall_right_refl.
Defined. (* data: a pointed homotopy *)

Definition pmap_compose_ppforall_pid_left {A : pType} {P : A -> pType}
  (f : ppforall (a : A), P a) : pmap_compose_ppforall (fun a => pmap_idmap) f ==* f.
Proof.
  srapply Build_pHomotopy.
  + reflexivity.
  + symmetry. exact (whiskerR (concat_p1 _ @ ap_idmap _) _ @ concat_pV _).
Defined. (* data: a pointed homotopy *)

Definition pmap_compose_ppforall_path_pforall `{Funext} {A : pType} {P Q : A -> pType}
  (g : forall a, P a ->* Q a) {f f' : ppforall a, P a} (p : f ==* f') :
  ap (pmap_compose_ppforall g) (path_pforall p) =
  path_pforall (pmap_compose_ppforall2_right g p).
Proof.
  revert f' p. refine (phomotopy_ind _ _).
  refine (ap _ path_pforall_1 @ path_pforall_1^ @ ap _ _^).
  exact (path_pforall (pmap_compose_ppforall2_refl _ _)).
Defined. (* data: a path *)

(** * 2. Examples *)

(** The functorial action applies the fiberwise map. *)

Example functor_pforall_right_apply {A : pType} {B B' : pFam A}
  (f : forall a, B a -> B' a) (p : f (point A) (dpoint B) = dpoint B')
  (g : pForall A B) (a : A)
  : functor_pforall_right f p g a = f a (g a) := idpath.

Example equiv_functor_pforall_id_apply `{Funext} {A : pType} {B B' : pFam A}
  (f : forall a, B a <~> B' a) (p : f (point A) (dpoint B) = dpoint B')
  (g : pForall A B) (a : A)
  : equiv_functor_pforall_id f p g a = f a (g a) := idpath.

Example pmap_compose_ppforall_apply {A : pType} {B B' : A -> pType}
  (g : forall a, B a ->* B' a) (f : ppforall a, B a) (a : A)
  : pmap_compose_ppforall g f a = g a (f a) := idpath.

Example pmap_compose_ppforall_pid_left_apply {A : pType} {P : A -> pType}
  (f : ppforall (a : A), P a) (a : A)
  : pmap_compose_ppforall_pid_left f a = idpath := idpath.
