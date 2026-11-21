(** Pointed homotopies into H-spaces, and H-spaces from equivalences
    and loops. Two pointed maps into an H-space are pointed-homotopic
    as soon as they are homotopic as unpointed maps
    ([hspace_phomotopy_from_homotopy]), a fact first observed by Evan
    Cavallo for homogeneous types and generalized by Egbert Rijke
    (Buchholtz, Christensen, Taxerås Flaten and Rijke, "Central
    H-spaces and banded types", arXiv:2301.02636v1, Lemma 2.6, page
    5: an H-space satisfies its condition (3)). A type
    pointed-equivalent to an H-space is one
    ([ishspace_equiv_hspace]), and every loop space is one under
    concatenation ([ishspace_loops]).

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.HSpace.Core
    (lines 117-193); the Coq-HoTT contributors. The module is outside
    the closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here. Upstream's [fmap loops], with its laws [fmap2] and
    [fmap_id] (Coq-HoTT's WildCat, above the kernel line), is
    SyntheticHomotopy's [ploops_fun], with [ploops_fun_idmap].

    Contents:
    1. Pointed homotopies from homotopies
    2. H-spaces from equivalences and loop spaces

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.HSpace.Core (lines 117–193:
    phomotopy_from_path_arrow, phomotopy_from_homotopy,
    hspace_phomotopy_from_homotopy, hspace_path_pforall_from_path_arrow,
    ishspace_equiv_hspace, ishspace_loops); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 70 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops
  Pointed.pEquiv.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.SyntheticHomotopy Require Import HSpace LoopsFunctor.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope hierarchy_scope.

(** * 1. Pointed homotopies from homotopies *)

(** First a version that assumes an equality of the unpointed maps. *)
Definition phomotopy_from_path_arrow {A B : pType}
  (m : forall (a : A), (point A) = (point A) -> a = a)
  (q : m pt == idmap) {f g : B ->* A} (K : pointed_fun f = pointed_fun g)
  : f ==* g.
Proof.
  napply issig_phomotopy.
  destruct f as [f fpt], g as [g gpt]; cbn in *.
  induction K.
  destruct A as [A a0]; cbn in *.
  induction fpt.
  exists (fun b => m (f b) (idpath @ gpt^)).
  apply q.
Defined. (* data: a pointed homotopy, computed with *)

(** Assuming [Funext], we may take [K] to be a homotopy. With a more
    elaborate proof, [Funext] could be avoided here and therefore in
    the next result as well. *)
Definition phomotopy_from_homotopy `{Funext} {A B : pType}
  (m : forall (a : A), (point A) = (point A) -> a = a)
  (q : m pt == idmap) {f g : B ->* A} (K : f == g)
  : f ==* g
  := phomotopy_from_path_arrow m q (path_forall _ _ K).

(** The loops of translation by [a], after the inverse of translation
    by the base point. At the base point it is the identity. *)
Definition hspace_loops_translate {A : pType} `{IsHSpace A} (a : A)
  : (point A = point A) -> a = a
  := ploops_fun (pmap_hspace_left_op a o* (pequiv_hspace_left_op pt)^-1*).

Definition hspace_loops_translate_pt `{Funext} {A : pType} `{IsHSpace A}
  : hspace_loops_translate (point A) == idmap.
Proof.
  intro p; unfold hspace_loops_translate.
  exact (ap10 (ap pointed_fun (ap ploops_fun
    (path_pforall (peisretr (pequiv_hspace_left_op (point A))))
    @ ploops_fun_idmap)) p).
Defined. (* data: a homotopy, passed to phomotopy_from_homotopy *)

(** We specialize to H-spaces. *)
Definition hspace_phomotopy_from_homotopy `{Funext} {A B : pType}
  `{IsHSpace A} {f g : B ->* A} (K : f == g)
  : f ==* g
  := phomotopy_from_homotopy hspace_loops_translate
       hspace_loops_translate_pt K.

(** A version with actual paths. *)
Definition hspace_path_pforall_from_path_arrow `{Funext} {A B : pType}
  `{IsHSpace A} {f g : B ->* A} (K : pointed_fun f = pointed_fun g)
  : f = g.
Proof.
  apply path_pforall, hspace_phomotopy_from_homotopy.
  apply (path_arrow _ _)^-1.
  exact K.
Defined. (* data: a path of pointed maps, computed with *)

(** * 2. H-spaces from equivalences and loop spaces *)

(** A type equivalent to an H-space is an H-space. *)
Definition ishspace_equiv_hspace {X Y : pType} `{IsHSpace Y} (f : X <~>* Y)
  : IsHSpace X.
Proof.
  snapply Build_IsHSpace.
  - exact (fun a b => f^-1 (f a * f b)).
  - intro b; unfold mult.
    rhs_V exact (eissect f b).
    apply ap.
    lhs exact (ap (fun y => y * f b) (point_eq f)).
    apply hspace_left_identity.
  - intro a; unfold mult.
    rhs_V exact (eissect f a).
    apply ap.
    lhs exact (ap (mult (f a)) (point_eq f)).
    apply hspace_right_identity.
Defined. (* computes: the Example below reduces through it *)

(** Every loop space is an H-space. It is not an instance, so that
    instance search on a loop space finds the structure a file means. *)
Definition ishspace_loops {X : pType} : IsHSpace (loops X).
Proof.
  snapply Build_IsHSpace.
  - exact concat.
  - exact concat_1p.
  - exact concat_p1.
Defined. (* computes: the Example below reduces through it *)

(** * Examples *)

Example hspace_loops_translate_apply {A : pType} `{IsHSpace A} (a : A)
  (p : point A = point A)
  : hspace_loops_translate a p
    = ploops_fun (pmap_hspace_left_op a o* (pequiv_hspace_left_op pt)^-1*) p
  := idpath.

Example ishspace_equiv_hspace_mult {X Y : pType} `{IsHSpace Y}
  (f : X <~>* Y) (a b : X)
  : @mult X (@hspace_op X (ishspace_equiv_hspace f)) a b = f^-1 (f a * f b)
  := idpath.

Example ishspace_loops_mult {X : pType} (p q : loops X)
  : @mult (loops X) (@hspace_op (loops X) ishspace_loops) p q = p @ q
  := idpath.
