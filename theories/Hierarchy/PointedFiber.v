(** Pointed fibres. The fibre of a pointed map [f : A ->* B] over the
    base point of [B] is pointed by the base point of [A] and the
    pointing path of [f], and its first projection is a pointed map
    [pfib f]. A commuting square of pointed maps induces a pointed map
    of fibres, an equivalence when the sides are; the fibre of [pfib f]
    is the loop space of [B].

    Re-proved from Coq-HoTT (commit fd312335), module Pointed.pFiber,
    lines 1–19 and 59–121; the
    Coq-HoTT contributors. The module is outside the closed core of
    Coq-HoTT (docs/standards/kernel.md), loaded by the kernel and not
    importable. Upstream's [pequiv_pfiber] is a wild-category
    equivalence [$<~>]; here it is a pointed equivalence [<~>*], the same
    map. Its statements about the loops functor, which need
    SyntheticHomotopy/LoopsFunctor's [ploops_fun], are in
    SyntheticHomotopy/PointedFiberLoops.

    Contents:
    1. The pointed fibre
    2. Functoriality
    3. The double fibre
    4. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Pointed.pFiber (lines 1–19, 59–121:
    ispointed_fiber, pfiber, pfib, functor_pfiber, pequiv_pfiber,
    square_functor_pfiber, square_pequiv_pfiber, pfiber2_loops,
    pfiber2_loops_beta); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 70
    upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber.
From HoTT Require Import Pointed.Core Pointed.pEquiv Pointed.Loops.

Local Open Scope pointed_scope.

(** * 1. The pointed fibre *)

Global Instance ispointed_fiber {A B : pType} (f : A ->* B)
  : IsPointed (hfiber f (point B))
  := (point A; point_eq f).

Definition pfiber {A B : pType} (f : A ->* B) : pType := [hfiber f (point B), _].

Definition pfib {A B : pType} (f : A ->* B) : pfiber f ->* A
  := Build_pMap pr1 1.

(** * 2. Functoriality *)

Definition functor_pfiber {A B C D}
  {f : A ->* B} {g : C ->* D} {h : A ->* C} {k : B ->* D}
  (p : k o* f ==* g o* h)
  : pfiber f ->* pfiber g.
Proof.
  srapply Build_pMap.
  + cbn. exact (functor_hfiber2 p (point_eq k)).
  (** Upstream: a shorter proof through [path_hfiber] is possible, but
      this [path_sigma'] form compiles faster. *)
  + snapply path_sigma'.
    - exact (point_eq h).
    - lhs napply transport_paths_Fl.
      lhs napply (whiskerL _ (concat_pp_p _ _ _)).
      lhs napply (whiskerL _ (whiskerL _ (point_htpy p)^)).
      lhs napply (whiskerL _ (concat_V_pp _ _)).
      napply concat_V_pp.
Defined. (* data: the map of fibres *)

Definition pequiv_pfiber {A B C D}
  {f : A ->* B} {g : C ->* D} (h : A <~>* C) (k : B <~>* D)
  (p : k o* f ==* g o* h)
  : pfiber f <~>* pfiber g
  := Build_pEquiv (functor_pfiber p) _.

Definition square_functor_pfiber {A B C D}
  {f : A ->* B} {g : C ->* D} {h : A ->* C} {k : B ->* D}
  (p : k o* f ==* g o* h)
  : h o* pfib f ==* pfib g o* functor_pfiber p.
Proof.
  srapply Build_pHomotopy.
  - intros x; reflexivity.
  - apply moveL_pV. cbn.
    refine (1 @@ (concat_p1 _ @ _)).
    exact (ap_pr1_path_sigma
             (u := functor_hfiber2 p (point_eq k) (ispointed_fiber f))
             (v := ispointed_fiber g) (point_eq h) _).
Defined. (* computes: unfolded by PointedFiberLoops's pfiber2_loops_natural_functor *)

Definition square_pequiv_pfiber {A B C D}
  {f : A ->* B} {g : C ->* D} (h : A <~>* C) (k : B <~>* D)
  (p : k o* f ==* g o* h)
  : h o* pfib f ==* pfib g o* pequiv_pfiber h k p
  := square_functor_pfiber p.

(** * 3. The double fibre *)

(** The fibre of [pfib f] is the loop space of the base. *)
Definition pfiber2_loops {A B : pType} (f : A ->* B)
  : pfiber (pfib f) <~>* loops B.
Proof.
  pointed_reduce_pmap f.
  snapply Build_pEquiv'.
  1: make_equiv_contr_basedpaths.
  reflexivity.
Defined. (* data: the equivalence *)

(** Its value at a general element of the double fibre. *)
Definition pfiber2_loops_beta {A B : pType} (f : A ->* B)
  (a : A) (w : f a = pt) (v : a = pt)
  : pfiber2_loops f ((a; w); v) = (point_eq f)^ @ (ap f v)^ @ w.
Proof.
  pointed_reduce_pmap f.
  destruct v; cbn.
  exact (concat_1p w)^.
Defined. (* computes: in pfiber2_loops_natural_functor's pointing path *)

(** * 4. Examples *)

(** The fibre of a pointed map is pointed by the base point and the
    pointing path. *)
Example pfiber_point {A B : pType} (f : A ->* B)
  : point (pfiber f) = (point A; point_eq f) := idpath.

(** [pfib] is the first projection. *)
Example pfib_apply {A B : pType} (f : A ->* B) (x : pfiber f)
  : pfib f x = x.1 := idpath.

(** The fibre of the identity of [Bool] pointed at [true] is pointed at
    [(true; 1)], and [functor_pfiber] of the identity square sends its
    point to itself. *)
Example pfiber_idmap_bool
  : point (pfiber (@pmap_idmap [Bool, true])) = (true; idpath) := idpath.

Example functor_pfiber_idmap_bool
  : functor_pfiber (h := pmap_idmap) (k := pmap_idmap)
      (f := @pmap_idmap [Bool, true]) (g := pmap_idmap) (phomotopy_reflexive _)
      (true; idpath) = (true; idpath) := idpath.

(** The double fibre of the identity of [Bool] sends its base point to
    the constant loop. *)
Example pfiber2_loops_idmap_bool
  : pfiber2_loops (@pmap_idmap [Bool, true]) ((true; idpath); idpath) = idpath
  := idpath.
