(** Pointed sections of pointed maps. A pointed section of [f : A ->* B]
    is a pointed map [s : B ->* A] with [f o* s] pointed-homotopic to
    the identity ([pSect]); its components are a map, a path at the
    base point, a homotopy and its coherence ([issig_psect]). A pointed
    equivalence over a base induces an equivalence of pointed sections
    ([equiv_pequiv_pslice_psect]), and the pointed sections of the
    second projection [A * B ->* B] are the pointed maps [B ->* A]
    ([equiv_psect_psnd]).

    Adapted from Coq-HoTT (commit fd312335), module Pointed.pSect (54
    lines); the Coq-HoTT contributors. The module is outside the closed
    core of Coq-HoTT (docs/standards/kernel.md) and only loaded by the
    kernel, so it is re-proved here, with upstream's proofs.

    Contents:
    1. Pointed sections
    2. Examples

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Pointed.pSect; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 54 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.pEquiv.

Local Open Scope pointed_scope.

(** * 1. Pointed sections *)

Definition pSect {A B : pType} (f : A ->* B)
  := { s : B ->* A & f o* s ==* pmap_idmap }.

Definition issig_psect {A B : pType} (f : A ->* B)
  : { s : B -> A & { p : s pt = pt
                        & { H : f o s == idmap
                                & H pt = ap f p @ (point_eq f) } } }
  <~> pSect f.
Proof.
  transitivity
    {s : B -> A & {p : s pt = pt
                      & {H : f o s == idmap
                             & H pt = ap f p @ (point_eq f) @ 1 }}}.
  2: make_equiv.
  do 3 (napply equiv_functor_sigma_id; intro).
  rapply equiv_concat_r.
  exact (concat_p1 _)^.
Defined. (* data: an equivalence, used by HSpaceModuli *)

(** A pointed equivalence over [A] induces an equivalence between
    pointed sections. *)
Definition equiv_pequiv_pslice_psect `{Funext} {A B C : pType}
  (f : B ->* A) (g : C ->* A) (t : B <~>* C) (h : f ==* g o* t)
  : pSect f <~> pSect g.
Proof.
  srapply equiv_functor_sigma'.
  1: exact (pequiv_pequiv_postcompose t).
  intro s; cbn.
  apply equiv_phomotopy_concat_l.
  refine ((pmap_compose_assoc _ _ _)^* @* _).
  apply pmap_prewhisker.
  exact h^*.
Defined. (* data: an equivalence, used by HSpaceModuli *)

(** Pointed sections of [psnd : A * B ->* B] are pointed maps
    [B ->* A]. *)
Definition equiv_psect_psnd `{Funext} {A B : pType}
  : pSect (@psnd A B) <~> (B ->* A).
Proof.
  unfold pSect.
  transitivity {s : (B ->* A) * (B ->* B) & snd s ==* pmap_idmap}.
  { snrefine (equiv_functor_sigma'
                (equiv_pprod_coind (pfam_const A) (pfam_const B))^-1%equiv _).
    cbn. intro s.
    apply equiv_phomotopy_concat_l.
    srapply Build_pHomotopy.
    1: reflexivity.
    cbn.
    apply moveL_pV.
    exact (concat_1p _ @ concat_p1 _). }
  snrefine (_ oE equiv_functor_sigma_id (fun s => equiv_path_pforall _ _)).
  snrefine (_ oE (equiv_functor_sigma_pb (equiv_sigma_prod0 _ _))^-1%equiv); cbn.
  refine (_ oE (equiv_sigma_assoc _ _)^-1%equiv).
  rapply equiv_sigma_contr.
Defined. (* data: an equivalence, used by HSpaceModuli *)

(** * 2. Examples *)

(** The identity is a pointed section of itself, and its underlying map
    is the identity. *)
Definition psect_idmap (A : pType) : pSect (@pmap_idmap A)
  := exist (fun s => pmap_idmap o* s ==* pmap_idmap) pmap_idmap
       (pmap_postcompose_idmap pmap_idmap).

Example psect_idmap_value (A : pType) (a : A) : (psect_idmap A).1 a = a
  := idpath.

(** The section of [psnd] at the constant map: [b] goes to the base
    point and [b]. *)
Example psect_psnd_value `{Funext} (A B : pType) (b : B)
  : ((equiv_psect_psnd (A := A) (B := B))^-1 pconst).1 b = (pt, b)
  := idpath.
