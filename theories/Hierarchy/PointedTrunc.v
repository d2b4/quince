(** Truncations of pointed types. The [n]-truncation of a pointed type
    is pointed by the class of its base point, and the unit [ptr] is a
    pointed map; pointed maps into [n]-truncated types extend along it,
    with a computation rule that is a path, and so does a pointed
    section of a family of [n]-truncated types. The truncation is a
    functor on pointed maps ([ptr_fmap]), natural in [ptr]. A type of
    pointed sections is [n]-truncated when the base is [m+1]-connected
    and the fibres [n +2+ m]-truncated (Buchholtz, van Doorn and Rijke,
    "Higher groups in homotopy type theory", arXiv:1802.04315v1,
    Theorem 3, p. 9, in section 4.1; upstream's comment numbers it
    Theorem 4.2, not this version's number), and every pointed type is [(-1)]-connected.

    Re-proved from Coq-HoTT (commit fd312335), module Pointed.pTrunc,
    lines 1–101 and 160–end; the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md), and
    Quince imports this file and SyntheticHomotopy/PointedTruncLoops,
    which has its statements about loop spaces and products, in its
    place. Upstream's WildCat functor structure of [pTr n]
    ([is0functor_ptr], [is1functor_ptr]) is written out: [fmap (pTr n)]
    is [ptr_fmap], pointed by [ap tr] of the pointing path, with its
    laws [ptr_fmap_homotopic], [ptr_fmap_idmap] and [ptr_fmap_compose];
    [emap (pTr n)] is [pequiv_ptr_functor]. [ptr_natural] is a pointed
    homotopy that is reflexivity at each point, [ptr_natural_path] the
    path.

    Contents:
    1. The pointed truncation and its universal property
    2. Functoriality
    3. Truncatedness of pointed sections
    4. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Pointed.pTrunc (lines 1–101, 160–end:
    pTr, ptr, pequiv_ptr, pTr_rec, pTr_rec_beta_path, pTr_rec_beta, pTr_ind,
    pequiv_ptr_rec, is0functor_ptr, is1functor_ptr, ptr_natural_path,
    ptr_natural, ptr_functor_pconst, pequiv_ptr_functor, istrunc_pforall,
    istrunc_pmap, contr_pmap_isconnected_inO, is_minus_one_connected_pointed);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 108 upstream lines;
    adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)


From HoTT Require Import Basics Types.
From HoTT Require Import Pointed.Core Pointed.pEquiv.
From HoTT Require Import Truncations.Core Truncations.Connectedness.
From Quince.Hierarchy Require Import PointedModality.

Local Open Scope pointed_scope.

(** * 1. The pointed truncation and its universal property *)

Definition pTr (n : trunc_index) (A : pType) : pType
  := [Tr n A, _].

(** We specialize [pto] and [pequiv_pto] from Hierarchy/PointedModality
    to truncations. *)

Definition ptr {n : trunc_index} {A : pType} : A ->* pTr n A
  := pto (Tr n) _.

Definition pequiv_ptr {n : trunc_index} {A : pType} `{IsTrunc n A}
  : A <~>* pTr n A := @pequiv_pto (Tr n) A _.

(** Upstream: we could specialize [pO_rec] to give the following
    result, but since maps induced by truncation-recursion compute on
    elements of the form [tr _], we can give a better proof of
    pointedness than the one coming from [pO_rec]. *)
Definition pTr_rec n {X Y : pType} `{IsTrunc n Y} (f : X ->* Y)
  : pTr n X ->* Y
  := Build_pMap (Trunc_rec f) (point_eq f).

(** Upstream: an equality of pointed functions, without Funext, while
    [pO_rec_beta] only gives a pointed homotopy, because [pTr_rec]
    computes on elements of the form [tr _]. *)
Definition pTr_rec_beta_path n {X Y : pType} `{IsTrunc n Y} (f : X ->* Y)
  : pTr_rec n f o* ptr = f.
Proof.
  unfold pTr_rec, "o*"; cbn.
  (** Upstream: since [f] is definitionally equal to
      [Build_pMap _ _ f (point_eq f)], this works. *)
  apply (ap (Build_pMap f)).
  apply concat_1p.
Defined. (* data: a path of pointed maps *)

Definition pTr_rec_beta n {X Y : pType} `{IsTrunc n Y} (f : X ->* Y)
  : pTr_rec n f o* ptr ==* f
  := phomotopy_path (pTr_rec_beta_path n f).

(** A pointed version of the induction principle. *)
Definition pTr_ind n {X : pType} {Y : pFam (pTr n X)} `{forall x, IsTrunc n (Y x)}
  (f : pForall X (Build_pFam (Y o tr) (dpoint Y)))
  : pForall (pTr n X) Y
  := Build_pForall (pTr n X) Y (Trunc_ind Y f) (dpoint_eq f).

Definition pequiv_ptr_rec `{Funext} {n} {X Y : pType} `{IsTrunc n Y}
  : (pTr n X ->** Y) <~>* (X ->** Y)
  := pequiv_o_pto_O _ X Y.

(** * 2. Functoriality *)

Definition ptr_fmap (k : trunc_index) {X Y : pType} (g : X ->* Y) : pTr k X ->* pTr k Y
  := Build_pMap (Trunc_functor k g) (ap tr (point_eq g)).

(** Upstream's action on 2-cells, which needs no Funext. *)
Definition ptr_fmap_homotopic (k : trunc_index) {X Y : pType} {g g' : X ->* Y}
  (p : g ==* g')
  : ptr_fmap k g ==* ptr_fmap k g'.
Proof.
  srapply pTr_ind; cbn.
  snapply Build_pForall.
  - cbn. exact (fun x => ap tr (p x)).
  - pointed_reduce.
    exact (concat_p1 _ @ ap _ (concat_p1 _))^.
Defined. (* data: a pointed homotopy *)

Definition ptr_fmap_idmap (k : trunc_index) (X : pType)
  : ptr_fmap k (@pmap_idmap X) ==* pmap_idmap.
Proof.
  snapply Build_pHomotopy.
  - intro x. strip_truncations. reflexivity.
  - reflexivity.
Defined. (* data: a pointed homotopy *)

Definition ptr_fmap_compose (k : trunc_index) {X Y Z : pType} (g : Y ->* Z) (f : X ->* Y)
  : ptr_fmap k (g o* f) ==* ptr_fmap k g o* ptr_fmap k f.
Proof.
  srapply Build_pHomotopy.
  1: by rapply Trunc_ind.
  by pointed_reduce.
Defined. (* computes: reflexivity at [tr x], used by FiberSequence's isexact_ptr *)

(** Naturality of [ptr]: an equality of pointed functions, and a
    pointed homotopy that is reflexivity at each point. *)
Definition ptr_natural_path (n : trunc_index) {X Y : pType} (f : X ->* Y)
  : ptr_fmap n f o* ptr = ptr o* f
  := ap (@Build_pMap X (pTr n Y) (fun x => tr (f x))) (concat_1p _ @ (concat_p1 _)^).

Definition ptr_natural (n : trunc_index) {X Y : pType} (f : X ->* Y)
  : ptr_fmap n f o* ptr ==* ptr o* f.
Proof.
  snapply Build_pHomotopy.
  - reflexivity.
  - pointed_reduce. reflexivity.
Defined. (* data: a pointed homotopy *)

Definition ptr_functor_pconst {X Y : pType} n
  : ptr_fmap n (@pconst X Y) ==* pconst.
Proof.
  srapply Build_pHomotopy.
  1: by rapply Trunc_ind.
  reflexivity.
Defined. (* data: a pointed homotopy *)

Definition pequiv_ptr_functor {X Y : pType} (n : trunc_index) (f : X <~>* Y)
  : pTr n X <~>* pTr n Y.
Proof.
  snapply (Build_pEquiv (ptr_fmap n f)).
  exact (isequiv_adjointify _ (ptr_fmap n f^-1*)
    (fun x => (ptr_fmap_compose n f f^-1* x)^
      @ ptr_fmap_homotopic n (peisretr f) x @ ptr_fmap_idmap n Y x)
    (fun x => (ptr_fmap_compose n f^-1* f x)^
      @ ptr_fmap_homotopic n (peissect f) x @ ptr_fmap_idmap n X x)).
Defined. (* data: a pointed equivalence *)

(** * 3. Truncatedness of pointed sections *)

(** Buchholtz–van Doorn–Rijke, arXiv:1802.04315v1, Theorem 3, p. 9
    (upstream's comment calls it Theorem 4.2): let
    [j >= -1] and [n >= -2]. When [X] is [j]-connected and [Y] is a
    pointed family of [j+n+1]-truncated types, the type of pointed
    sections is [n]-truncated. Upstream replaces [j] with a trunc index
    [m.+1] to enforce [j >= -1]; this version also allows [n] to be one
    smaller than BvDR allow. *)
Definition istrunc_pforall `{Univalence} {m n : trunc_index}
  (X : pType@{u}) {iscX : IsConnected m.+1 X}
  (Y : pFam@{u v} X) {istY : forall x, IsTrunc (n +2+ m) (Y x)}
  : IsTrunc@{w} n (pForall X Y).
Proof.
  napply (istrunc_equiv_istrunc _ (equiv_extension_along_pforall@{v w u} Y)).
  rapply (istrunc_extension_along_conn (n:=m) _ Y (HP:=istY)).
Defined. (* data: a truncatedness witness *)

(** The non-dependent version, Corollary 4.3 of BvDR; it includes
    [n = -2], and since [X ->* Y] is inhabited, the [n = -1] case also
    gives contractibility. *)
Definition istrunc_pmap `{Univalence} {m n : trunc_index} (X Y : pType)
  `{!IsConnected m.+1 X} `{!IsTrunc (n +2+ m) Y}
  : IsTrunc n (X ->* Y)
  := istrunc_pforall X (pfam_const Y).

(** A proof of the [n = -1] case, upgraded to contractibility, for any
    reflective subuniverse and without univalence. *)
Definition contr_pmap_isconnected_inO `{Funext} (O : ReflectiveSubuniverse)
  (X : pType) `{IsConnected O X} (Y : pType) `{In O Y}
  : Contr (X ->* Y).
Proof.
  srapply (contr_equiv' ([O X, _] ->* Y)).
  rapply pequiv_o_pto_O.
Defined. (* data: a contraction *)

(** Every pointed type is (-1)-connected. *)
#[export] Instance is_minus_one_connected_pointed (X : pType)
  : IsConnected (Tr (-1)) X
  := contr_inhabited_hprop _ (tr pt).

(** * 4. Examples *)

Example pTr_point (n : trunc_index) (A : pType)
  : point (pTr n A) = tr (point A) := idpath.

Example ptr_apply (n : trunc_index) {A : pType} (x : A)
  : @ptr n A x = tr x := idpath.

Example pequiv_ptr_apply (n : trunc_index) {A : pType} `{IsTrunc n A} (x : A)
  : @pequiv_ptr n A _ x = tr x := idpath.

Example pTr_rec_tr n {X Y : pType} `{IsTrunc n Y} (f : X ->* Y) (x : X)
  : pTr_rec n f (tr x) = f x := idpath.

Example pTr_ind_tr n {X : pType} {Y : pFam (pTr n X)} `{forall x, IsTrunc n (Y x)}
  (f : pForall X (Build_pFam (Y o tr) (dpoint Y))) (x : X)
  : pTr_ind n f (tr x) = f x := idpath.

Example pequiv_ptr_rec_apply `{Funext} {n} {X Y : pType} `{IsTrunc n Y}
  (f : pTr n X ->* Y) (x : X)
  : pequiv_ptr_rec f x = f (tr x) := idpath.

Example ptr_fmap_tr (k : trunc_index) {X Y : pType} (g : X ->* Y) (x : X)
  : ptr_fmap k g (tr x) = tr (g x) := idpath.

Example ptr_fmap_homotopic_tr (k : trunc_index) {X Y : pType} {g g' : X ->* Y}
  (p : g ==* g') (x : X)
  : ptr_fmap_homotopic k p (tr x) = ap tr (p x) := idpath.

Example ptr_natural_apply (k : trunc_index) {X Y : pType} (g : X ->* Y) (x : X)
  : ptr_natural k g x = idpath := idpath.

Example ptr_functor_pconst_tr {X Y : pType} n (x : X)
  : ptr_functor_pconst (X := X) (Y := Y) n (tr x) = idpath := idpath.

Example pequiv_ptr_functor_tr {X Y : pType} (n : trunc_index) (f : X <~>* Y) (x : X)
  : pequiv_ptr_functor n f (tr x) = tr (f x) := idpath.

