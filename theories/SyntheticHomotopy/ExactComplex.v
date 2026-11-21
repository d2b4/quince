(** Very short complexes of pointed maps. A pair [i : F ->* X],
    [f : X ->* Y] is a complex when [f o* i] is the constant map
    ([IsComplex]); it then factors [i] through the fibre of [f]
    ([cxfib], [pfib_cxfib]). Complexes are preserved by truncation, by
    loops and iterated loops, by homotopies of either map, and by
    squares of equivalences; any map is a complex after the constant
    map out of the unit; and the condition is a proposition over a set.

    Re-proved from Coq-HoTT (commit fd312335), module
    Homotopy.ExactSequence, lines 1–134; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md). Upstream acts on maps and homotopies by
    the functors [fmap loops], [fmap (iterated_loops n)] and
    [fmap (pTr n)] of Coq-HoTT's WildCat (above the kernel line); here
    they are [ploops_fun], [iloops_fun n] and [ptr_fmap n], acting on
    homotopies and composites by SyntheticHomotopy/LoopsFunctor's
    [ploops_fun_htpy], [ploops_fun_compose_htpy], [ploops_fun_pconst]
    and Hierarchy/PointedTrunc's [ptr_fmap_homotopic],
    [ptr_fmap_compose], [ptr_functor_pconst].

    Contents:
    1. Complexes and the induced map into the fibre
    2. Preservation of complexes

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.ExactSequence (lines 1–134:
    IsComplex, cxfib, pfib_cxfib, iscomplex_ptr, iscomplex_loops,
    iscomplex_iterated_loops, iscomplex_homotopic_i, iscomplex_homotopic_f,
    iscomplex_cancelL, iscomplex_equiv_i, iscomplex_equiv_fiber,
    iscomplex_trivial, ishprop_iscomplex_hset); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 117 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.pEquiv.
From Quince.Hierarchy Require Import PointedFiber PointedMap PointedTrunc.
From Quince.SyntheticHomotopy Require Import LoopsFunctor.

Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** * 1. Complexes and the induced map into the fibre *)

(** A (very short) complex is a pair of pointed maps whose composite is
    the constant map. *)
Definition IsComplex {F X Y} (i : F ->* X) (f : X ->* Y)
  := (f o* i ==* pconst).

(** It factors the first map through the fibre of the second. *)
Definition cxfib {F X Y : pType} {i : F ->* X} {f : X ->* Y}
  (cx : IsComplex i f)
  : F ->* pfiber f.
Proof.
  srapply Build_pMap.
  - exact (fun x => (i x; cx x)).
  - cbn. refine (path_sigma' _ (point_eq i) _); cbn.
    refine (transport_paths_Fl _ _ @ _).
    apply moveR_Vp.
    exact ((concat_p1 _)^ @ point_htpy cx).
Defined. (* computes: cxfib_apply *)

Definition pfib_cxfib {F X Y : pType} {i : F ->* X} {f : X ->* Y}
  (cx : IsComplex i f)
  : pfib f o* cxfib cx ==* i.
Proof.
  srapply Build_pHomotopy.
  - reflexivity.
  - cbn. rewrite ap_pr1_path_sigma; hott_simpl.
Defined. (* data: a pointed homotopy *)

(** * 2. Preservation of complexes *)

Definition iscomplex_ptr (n : trunc_index) {F X Y : pType}
  (i : F ->* X) (f : X ->* Y) (cx : IsComplex i f)
  : IsComplex (ptr_fmap n i) (ptr_fmap n f).
Proof.
  refine ((ptr_fmap_compose n f i)^* @* _).
  refine (_ @* ptr_functor_pconst n).
  exact (ptr_fmap_homotopic n cx).
Defined. (* data: a pointed homotopy *)

Definition iscomplex_loops {F X Y : pType}
  (i : F ->* X) (f : X ->* Y) (cx : IsComplex i f)
  : IsComplex (ploops_fun i) (ploops_fun f).
Proof.
  refine ((ploops_fun_compose_htpy f i)^* @* _ @* ploops_fun_pconst).
  exact (ploops_fun_htpy cx).
Defined. (* data: a pointed homotopy *)

Definition iscomplex_iterated_loops {F X Y : pType}
  (i : F ->* X) (f : X ->* Y) (cx : IsComplex i f) (n : nat)
  : IsComplex (iloops_fun n i) (iloops_fun n f).
Proof.
  induction n as [|n IHn]; [ exact cx | ].
  apply iscomplex_loops; assumption.
Defined. (* data: a pointed homotopy *)

(** Passage across homotopies. *)
Definition iscomplex_homotopic_i {F X Y : pType}
  {i i' : F ->* X} (ii : i' ==* i) (f : X ->* Y) (cx : IsComplex i f)
  : IsComplex i' f := pmap_postwhisker f ii @* cx.

Definition iscomplex_homotopic_f {F X Y : pType}
  (i : F ->* X) {f f' : X ->* Y} (ff : f' ==* f) (cx : IsComplex i f)
  : IsComplex i f'
  := pmap_prewhisker i ff @* cx.

(** Cancelling an equivalence after the second map. *)
Definition iscomplex_cancelL {F X Y Y' : pType}
  (i : F ->* X) (f : X ->* Y) (e : Y <~>* Y') (cx : IsComplex i (e o* f))
  : IsComplex i f.
Proof.
  refine (_ @* precompose_pconst e^-1*).
  apply moveL_pequiv_Vf.
  exact ((pmap_compose_assoc _ _ _)^* @* cx).
Defined. (* data: a pointed homotopy *)

(** Passage across squares with equivalences. *)
Definition iscomplex_equiv_i {F F' X X' Y : pType}
  (i : F ->* X) (i' : F' ->* X')
  (g : F' <~>* F) (h : X' <~>* X) (p : h o* i' ==* i o* g)
  (f : X ->* Y)
  (cx: IsComplex i f)
  : IsComplex i' (f o* h).
Proof.
  refine (pmap_compose_assoc _ _ _ @* _).
  refine (pmap_postwhisker f p @* _).
  refine ((pmap_compose_assoc _ _ _)^* @* _).
  refine (pmap_prewhisker g cx @* _).
  apply postcompose_pconst.
Defined. (* data: a pointed homotopy *)

(** With only an equivalence on the fibre. *)
Definition iscomplex_equiv_fiber {F F' X Y : pType}
  (i : F ->* X) (f : X ->* Y) (phi : F' <~>* F)
  `{cx : IsComplex i f}
  : IsComplex (i o* phi) f.
Proof.
  refine ((pmap_compose_assoc _ _ _)^* @* _).
  refine (pmap_prewhisker _ cx @* _).
  apply postcompose_pconst.
Defined. (* data: a pointed homotopy *)

(** Any pointed map is a complex after the constant map from the unit. *)
Definition iscomplex_trivial {X Y : pType} (f : X ->* Y)
  : IsComplex (@pconst pUnit X) f.
Proof.
  srapply Build_pHomotopy.
  - intro x; cbn.
    exact (point_eq f).
  - cbn; symmetry.
    exact (concat_p1 _ @ concat_1p _).
Defined. (* data: a pointed homotopy *)

(** Over a set, being a complex is a proposition. *)
Global Instance ishprop_iscomplex_hset `{Funext} {F X Y : pType} `{IsHSet Y}
  (i : F ->* X) (f : X ->* Y)
  : IsHProp (IsComplex i f) := _.

(** * 3. Examples *)

Example cxfib_apply {F X Y : pType} {i : F ->* X} {f : X ->* Y}
  (cx : IsComplex i f) (x : F)
  : cxfib cx x = (i x; cx x)
  := idpath.

Example iscomplex_trivial_apply {X Y : pType} (f : X ->* Y) (x : pUnit)
  : iscomplex_trivial f x = point_eq f
  := idpath.
