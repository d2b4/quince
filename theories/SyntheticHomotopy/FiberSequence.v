(** Fibre sequences. The fibre of a pointed map is purely exact before
    it ([isexact_pfib]), and [cxfib] of that complex is the identity.
    A fibre sequence [F -> X -> Y] is a map [f : X ->* Y] with a
    pointed equivalence from [F] to its fibre ([FiberSeq]); fibre
    sequences are the purely exact sequences ([isexact_purely_fiberseq],
    [fiberseq_isexact_purely]). Loops and iterated loops preserve them
    and purely exact sequences ([isexact_loops],
    [isexact_iterated_loops]), and [(n+1)]-truncation takes [Tr n]-exact
    and purely exact sequences to [Tr n]-exact ones ([isexact_ptr],
    [isexact_ptr_purely]).

    Re-proved from Coq-HoTT (commit fd312335), module
    Homotopy.ExactSequence, lines 321–443; the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md). Upstream's [fmap loops],
    [fmap (iterated_loops n)], [fmap (pTr n)] and [emap loops], of
    Coq-HoTT's WildCat (above the kernel line), are [ploops_fun],
    [iloops_fun n], [ptr_fmap n] and [pequiv_ploops_fun], their action on
    homotopies and composites SyntheticHomotopy/ExactComplex's
    [ploops_fun_htpy] and [ploops_fun_compose_htpy].

    Contents:
    1. The fibre of a map
    2. Fibre sequences
    3. Loops and truncation

    Layer: SyntheticHomotopy.
    Dependencies: Hierarchy PointedFiber, PointedMap, PointedTrunc;
    SyntheticHomotopy LoopsFunctor, PointedFiberLoops, ExactComplex,
    ExactSequence, IdentityModality; HoTT Basics, Types, HFiber,
    Pointed.Core, Pointed.Loops, Pointed.pEquiv, Modalities.Modality,
    Modalities.Descent, Truncations.Core,
    Truncations.Connectedness, Truncations.SeparatedTrunc.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber Pointed.Core Pointed.Loops Pointed.pEquiv
  Modalities.ReflectiveSubuniverse Modalities.Modality Modalities.Descent
  Truncations.Core Truncations.Connectedness Truncations.SeparatedTrunc.
From Quince.Hierarchy Require Import PointedFiber PointedMap PointedTrunc.
From Quince.SyntheticHomotopy Require Import LoopsFunctor PointedFiberLoops ExactComplex
  ExactSequence IdentityModality.

Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** * 1. The fibre of a map *)


Definition iscomplex_pfib {X Y} (f : X ->* Y)
  : IsComplex (pfib f) f.
Proof.
  srapply Build_pHomotopy.
  - intros [x p]; exact p.
  - cbn. exact (concat_p1 _ @ concat_1p _)^.
Defined. (* data: a pointed homotopy *)

Global Instance isexact_pfib {X Y} (f : X ->* Y)
  : IsExact purely (pfib f) f.
Proof.
  exists (iscomplex_pfib f).
  exact _.
Defined. (* data: exactness, whose complex is used *)

(** When applied to the standard fiber, [cxfib] is the identity map. *)
Definition cxfib_pfib {X Y : pType} (f : X ->* Y)
  : cxfib (iscomplex_pfib f) ==* pmap_idmap.
Proof.
  pointed_reduce.
  reflexivity.
Defined. (* data: a pointed homotopy *)

(** * 2. Fibre sequences *)

(** Fiber sequences can alternatively be defined as an equivalence to the fiber of some map. *)
Definition FiberSeq (F X Y : pType) := { f : X ->* Y & F <~>* pfiber f }.

Definition i_fiberseq {F X Y} (fs : FiberSeq F X Y)
  : F ->* X
  := pfib fs.1 o* fs.2.

Global Instance isexact_purely_fiberseq {F X Y : pType} (fs : FiberSeq F X Y)
  : IsExact purely (i_fiberseq fs) fs.1.
Proof.
  srapply Build_IsExact; [ srapply Build_pHomotopy | ].
  - intros u; cbn.
    exact ((fs.2 u).2).
  - apply moveL_pV. cbn.
    refine (concat_p1 _ @ _).
    apply moveL_Mp.
    refine (_ @ (point_eq fs.2)..2).
    refine (_ @ (transport_paths_Fl _ _)^).
    apply whiskerR, inverse2, ap, concat_p1.
  - intros [x p].
    apply contr_map_isequiv.
    change (IsEquiv fs.2); exact _.
Defined. (* data: exactness, whose complex is used *)

Definition pequiv_cxfib {F X Y : pType} {i : F ->* X} {f : X ->* Y}
  `{IsExact purely F X Y i f}
  : F <~>* pfiber f
  := Build_pEquiv (cxfib cx_isexact) _.

Definition fiberseq_isexact_purely {F X Y : pType} (i : F ->* X) (f : X ->* Y)
  `{IsExact purely F X Y i f} : FiberSeq F X Y
  := (f; pequiv_cxfib).
(** * 3. Loops and truncation *)


(** It's easier to show that [loops] preserves fiber sequences than that it preserves purely-exact sequences. *)
Definition fiberseq_loops {F X Y} (fs : FiberSeq F X Y)
  : FiberSeq (loops F) (loops X) (loops Y).
Proof.
  refine (ploops_fun fs.1; _).
  refine (_ o*E pequiv_ploops_fun fs.2).
  exact (pfiber_fmap_loops fs.1)^-1*.
Defined. (* data: a fibre sequence *)

(** Now we can deduce that [loops] preserves purely-exact sequences. The hardest part is modifying the first map back to [ploops_fun i]. *)
Global Instance isexact_loops {F X Y} (i : F ->* X) (f : X ->* Y)
  `{IsExact purely F X Y i f}
  : IsExact purely (ploops_fun i) (ploops_fun f).
Proof.
  refine (@isexact_homotopic_i purely _ _ _ _ (ploops_fun i) _ (ploops_fun f)
    (isexact_purely_fiberseq (fiberseq_loops (fiberseq_isexact_purely i f)))).
  transitivity (ploops_fun (pfib f) o* ploops_fun (cxfib cx_isexact)).
  - refine (_ @* ploops_fun_compose_htpy _ _).
    apply ploops_fun_htpy.
    symmetry; apply pfib_cxfib.
  - refine (_ @* pmap_compose_assoc _ _ _).
    refine (pmap_prewhisker (ploops_fun (cxfib cx_isexact)) _).
    apply moveL_pequiv_fV.
    apply pr1_pfiber_fmap_loops.
Defined. (* data: exactness, whose complex is used *)

Global Instance isexact_iterated_loops {F X Y}
  (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f} (n : nat)
  : IsExact purely (iloops_fun n i) (iloops_fun n f).
Proof.
  induction n as [|n IHn]; [ assumption | apply isexact_loops; assumption ].
Defined. (* data: exactness, whose complex is used *)

(** (n.+1)-truncation preserves n-exactness. *)
Global Instance isexact_ptr `{Univalence} (n : trunc_index)
  {F X Y : pType} (i : F ->* X) (f : X ->* Y)
  `{IsExact (Tr n) F X Y i f}
  : IsExact (Tr n) (ptr_fmap n.+1 i) (ptr_fmap n.+1 f).
Proof.
  exists (iscomplex_ptr n.+1 i f cx_isexact).
  srefine (cancelR_conn_map (Tr n) (@tr n.+1 F)
    (@cxfib _ _ _ (ptr_fmap n.+1 i) (ptr_fmap n.+1 f) _)).
  { intros x; rapply isconnected_pred. }
  napply conn_map_homotopic.
  2:napply (conn_map_compose _ (cxfib _)
               (functor_hfiber (fun y => (to_O_natural (Tr n.+1) f y)^)
                               (point Y))).
  3:pose @O_lex_leq_Tr; rapply (OO_conn_map_functor_hfiber_to_O).
  - intros x; refine (path_sigma' _ 1 _); cbn.
    (* This is even simpler than it looks, because for truncations [to_O_natural n.+1 := 1], [to n.+1 := tr], and [cx_const := H]. *)
    exact (1 @@ (concat_p1 _)^).
  - exact _.
Defined. (* data: exactness, whose complex is used *)

(** In particular, (n.+1)-truncation takes fiber sequences to n-exact ones. *)
Global Instance isexact_ptr_purely `{Univalence} (n : trunc_index)
  {F X Y : pType} (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f}
  : IsExact (Tr n) (ptr_fmap n.+1 i) (ptr_fmap n.+1 f).
Proof.
  rapply isexact_ptr.
  exists cx_isexact.
  intros z; apply isconnected_contr.
  exact (conn_map_isexact (f := f) (i := i) z).
Defined. (* data: exactness, whose complex is used *)

(** * 4. Examples *)

Example i_fiberseq_apply {F X Y : pType} (fs : FiberSeq F X Y) (u : F)
  : i_fiberseq fs u = (fs.2 u).1
  := idpath.

Example cxfib_pfib_apply {X Y : pType} (f : X ->* Y) (u : pfiber f)
  : cxfib (iscomplex_pfib f) u = u
  := idpath.
