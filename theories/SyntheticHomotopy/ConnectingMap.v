(** Connecting maps. For a purely exact [F -> X -> Y], the loops of
    [Y] map to [F] by the connecting map, which continues the sequence
    to a fibre sequence [Ω Y -> F -> X] ([connect_fiberseq],
    [connecting_map]); [Ω X -> Ω Y -> F] is purely exact again
    ([isexact_connect_R]). A pointed family has the connecting map that
    transports the base point along a loop ([connecting_map_family]).
    The connecting map of the tautological fibre sequence of a map is
    natural in squares of pointed maps ([connecting_map_natural_functor],
    [connecting_map_natural]); through [cxfib] the connecting map of an
    exact sequence is that of the tautological one
    ([connecting_map_cxfib]); and the connecting map of the doubly
    iterated fibre sequence is loop inversion followed by the loops of
    the map ([connecting_map_pfib2], [pfiber2_loops_pfib2]).

    Re-proved from Coq-HoTT (commit fd312335), module
    Homotopy.ExactSequence, lines 444–617; the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md). Upstream's [fmap loops] of Coq-HoTT's
    WildCat (above the kernel line) is [ploops_fun], and its identity
    law [fmap_id loops] is SyntheticHomotopy/LoopsFunctor's
    [ploops_fun_idmap_htpy]; upstream inverts the square of
    [isexact_connect_R] with WildCat's [vinverse], here
    [square_pequiv_inverse] over the kernel's [moveR_pequiv_Vf] and
    [moveL_pequiv_fV].

    Contents:
    1. Connecting maps
    2. Naturality and rotation of the connecting map

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.ExactSequence (lines 444–617:
    square_pfib_pequiv_cxfib, connect_fiberseq, connecting_map,
    isexact_connect_R, connecting_map_family, pequiv_pfiber_cxfib_taut,
    connecting_map_natural_functor, connecting_map_natural,
    connecting_map_cxfib, connecting_map_pfib2, pfiber2_loops_pfib2); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 161 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops Pointed.pEquiv.
From Quince.Hierarchy Require Import PointedFiber.
From Quince.SyntheticHomotopy Require Import LoopsFunctor PointedFiberLoops ExactComplex
  ExactSequence FiberSequence IdentityModality.

Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** * 1. Connecting maps *)

(** A square of pointed equivalences and maps inverts along its
    equivalences. *)
Definition square_pequiv_inverse {A B C D : pType}
  {i : A ->* B} {j : C ->* D} (e : C <~>* A) (k : D <~>* B)
  (s : k o* j ==* i o* e)
  : k^-1* o* i ==* j o* e^-1*.
Proof.
  apply moveR_pequiv_Vf.
  refine (_ @* pmap_compose_assoc _ _ _).
  apply moveL_pequiv_fV.
  exact s^*.
Defined. (* data: a pointed homotopy *)

(** It's useful to see [pfib_cxfib] as a degenerate square. *)
Definition square_pfib_pequiv_cxfib {F X Y : pType}
  (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f}
  : pequiv_pmap_idmap o* i ==* pfib f o* pequiv_cxfib.
Proof.
  refine (pmap_postcompose_idmap _ @* _).
  symmetry; apply pfib_cxfib.
Defined. (* data: a pointed homotopy, unfolded by connecting_map_cxfib *)

(** The connecting maps for the long exact sequence of loop spaces,
    defined as an extension to a fiber sequence. *)
Definition connect_fiberseq {F X Y}
  (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f}
  : FiberSeq (loops Y) F X.
Proof.
  exists i.
  exact (((pfiber2_loops f) o*E (pequiv_pfiber _ _ (square_pfib_pequiv_cxfib i f)))^-1*).
Defined. (* data: a fibre sequence, unfolded by the naturality lemmas *)

Definition connecting_map {F X Y}
  (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f}
  : loops Y ->* F
  := i_fiberseq (connect_fiberseq i f).

(** A loop of [Y] goes to the point of [F] in the fibre of [i] that it
    corresponds to. *)
Example connecting_map_apply {F X Y}
  (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f} (l : loops Y)
  : connecting_map i f l = ((connect_fiberseq i f).2 l).1
  := idpath.

Global Instance isexact_connect_R {F X Y}
  (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f}
  : IsExact purely (ploops_fun f) (connecting_map i f).
Proof.
  refine (isexact_equiv_i (Y := F) purely
          (pfib (pfib i)) (ploops_fun f)
          (((loops_inv X) o*E
            (pfiber2_loops (pfib f)) o*E
           (pequiv_pfiber _ _ (square_pequiv_pfiber _ _ (square_pfib_pequiv_cxfib i f))))^-1*)
          (((pfiber2_loops f) o*E (pequiv_pfiber _ _ (square_pfib_pequiv_cxfib i f)))^-1*)
          _ (pfib i)).
  apply square_pequiv_inverse.
  refine (pmap_compose_assoc _ _ _ @* _).
  refine (pmap_postwhisker _
            (square_pequiv_pfiber _ _ (square_pequiv_pfiber _ _ (square_pfib_pequiv_cxfib i f)))
          @* _).
  refine ((pmap_compose_assoc _ _ _)^* @* _).
  refine (pmap_prewhisker _ (pfiber2_fmap_loops f) @* _).
  exact (pmap_compose_assoc _ _ _).
Defined. (* data: exactness, whose complex is used *)

(** The connecting map associated to a pointed family. *)
Definition connecting_map_family {Y : pType} (P : pFam Y)
  : loops Y ->* [P pt, dpoint P].
Proof.
  srapply Build_pMap.
  - intro l.
    apply (transport P l).
    apply P.
  - reflexivity.
Defined. (* computes: the Example below reduces through it *)

Example connecting_map_family_apply {Y : pType} (P : pFam Y) (l : loops Y)
  : connecting_map_family P l = transport P l (dpoint P)
  := idpath.

(** * 2. Naturality and rotation of the connecting map *)

(** The fiber functor of the tautological [cxfib] square is the
    identity. *)
Definition pequiv_pfiber_cxfib_taut {X Y : pType} (f : X ->* Y)
  : pequiv_pfiber pequiv_cxfib pequiv_pmap_idmap
      (square_pfib_pequiv_cxfib (pfib f) f)
    ==* pmap_idmap.
Proof.
  pointed_reduce_pmap f.
  snapply Build_pHomotopy.
  - intros [[x w] v].
    snapply path_sigma'.
    + reflexivity.
    + cbn.
      exact (concat_p1 _ @ concat_1p _ @ ap_idmap v).
  - reflexivity.
Defined. (* data: a pointed homotopy *)

(** The connecting map of the tautological fiber sequence is natural in
    arbitrary squares of pointed maps. *)
Definition connecting_map_natural_functor {X Y X' Y' : pType}
  {f : X ->* Y} {f' : X' ->* Y'} {h : X' ->* X} {k : Y' ->* Y}
  (q : k o* f' ==* f o* h)
  : functor_pfiber q o* connecting_map (pfib f') f'
    ==* connecting_map (pfib f) f o* ploops_fun k.
Proof.
  unfold connecting_map, i_fiberseq, connect_fiberseq, ".1", ".2".
  lhs_V' napply pmap_compose_assoc.
  lhs' napply (pmap_prewhisker _
                 (square_functor_pfiber (square_functor_pfiber q))).
  lhs' napply pmap_compose_assoc.
  rhs' napply pmap_compose_assoc.
  napply pmap_postwhisker.
  napply moveL_pequiv_Vf.
  lhs_V' napply pmap_compose_assoc.
  rapply moveR_pequiv_fV.
  lhs' napply (pmap_prewhisker _
                 (pmap_postwhisker _ (pequiv_pfiber_cxfib_taut f)
                    @* pmap_precompose_idmap _)).
  rhs' napply (pmap_postwhisker _
                 (pmap_postwhisker _ (pequiv_pfiber_cxfib_taut f')
                    @* pmap_precompose_idmap _)).
  exact (pfiber2_loops_natural_functor q).
Defined. (* data: a pointed homotopy *)

(** The same for an equivalence square. *)
Definition connecting_map_natural {X Y X' Y' : pType}
  {f : X ->* Y} {f' : X' ->* Y'} (h : X' <~>* X) (k : Y' <~>* Y)
  (q : k o* f' ==* f o* h)
  : pequiv_pfiber h k q o* connecting_map (pfib f') f'
    ==* connecting_map (pfib f) f o* ploops_fun k
  := connecting_map_natural_functor q.

(** Through [cxfib], the connecting map of an exact sequence agrees
    with the connecting map of the tautological fiber sequence. *)
Definition connecting_map_cxfib {F X Y : pType}
  (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f}
  : pequiv_cxfib o* connecting_map i f ==* connecting_map (pfib f) f.
Proof.
  unfold connecting_map, i_fiberseq, connect_fiberseq, ".1", ".2".
  lhs_V' napply pmap_compose_assoc.
  lhs' napply (pmap_prewhisker _
                 (square_pequiv_pfiber _ _ (square_pfib_pequiv_cxfib i f))).
  lhs' napply pmap_compose_assoc.
  napply pmap_postwhisker.
  napply moveR_pequiv_fV.
  napply moveL_pequiv_Vf.
  lhs' napply pmap_compose_assoc.
  napply pmap_postwhisker.
  lhs' napply (pmap_prewhisker _ (pequiv_pfiber_cxfib_taut f)).
  napply pmap_postcompose_idmap.
Defined. (* data: a pointed homotopy *)

(** Through [pfiber2_loops], the connecting map of the doubly-iterated
    tautological fiber sequence is loop inversion followed by [loops]
    of the map. *)
Definition connecting_map_pfib2 {F X : pType} (i : F ->* X)
  : pfiber2_loops i o* connecting_map (pfib (pfib i)) (pfib i)
    ==* ploops_fun i o* loops_inv F.
Proof.
  unfold connecting_map, i_fiberseq, connect_fiberseq, ".1", ".2".
  lhs_V' napply pmap_compose_assoc.
  napply moveR_pequiv_fV.
  lhs' napply (pfiber2_fmap_loops i).
  rhs' napply pmap_compose_assoc.
  napply pmap_postwhisker.
  napply pmap_postwhisker.
  napply (pmap_postwhisker _ (pequiv_pfiber_cxfib_taut (pfib i))
          @* pmap_precompose_idmap _)^*.
Defined. (* data: a pointed homotopy *)

(** Through [pfiber2_loops], the double fiber projection of an exact
    sequence is loop inversion followed by [loops] of the projection. *)
Definition pfiber2_loops_pfib2 {F X Y : pType}
  (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f}
  : pfiber2_loops f
    o* pequiv_pfiber _ _ (square_pfib_pequiv_cxfib i f)
    o* pfib (pfib i)
    ==* ploops_fun f o* (loops_inv X o* pfiber2_loops i).
Proof.
  lhs' napply pmap_compose_assoc.
  lhs' napply (pmap_postwhisker _
                 (square_pequiv_pfiber _ _
                    (square_pequiv_pfiber _ _
                       (square_pfib_pequiv_cxfib i f)))).
  lhs_V' napply pmap_compose_assoc.
  lhs' napply (pmap_prewhisker _ (pfiber2_fmap_loops f)).
  lhs' napply pmap_compose_assoc.
  lhs' napply (pmap_postwhisker _ (pmap_compose_assoc _ _ _)).
  lhs' napply (pmap_postwhisker _ (pmap_postwhisker _
                 (pfiber2_loops_natural pequiv_cxfib pequiv_pmap_idmap
                    (square_pfib_pequiv_cxfib i f)))).
  napply pmap_postwhisker.
  napply pmap_postwhisker.
  lhs' refine (pmap_prewhisker _ (ploops_fun_idmap_htpy X)).
  napply pmap_postcompose_idmap.
Defined. (* data: a pointed homotopy *)
