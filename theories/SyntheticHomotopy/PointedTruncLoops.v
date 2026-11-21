(** Truncations of pointed types and loop spaces. The [n]-truncation
    of the loop space of a pointed type is the loop space of its
    [n+1]-truncation ([ptr_loops]), compatibly with the truncation maps
    ([ptr_loops_commutes]), and so for iterated loop spaces; pointed
    truncation preserves binary products.

    Re-proved from Coq-HoTT (commit fd312335), module Pointed.pTrunc,
    lines 102–159; the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md); the rest of it
    is Hierarchy/PointedTrunc. Upstream's [fmap loops] and [emap loops]
    are SyntheticHomotopy/LoopsFunctor's [ploops_fun] and
    PointedFiberLoops' [pequiv_ploops_fun].

    Contents:
    1. Loop spaces and products
    2. Examples

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Pointed.pTrunc (lines 102–159:
    ptr_loops, ptr_iterated_loops, ptr_loops_eq, path_Tr_commutes,
    ptr_loops_commutes, pequiv_ptr_prod); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 53 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Pointed.Core Pointed.pEquiv Pointed.Loops.
From HoTT Require Import Truncations.Core Truncations.SeparatedTrunc.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.SyntheticHomotopy Require Import LoopsFunctor PointedFiberLoops.

Local Open Scope pointed_scope.

(** * 1. Loop spaces and products *)

Definition ptr_loops `{Univalence} (n : trunc_index) (A : pType)
  : pTr n (loops A) <~>* loops (pTr n.+1 A).
Proof.
  srapply Build_pEquiv'.
  1: apply equiv_path_Tr.
  reflexivity.
Defined. (* data: a pointed equivalence *)

Definition ptr_iterated_loops `{Univalence} (n : trunc_index)
  (k : nat) (A : pType)
  : pTr n (iterated_loops k A) <~>* iterated_loops k (pTr (trunc_index_inc' n k) A).
Proof.
  revert A n.
  induction k.
  { intros A n; cbn.
    exact pequiv_pmap_idmap. }
  intros A n.
  cbn; refine (_ o*E _).
  1: apply ptr_loops.
  apply pequiv_ploops_fun.
  apply IHk.
Defined. (* data: a pointed equivalence *)

Definition ptr_loops_eq `{Univalence} (n : trunc_index) (A : pType)
  : pTr n (loops A) = loops (pTr n.+1 A) :> pType
  := path_ptype (ptr_loops n A).

(** Upstream: this generalizes a goal that appears in
    [ptr_loops_commutes], allowing us to prove it by path induction. *)
Definition path_Tr_commutes (n : trunc_index) (A : Type) (a0 a1 : A) (p : a0 = a1)
  : path_Tr (n:=n) (tr p) = ap tr p.
Proof.
  by destruct p.
Defined. (* data: a path *)

(** [ptr_loops] commutes with the two [ptr] maps. *)
Definition ptr_loops_commutes `{Univalence} (n : trunc_index) (A : pType)
  : ptr_loops n A o* ptr ==* ploops_fun (@ptr n.+1 A).
Proof.
  snapply Build_pHomotopy.
  - intro p. exact (path_Tr_commutes _ _ _ _ p @ (concat_1p _ @ concat_p1 _)^).
  - reflexivity.
Defined. (* data: a pointed homotopy *)

(** Pointed truncation preserves binary products. *)
Definition pequiv_ptr_prod (n : trunc_index) (A B : pType)
  : pTr n (A * B) <~>* pTr n A * pTr n B.
Proof.
  snapply Build_pEquiv'.
  1: napply equiv_Trunc_prod_cmp.
  reflexivity.
Defined. (* data: a pointed equivalence *)


(** * 2. Examples *)

Example ptr_loops_point `{Univalence} (n : trunc_index) (A : pType)
  : ptr_loops n A (point (pTr n (loops A))) = idpath := idpath.

Example ptr_iterated_loops_zero `{Univalence} (n : trunc_index) (A : pType) (x : Tr n A)
  : ptr_iterated_loops n 0 A x = x := idpath.

Example path_Tr_commutes_1 (n : trunc_index) (A : Type) (a : A)
  : path_Tr_commutes n A a a idpath = idpath := idpath.

Example pequiv_ptr_prod_tr (n : trunc_index) (A B : pType) (a : A) (b : B)
  : pequiv_ptr_prod n A B (tr (a, b)) = (tr a, tr b) := idpath.
