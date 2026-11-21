(** Pointed maps out of spheres are iterated loops. Pointed maps out of
    [pBool] are points ([pmap_from_bool]): such a map is its value at
    [false], its value at [true] being the base point. By induction,
    with the loop–suspension adjunction, pointed maps out of
    [psphere n] are the [n]-fold loops ([pmap_from_psphere_iterated_loops]);
    the case [n = 1] through the circle is the kernel's
    [pmap_from_circle_loops].

    Re-proved from Coq-HoTT (commit fd312335), module Spaces.Spheres,
    lines 63–73 and 294–end; the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md).
    Upstream's [emap loops], an action of Coq-HoTT's WildCat (above the
    kernel line), is [pequiv_ploops_fun] here.

    Contents:
    1. Pointed maps out of [pBool]
    2. Pointed maps out of spheres

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Spaces.Spheres (lines 63–73, 294–end:
    pmap_from_bool, pmap_from_psphere_iterated_loops); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 20 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops Pointed.pEquiv.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import Spheres LoopSuspAdjoint
  PointedFiberLoops.

Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** * 1. Pointed maps out of [pBool] *)

Definition pmap_from_bool `{Funext} (X : pType)
  : (pBool ->** X) <~>* X.
Proof.
  snapply Build_pEquiv'.
  - refine (_ oE (issig_pmap _ _)^-1%equiv).
    refine (_ oE (equiv_functor_sigma_pb (equiv_bool_rec_uncurried X))^-1%equiv); cbn.
    make_equiv_contr_basedpaths.
  - reflexivity.
Defined. (* data: a pointed equivalence, computed with *)

Example pmap_from_bool_apply `{Funext} (X : pType) (f : pBool ->** X)
  : pmap_from_bool X f = f false
  := idpath.

(** * 2. Pointed maps out of spheres *)

(** Iterated loop spaces are pointed maps from spheres. *)
Definition pmap_from_psphere_iterated_loops `{Funext} (n : nat) (X : pType)
  : (psphere n ->** X) <~>* iterated_loops n X.
Proof.
  induction n as [|n IHn]; simpl.
  - exact (pmap_from_bool X o*E pequiv_pequiv_precompose pequiv_S0_Bool^-1* ).
  - refine (pequiv_ploops_fun IHn o*E _).
    refine (_ o*E loop_susp_adjoint (psphere n) _).
    symmetry; apply equiv_loops_ppforall.
Defined. (* data: a pointed equivalence, built by recursion *)

Example pmap_from_psphere_iterated_loops_0 `{Funext} (X : pType)
  (f : psphere 0 ->** X)
  : pmap_from_psphere_iterated_loops 0 X f = f South
  := idpath.
