(** Polynomial functions of an operator. A derivation [hf] of
    [IsPolyFun f] builds [f] from constants and the identity by sums and
    products; [poly_op hf T] builds a map on [V] from [T] the same way,
    with constants acting by [scalar], sums pointwise and products by
    composition. For linear [T] the result is linear
    ([ismodulehom_poly_op]), any two such maps commute
    ([poly_op_commute]), and for self-adjoint [T] it is self-adjoint
    ([poly_op_selfadjoint]).

    Written here. The map is defined on the derivation, not on the
    function [f]: two derivations of one function give the same map, but
    that needs a bound on [poly_op] and is not proved here.

    Contents:
    1. The map
    2. Linearity and commuting
    3. Self-adjointness
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Analysis Require Import PolyFun.
From Quince.Functional Require Import SelfAdjoint.

Local Open Scope hierarchy_scope.

Section PolyOperator.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  (** * 1. The map *)

  (** [f(T)] along the derivation [hf] of [f]. *)
  Fixpoint poly_op {f : R -> R} (hf : IsPolyFun f) (T : V -> V) : V -> V
    := match hf with
       | polyfun_const c => fun v => scalar c v
       | polyfun_id => T
       | polyfun_plus _ _ hf hg => fun v => poly_op hf T v + poly_op hg T v
       | polyfun_mult _ _ hf hg => fun v => poly_op hf T (poly_op hg T v)
       end.

  (** * 2. Linearity and commuting *)

  Context (T : V -> V) `{!IsModuleHom (R := R) T}.

  Lemma ismodulehom_poly_op {f : R -> R} (hf : IsPolyFun f)
    : IsModuleHom (R := R) (poly_op hf T).
  Proof.
    pose proof (inner_module (ip := ip)).
    induction hf as [c | | f g hf IHf hg IHg | f g hf IHf hg IHg]; cbn.
    - srapply Build_IsModuleHom.
      + intros x y. exact (scalar_plus_r (R := R) c x y).
      + intros r x. rewrite <- !(scalar_mult (R := R)). apply (ap (fun s => scalar s x)).
        cring_paths.
    - exact _.
    - srapply Build_IsModuleHom.
      + intros x y. cbn beta.
        rewrite (modulehom_plus (R := R) (poly_op hf T)), (modulehom_plus (R := R) (poly_op hg T)).
        exact (abgroup_interchange _ _ _ _).
      + intros r x. cbn beta.
        rewrite (modulehom_scalar (R := R) (poly_op hf T)),
          (modulehom_scalar (R := R) (poly_op hg T)).
        exact (scalar_plus_r (R := R) r _ _)^.
    - exact (ismodulehom_compose _ _).
  Qed.

  Lemma poly_op_commute_T {f : R -> R} (hf : IsPolyFun f) (v : V)
    : poly_op hf T (T v) = T (poly_op hf T v).
  Proof.
    induction hf as [c | | f g hf IHf hg IHg | f g hf IHf hg IHg] in v |- *; cbn.
    - exact (modulehom_scalar (R := R) T c v)^.
    - reflexivity.
    - rewrite IHf, IHg. exact (modulehom_plus (R := R) T _ _)^.
    - rewrite IHg. exact (IHf _).
  Qed.

  Lemma poly_op_commute {f g : R -> R} (hf : IsPolyFun f) (hg : IsPolyFun g) (v : V)
    : poly_op hf T (poly_op hg T v) = poly_op hg T (poly_op hf T v).
  Proof.
    pose proof (ismodulehom_poly_op hf) as mf.
    induction hg as [c | | g1 g2 hg1 IH1 hg2 IH2 | g1 g2 hg1 IH1 hg2 IH2] in v |- *; cbn.
    - exact (modulehom_scalar (R := R) _ c v).
    - exact (poly_op_commute_T hf v).
    - rewrite (modulehom_plus (R := R) (poly_op hf T)), IH1, IH2. reflexivity.
    - rewrite IH1, IH2. reflexivity.
  Qed.

  (** * 3. Self-adjointness *)

  Lemma poly_op_selfadjoint (sT : IsSelfAdjoint ip T) {f : R -> R} (hf : IsPolyFun f)
    : IsSelfAdjoint ip (poly_op hf T).
  Proof.
    induction hf as [c | | f g hf IHf hg IHg | f g hf IHf hg IHg]; intros u v; cbn.
    - rewrite (inner_scalar_l ip), (inner_scalar_r ip). reflexivity.
    - exact (sT u v).
    - rewrite (inner_plus_l ip), (inner_plus_r ip), (IHf u v), (IHg u v). reflexivity.
    - rewrite (IHf _ v), (IHg u _), (poly_op_commute hg hf v). reflexivity.
  Qed.

  (** * 4. Examples *)

  (** The identity function gives [T]. *)
  Example poly_op_id : poly_op polyfun_id T = T := idpath.

  (** [x² + 1] gives [T² + I]. *)
  Example poly_op_square_plus_one (v : V)
    : poly_op polyfun_square_plus_one T v = T (T v) + scalar 1 v
    := idpath.

End PolyOperator.
