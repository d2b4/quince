(** Completeness carried across equivalent metrics: if
    [d₁ ≤ a d₂] and [d₂ ≤ b d₁] with [a, b > 0] and [d₁] is complete,
    so is [d₂] ([iscomplete_equiv_dist]). For two inner products on one
    space with comparable norms this gives [iscomplete_equiv_inner].

    Written here, following J. K. Hunter, Notes on Partial Differential
    Equations (UC Davis, revised 2014-06-18), proof of Corollary 4.10,
    p. 99: two equivalent norms on [H¹₀], one of them complete, so the
    other is complete. The general statement is standard and is not
    taken from a numbered result.

    Contents:
    1. Equivalent metrics
    2. Equivalent inner products

    Layer: Topology.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import MetricLimit.
From Quince.Topology Require Import CompleteMetric.
From Quince.Topology Require Import InnerNorm.

Local Open Scope hierarchy_scope.

(** * 1. Equivalent metrics *)

Section EquivDist.

  Context {X : Type} (d1 d2 : X -> X -> R) `{!IsMetric d1} `{!IsMetric d2}.

  Theorem iscomplete_equiv_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (hb : 0 < b)
      (h1 : forall x y, d1 x y ≤ a * d2 x y) (h2 : forall x y, d2 x y ≤ b * d1 x y)
    : IsComplete d1 -> IsComplete d2.
  Proof.
    intros c1 u cu.
    assert (cu1 : IsCauchy d1 u).
    { intros e he. pose proof (cu (e / a) (Rdiv_pos _ _ he ha)) as k.
      strip_truncations. destruct k as [N k]. refine (tr (N; fun m n hm hn => _)).
      pose proof (k m n hm hn) as km. pose proof (h1 (u m) (u n)) as hmn.
      pose proof (Rmult_lt_compat_l _ _ _ ha km) as t.
      assert (e1 : a * (e / a) = e) by cfield_lra. linarith. }
    pose proof (c1 u cu1) as l. strip_truncations. destruct l as [x l].
    refine (tr (x; snd (is_lim_sequence_metric_iff d2 u x) (fun e he => _))).
    pose proof (fst (is_lim_sequence_metric_iff d1 u x) l (e / b) (Rdiv_pos _ _ he hb)) as k.
    strip_truncations. destruct k as [N k]. refine (tr (N; fun n hn => _)).
    pose proof (k n hn) as kn. pose proof (h2 x (u n)) as hxn.
    pose proof (Rmult_lt_compat_l _ _ _ hb kn) as t.
    assert (e1 : b * (e / b) = e) by cfield_lra. linarith.
  Qed.

End EquivDist.

(** * 2. Equivalent inner products *)

Section EquivInner.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V}
    (ip1 ip2 : V -> V -> R) `{!IsInnerProduct V ip1} `{!IsInnerProduct V ip2}.

  Corollary iscomplete_equiv_inner `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (hb : 0 < b)
      (h1 : forall v, inner_norm ip1 v ≤ a * inner_norm ip2 v)
      (h2 : forall v, inner_norm ip2 v ≤ b * inner_norm ip1 v)
    : IsComplete (inner_dist ip1) -> IsComplete (inner_dist ip2).
  Proof.
    exact (iscomplete_equiv_dist (inner_dist ip1) (inner_dist ip2) a b ha hb
             (fun x y => h1 (x - y)) (fun x y => h2 (x - y))).
  Qed.

End EquivInner.
