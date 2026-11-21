(** A closed submodule of a Hilbert space is a Hilbert space: for
    [(V, ip)] Hilbert and [P] a submodule closed for the metric of [ip],
    the carrier of [P] with [ip] on first projections is an inner product
    space ([isinnerproduct_submodule]) and complete
    ([ishilbert_submodule]): a Cauchy sequence of [P] is Cauchy in [V],
    and its limit lies in [P] because [P] is closed.

    Written here; a standard fact, used for [H¹₀] in J. K. Hunter, Notes
    on Partial Differential Equations (UC Davis, revised 2014-06-18),
    Corollary 4.10, p. 99, which takes the completeness of [H¹₀] with
    the standard inner product as known. No numbered result is followed.

    Contents:
    1. The restricted inner product
    2. Completeness
    3. Examples

    Layer: Topology.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import Submodule.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Compact.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import MetricLimit.
From Quince.Topology Require Import CompleteMetric.
From Quince.Topology Require Import ClosedLimit.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Hilbert.

Local Open Scope hierarchy_scope.

Section HilbertSubmodule.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} `{!IsLeftModule R V}
    (ip : V -> V -> R) (P : V -> HProp) `{!IsSubmodule (R := R) P}.

  (** * 1. The restricted inner product *)

  Definition sub_inner (u v : submodule_carrier P) : R := ip u.1 v.1.

  Global Instance isinnerproduct_submodule `{!IsInnerProduct V ip}
    : IsInnerProduct (submodule_carrier P) sub_inner.
  Proof.
    split.
    - exact _.
    - intros u v. exact (inner_sym ip u.1 v.1).
    - intros u v w. exact (inner_plus_l ip u.1 v.1 w.1).
    - intros r u v. exact (inner_scalar_l ip r u.1 v.1).
    - intros u. exact (inner_self_nonneg ip u.1).
    - intros u z. apply path_sigma_hprop. exact (inner_self_zero ip u.1 z).
  Qed.

  (** * 2. Completeness *)

  Theorem ishilbert_submodule `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsHilbert V ip} (cP : closed (H0 := open_metric (inner_dist ip)) P)
    : IsHilbert (submodule_carrier P) sub_inner.
  Proof.
    pose proof (hilbert_inner (IsHilbert := IsHilbert0)) as hi.
    split; [exact _ |].
    intros u cu.
    assert (cu1 : IsCauchy (inner_dist ip) (fun n => (u n).1)) by exact cu.
    pose proof (hilbert_complete _ cu1) as l. strip_truncations. destruct l as [y l].
    pose proof (closed_lim (inner_dist ip) P cP (fun n => (u n).1) (fun n => (u n).2) y l) as py.
    refine (tr ((y; py); snd (is_lim_sequence_metric_iff (inner_dist sub_inner) u (y; py)) _)).
    exact (fst (is_lim_sequence_metric_iff (inner_dist ip) _ y) l).
  Qed.

End HilbertSubmodule.

(** * 3. Examples *)

(** The whole space as a submodule of itself. *)
Example sub_inner_whole {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} `{!IsLeftModule R V}
    (ip : V -> V -> R) (u v : submodule_carrier (fun _ : V => Build_HProp Unit))
  : sub_inner ip (fun _ => Build_HProp Unit) u v = ip u.1 v.1
  := idpath.
