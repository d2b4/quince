(** Continuity for the sup metric on [R]ⁿ from continuity at each
    point in the sense of Analysis/FrechetDerivative, the Euclidean
    [dot h h < d] form ([iscontinuous_of_continuous_at_vec]): the
    preimage of an open set is open for Analysis/OpenVec's balls, which
    EuclideanCompact matches with the open sets of the sup metric. A
    permutation of the coordinates is continuous for the sup metric
    ([continuous_vec_permute]), as it moves no coordinate's distance. A
    map with continuous partials everywhere is continuous
    ([iscontinuous_of_partials]), through Analysis/ContinuousPartials'
    derivative.

    Original.

    Contents:
    1. Continuity for the sup metric

    Layer: Topology.
    Dependencies: EuclideanCompact, InnerNorm, SupMetric, RealMetric,
    MetricLimit, Metric, Space; Analysis ContinuousPartials,
    PartialIncrement, ContinuityVec, FrechetDerivative, OpenVec; LinearAlgebra DotProduct; Algebra
    FreeModule; Combinatorics FiniteTypes; Reals Axioms, Derived, Ring,
    Inequalities, Abs, AbsTriangle, Dist; Hierarchy FinSets, Operations, Notations;
    HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Ring Inequalities Abs AbsTriangle Dist.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import OpenVec FrechetDerivative ContinuityVec PartialIncrement
  ContinuousPartials.
From Quince.Topology Require Import Space Metric MetricLimit RealMetric SupMetric InnerNorm
  EuclideanCompact.

Local Open Scope hierarchy_scope.

#[local] Existing Instance open_R.
#[local] Instance open_vec (n : nat) : Open (Fin n -> R) := open_metric sup_dist.

(** * 1. Continuity for the sup metric *)

Section Continuity.

  Context `{Funext}.

  Lemma iscontinuous_of_continuous_at_vec {n : nat} (f : (Fin n -> R) -> R)
    (hf : forall x, continuous_at_vec (fun z (_ : Fin 1) => f z) x)
    : IsContinuous f.
  Proof.
    intros V oV.
    apply (snd (open_sup_iff_inner _)). apply (fst (isopenvec_iff_open _)).
    intros x vx.
    pose proof (fst (open_metric_iff Rdist V) oV (f x) vx) as he. strip_truncations.
    destruct he as [e [pe se]].
    refine (Trunc_functor (-1) _ (hf x (e * e) (Rmult_lt_0_compat _ _ pe pe))).
    intros [d [pd hd]]. refine (d; (pd, fun k hk => se _ _)).
    pose proof (hd k hk) as h1.
    change (dot (fun _ : Fin 1 => f (x + k) - f x) (fun _ => f (x + k) - f x) < e * e) in h1.
    rewrite dot_fin1 in h1.
    change (Rabs (f x - f (x + k)) < e).
    refine (lt_of_mult_self_lt _ _ (Rabs_pos _) (Rlt_le_incl _ _ pe) _).
    rewrite Rabs_square. refine (transport (fun r => r < e * e) _ h1). ring_paths.
  Qed.

  Lemma continuous_vec_permute {n : nat} (e : Fin n <~> Fin n)
    : IsContinuous (fun x : Fin n -> R => fun i => x (e i)).
  Proof.
    apply (continuous_of_continuous_at sup_dist). intro x.
    apply (snd (continuous_at_metric_iff sup_dist sup_dist _ x)).
    intros r pr. refine (tr (r; (pr, fun y hy => _))).
    refine (Rle_lt_trans _ _ _ (sup_dist_le _ _ (sup_dist x y) (sup_dist_nonneg x y) _) hy).
    intro i. exact (coord_le_sup_dist x y (e i)).
  Qed.

  (** Partials [D y j] along every place at every point, continuous in
      [y], make [f] continuous. *)
  Lemma iscontinuous_of_partials `{ExcludedMiddle} {n : nat} (f : (Fin n -> R) -> R)
    (D : fvec (R := R) n -> fvec (R := R) n) (hD : forall y j, rpartial f y j (D y j))
    (hc : forall y, continuous_at_vec D y)
    : IsContinuous f.
  Proof.
    apply iscontinuous_of_continuous_at_vec. intro x.
    exact (deriv_continuous (fun y (_ : Fin 1) => f y) x _
             (continuous_partials_deriv (fun y (_ : Fin 1) => f y) x (fun y _ j => D y j) 1 Rlt_0_1
                (fun k _ _ j => hD (x + k) j) (fun _ => hc x))).
  Qed.

End Continuity.

(** The identity map is continuous at every point. *)
Example continuous_vec_permute_id `{Funext} (n : nat)
  : IsContinuous (fun x : Fin n -> R => fun i => x (equiv_idmap (Fin n) i))
  := continuous_vec_permute (equiv_idmap (Fin n)).
