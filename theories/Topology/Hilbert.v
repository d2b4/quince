(** Hilbert spaces, and [R]ⁿ as one. A Hilbert space is a real inner
    product space ([IsInnerProduct]) whose induced metric is complete
    ([IsComplete]). Section 9's vectors [fvec n] over the reals, with
    section 11's dot product, form one: the dot product is an inner
    product (section 11's [isinnerproduct_dot]) whose norm is section
    11's Euclidean norm; a coordinate is
    bounded by the norm, [|v i| ≤ ‖v‖], and the norm by the sum of the
    coordinates' absolute values; so the coordinates of a Cauchy
    sequence are Cauchy in [R], their limits form a vector, and the
    sequence tends to it.

    Re-proved from FormalML ProbTheory/RealVectorHilbert
    ([Rvector_PreHilbert], [Rvector_lim_complete], [Rvector_Hilbert];
    the module names no author; IBM's FormalML project).
    Changes: re-proved over Quince's [fvec], [dot], metrics and
    sequences in place of Coquelicot's vectors, uniform spaces and
    filters; the limit is taken coordinatewise from a Cauchy sequence
    rather than from a Cauchy filter; the vector arithmetic the
    upstream module proves comes from sections 9 and 11; the Hilbert
    space is a class over [IsInnerProduct] and [IsComplete] rather than
    a Coquelicot structure.

    Contents:
    1. Hilbert spaces
    2. The dot product
    3. Coordinates and the norm
    4. [R]ⁿ is complete

    Layer: Topology.

    Provenance: FormalML; module ProbTheory/RealVectorHilbert
    (`Rvector_PreHilbert`, `Rvector_lim_complete`, `Rvector_Hilbert`, lines
    1-1086 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 1724
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import FinSets Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm InnerProduct.
From Quince.Analysis Require Import Sqrt.
From Quince.Topology Require Import Space Filter FilterConstructions Metric MetricLimit RealMetric
  CompleteMetric InnerNorm.

Local Open Scope hierarchy_scope.

(** * 1. Hilbert spaces *)

Class IsHilbert `{lem : ExcludedMiddle} `{ua : Univalence}
    (V : Type) `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) := {
  hilbert_inner :: IsInnerProduct V ip ;
  hilbert_complete :: IsComplete (inner_dist ip) }.

Section Rn.

  Context {n : nat}.

  (** * 2. The dot product *)

  #[local] Existing Instance isinnerproduct_dot.

  Example inner_norm_dot `{lem : ExcludedMiddle} `{ua : Univalence} (v : fvec n)
    : inner_norm dot v = norm sqrt v := idpath.

  (** * 3. Coordinates and the norm *)

  Lemma norm_fbasis_dot `{lem : ExcludedMiddle} `{ua : Univalence} (i : Fin n)
    : inner_norm dot (fbasis n i) = 1.
  Proof. exact (norm_fbasis sqrt sqrt_pos sqrt_sqrt i). Qed.

  Lemma coord_le_norm `{lem : ExcludedMiddle} `{ua : Univalence} (v : fvec n) (i : Fin n)
    : Rabs (v i) ≤ inner_norm dot v.
  Proof.
    refine (Rle_rewrite_l (ap Rabs (dot_fbasis_r v i))
              (Rle_trans _ _ _ (inner_abs_le_norm dot v (fbasis n i)) _)).
    refine (Rle_rewrite_l (ap (mult _) (norm_fbasis_dot i))^ (Rle_rewrite_r _ (Rle_refl _))).
    cring_paths.
  Qed.

  Lemma norm_le_sum_coord `{lem : ExcludedMiddle} `{ua : Univalence} (v : fvec n)
    : inner_norm dot v ≤ sum_fin n (fun i => Rabs (v i)).
  Proof.
    refine (Rle_rewrite_l (ap (inner_norm dot) (fvec_decompose n v))^
              (Rle_trans _ _ _ (inner_norm_sum_fin dot n _) (Rle_rewrite_r _ (Rle_refl _)))).
    refine (sum_fin_ext n _ _ (fun i => inner_norm_scalar dot (v i) (fbasis n i) @ _)).
    refine (ap (mult _) (norm_fbasis_dot i) @ _). cring_paths.
  Qed.

  (** * 4. [R]ⁿ is complete *)

  Lemma iscauchy_coord `{lem : ExcludedMiddle} `{ua : Univalence}
    (u : nat -> fvec n) (c : IsCauchy (inner_dist dot) u) (i : Fin n)
    : IsCauchy Rdist (fun m => u m i).
  Proof.
    intros e p. pose proof (c e p) as h. strip_truncations. destruct h as [N h].
    exact (tr (N; fun k m hk hm => Rle_lt_trans _ _ _ (coord_le_norm (u k - u m) i) (h k m hk hm))).
  Qed.

  Global Instance iscomplete_dot `{lem : ExcludedMiddle} `{ua : Univalence} : IsComplete (inner_dist (dot (n := n))).
  Proof.
    intros u c.
    pose (l := fun i => lim_complete Rdist (fun m => u m i) (iscauchy_coord u c i)).
    refine (tr ((fun i => (l i).1); _)).
    apply (snd (is_lim_sequence_metric_iff (inner_dist dot) u _)). intros e p.
    pose (e' := e / INR (S n)).
    assert (pe' : 0 < e') by exact (Rdiv_pos e _ p (INR_S_pos n)).
    pose proof (filter_meet_fin eventually n
                  (fun i m => ball Rdist (l i).1 e' (u m i))
                  (fun i => fst (is_lim_sequence_metric_iff Rdist _ _) (l i).2 e' pe')) as h.
    strip_truncations. destruct h as [N h]. refine (tr (N; fun m hm => _)).
    refine (Rle_lt_trans _ _ _ (norm_le_sum_coord _) _).
    refine (Rle_lt_trans _ _ _ (sum_fin_le n _ (fun _ => e')
                                  (fun i => Rlt_le_incl _ _ (meet_fin_proj n _ m (h m hm) i))) _).
    refine (Rlt_rewrite_l (sum_fin_const e' n @ ap (fun w => w * e') (INR_of_nat n)^)^ _).
    assert (q : INR n * e' = e - e').
    { unfold e'. pose proof (INR_S_pos n) as s. change (INR (S n)) with (1 + INR n) in *.
      cfield_lra. }
    refine (Rlt_rewrite_l q^ (Rlt_rewrite_r (_ : e - e' + e' = e)
              (Rlt_rewrite_l (Rplus_0_r _) (Rplus_lt_compat_l _ _ _ pe')))).
    cring_paths.
  Qed.

  Global Instance ishilbert_dot `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsHilbert (fvec (R := R) n) dot := {}.

End Rn.

Example ishilbert_plane `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsHilbert (fvec (R := R) 2) dot := _.

