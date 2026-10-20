(** Hilbert spaces, and [R]ⁿ as one. A Hilbert space is a real inner
    product space ([IsInnerProduct]) whose induced metric is complete
    ([IsComplete]). Section 9's vectors [fvec n] over the reals, with
    section 11's dot product, form one: the dot product is an inner
    product whose norm is section 11's Euclidean norm; a coordinate is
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
    Dependencies: Space, Filter, FilterConstructions, FilterLimit,
    Metric, MetricLimit, RealMetric, CompleteMetric, InnerProduct,
    InnerNorm; Analysis Sqrt, VectorBounds; LinearAlgebra DotProduct,
    EuclideanNorm; Algebra Module, FreeModule; Combinatorics ListSum, FiniteSumRing;
    Reals Axioms, Ring, Order, Inequalities, Abs, Dist; Hierarchy
    Operations, Notations, Orders, HPropLattice, Subsets; HoTT Basics,
    Types, Truncations, Spaces.Finite.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sqrt VectorBounds.
From Quince.Topology Require Import Space Filter FilterConstructions FilterLimit Metric
  MetricLimit RealMetric CompleteMetric InnerProduct InnerNorm.

Local Open Scope hierarchy_scope.

(** * 1. Hilbert spaces *)

Class IsHilbert (V : Type) `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) := {
  hilbert_inner :: IsInnerProduct V ip ;
  hilbert_complete :: IsComplete (inner_dist ip) }.

Section Rn.

  Context `{Funext} {n : nat}.

  (** * 2. The dot product *)

  Definition isinnerproduct_dot : IsInnerProduct (fvec (R := R) n) dot
    := Build_IsInnerProduct _ _ _ _ _ _ (isleftmodule_fvec n) dot_comm dot_plus_l dot_scalar_l
         dot_self_nonneg dot_self_zero.

  #[local] Existing Instance isinnerproduct_dot.

  Example inner_norm_dot (v : fvec n) : inner_norm dot v = norm sqrt v := idpath.

  (** * 3. Coordinates and the norm *)

  Lemma norm_fbasis_dot (i : Fin n) : inner_norm dot (fbasis n i) = 1.
  Proof. exact (norm_fbasis sqrt sqrt_pos sqrt_sqrt i). Qed.

  Lemma coord_le_norm (v : fvec n) (i : Fin n) : Rabs (v i) ≤ inner_norm dot v.
  Proof.
    refine (Rle_rewrite_l (ap Rabs (dot_fbasis_r v i))
              (Rle_trans _ _ _ (inner_abs_le_norm dot v (fbasis n i)) _)).
    refine (Rle_rewrite_l (ap (mult _) (norm_fbasis_dot i))^ (Rle_rewrite_r _ (Rle_refl _))).
    ring_paths.
  Qed.

  Lemma norm_le_sum_coord (v : fvec n) : inner_norm dot v ≤ sum_fin n (fun i => Rabs (v i)).
  Proof.
    refine (Rle_rewrite_l (ap (inner_norm dot) (fvec_decompose n v))^
              (Rle_trans _ _ _ (inner_norm_sum_fin dot n _) (Rle_rewrite_r _ (Rle_refl _)))).
    refine (sum_fin_ext n _ _ (fun i => inner_norm_scalar dot (v i) (fbasis n i) @ _)).
    refine (ap (mult _) (norm_fbasis_dot i) @ _). ring_paths.
  Qed.

  (** * 4. [R]ⁿ is complete *)

  Lemma sum_fin_const_R (k : nat) (c : R) : sum_fin k (fun _ => c) = INR k * c.
  Proof.
    induction k as [| k IH].
    - change (0 = 0 * c :> R). ring_paths.
    - refine (ap (fun w => w + c) IH @ _). change (INR k * c + c = (1 + INR k) * c). ring_paths.
  Qed.

  Lemma iscauchy_coord (u : nat -> fvec n) (c : IsCauchy (inner_dist dot) u) (i : Fin n)
    : IsCauchy Rdist (fun m => u m i).
  Proof.
    intros e p. pose proof (c e p) as h. strip_truncations. destruct h as [N h].
    exact (tr (N; fun k m hk hm => Rle_lt_trans _ _ _ (coord_le_norm (u k - u m) i) (h k m hk hm))).
  Qed.

  Global Instance iscomplete_dot : IsComplete (inner_dist (dot (n := n))).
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
    refine (Rlt_rewrite_l (sum_fin_const_R n e')^ _).
    assert (q : INR n * e' = e - e').
    { unfold e'. pose proof (INR_S_pos n) as s. change (INR (S n)) with (1 + INR n) in *.
      field_lra. }
    refine (Rlt_rewrite_l q^ (Rlt_rewrite_r (_ : e - e' + e' = e)
              (Rlt_rewrite_l (Rplus_0_r _) (Rplus_lt_compat_l _ _ _ pe')))).
    ring_paths.
  Qed.

  Global Instance ishilbert_dot : IsHilbert (fvec (R := R) n) dot := {}.

End Rn.

Example ishilbert_plane `{Funext} : IsHilbert (fvec (R := R) 2) dot := _.
