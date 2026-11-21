(** A compact map sends no bounded sequence to one whose terms stay a
    fixed distance apart ([compact_not_separated]). With the
    orthogonality estimate [‖α f + b‖ ≥ |α|] for a unit [f] orthogonal
    to [b] ([norm_ge_orthogonal_unit]), this is the contradiction that
    ends both directions of the Fredholm alternative
    ([FredholmSurjective], [FredholmInjective]).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), the proof of 10.85, p. 319: the estimate
    [‖T f_j − T f_k‖ ≥ ‖α f_j‖ = |α|] and the remark that
    [T f_1, T f_2, …] then has no convergent subsequence. The space is
    a real inner product space, not assumed complete.

    Contents:
    1. Separated images
    2. The orthogonality estimate and unit vectors

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import OrderedRing.
From Quince.Hierarchy Require Import OrderedSquares.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import CompleteMetric.
From Quince.Topology Require Import InnerNorm.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import CompactOperator.

Local Open Scope hierarchy_scope.

Section Separated.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  (** * 1. Separated images *)

  (** The images of a bounded sequence under a compact map cannot stay
      [δ] apart: a convergent subsequence of them is Cauchy. *)
  Theorem compact_not_separated (T : V -> V)
      (cT : IsCompactOperator (inner_norm ip) (inner_norm ip) T) (f : nat -> V) (M : R)
      (hM : forall k, inner_norm ip (f k) ≤ M) (d : R) (hd : 0 < d)
      (sep : forall j k, (j < k)%nat -> d ≤ inner_norm ip (T (f j) - T (f k)))
    : Empty.
  Proof.
    pose proof (cT f (tr (M; hM))) as s. strip_truncations. destruct s as [phi [hphi [l hl]]].
    pose proof (cauchy_of_lim (norm_dist (inner_norm ip)) _ _ hl d hd) as c.
    strip_truncations. destruct c as [N c].
    pose proof (c N (S N) (leq_refl N) (leq_succ_r (leq_refl N))) as h.
    pose proof (sep _ _ (hphi N)) as h'. unfold norm_dist in h. linarith.
  Qed.

  (** * 2. The orthogonality estimate and unit vectors *)

  (** For a unit [f] orthogonal to [b], [‖α f + b‖ ≥ |α|]. *)
  Lemma norm_ge_orthogonal_unit (a : R) (f b : V) (hf : inner_norm ip f = 1) (hb : ip f b = 0)
    : Rabs a ≤ inner_norm ip (scalar a f + b).
  Proof.
    apply le_of_square_le; [exact (inner_norm_nonneg ip _) |].
    rewrite (inner_norm_square ip), (inner_plus_l ip), !(inner_plus_r ip), !(inner_scalar_l ip),
      !(inner_scalar_r ip), (inner_sym ip b f), hb, <- (inner_norm_square ip f), hf.
    pose proof (inner_self_nonneg ip b).
    refine (Rle_rewrite_l (Rabs_square a)^ _). linarith.
  Qed.

  (** A vector of positive norm, scaled to norm [1]. *)
  Lemma inner_norm_pos (q : V) (hq : q <> 0) : 0 < inner_norm ip q.
  Proof.
    destruct (ordered_field_trichotomy 0 (inner_norm ip q)) as [[l | e] | l]; [exact l | |].
    - elim (hq (inner_norm_zero_eq ip q e^)).
    - elim (Rlt_not_le _ _ l (inner_norm_nonneg ip q)).
  Qed.

  Lemma inner_norm_normalise (q : V) (hq : 0 < inner_norm ip q)
    : inner_norm ip (scalar (/ inner_norm ip q) q) = 1.
  Proof.
    rewrite (inner_norm_scalar ip), (Rabs_right _ (Rlt_le_incl _ _ (Rinv_pos _ hq))).
    cfield_paths. positivity.
  Qed.

End Separated.
