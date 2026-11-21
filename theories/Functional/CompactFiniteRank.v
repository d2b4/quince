(** Bounded maps of finite rank are compact: over the reals, a map
    [T v = Σ_j f_j(v) w_j] with [|f_j(v)| ≤ c ‖v‖] is compact
    ([iscompact_finite_rank]), and so is a bounded map into an inner
    product space that equals its expansion [Σ_j ⟨T v, e_j⟩ e_j] over
    finitely many unit vectors ([iscompact_unit_expansion]).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), 10.67 and its proof, p. 312: the coefficients are
    bounded, the Bolzano–Weierstrass theorem on [Rᵐ]
    ([BolzanoWeierstrass.bolzano_weierstrass_fvec]) gives a subsequence
    along which each converges, and the sum converges with them. Axler
    takes the range finite-dimensional and an orthonormal basis
    [e_1, …, e_m] of it from Gram–Schmidt; here the expansion of [T v]
    over unit vectors is the hypothesis, since the proof uses only that
    and Cauchy–Schwarz. Axler's [T] acts on one Hilbert space; here its
    domain is any real normed space. The scalars are the reals.

    Contents:
    1. Limits of finite sums
    2. Maps of finite rank
    3. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import Filter.
From Quince.Topology Require Import FilterLimit.
From Quince.Topology Require Import FilterConstructions.
From Quince.Topology Require Import MetricLimit.
From Quince.Topology Require Import LinearFunctional.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import BolzanoWeierstrass.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BoundedLinear.
From Quince.Functional Require Import CompactOperator.

Local Open Scope hierarchy_scope.

Section FiniteRank.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    (nE : E -> R) (nF : F -> R) `{!IsNormed E nE} `{!IsNormed F nF}.

  #[local] Instance open_finrank_F : Open F := open_metric (norm_dist nF).

  (** * 1. Limits of finite sums *)

  Lemma is_lim_sum_fin (m : nat) (a : Fin m -> nat -> F) (b : Fin m -> F)
      (h : forall j, is_lim (a j) eventually (b j))
    : is_lim (fun k => sum_fin m (fun j => a j k)) eventually (sum_fin m b).
  Proof.
    induction m as [| m IH].
    - exact (is_lim_const eventually (IsPreFilter0 := filter_prefilter) 0).
    - exact (is_lim_norm_plus Rabs nF _ _ _ _
               (IH (fun j => a (inl j)) (fun j => b (inl j)) (fun j => h (inl j))) (h (inr tt))).
  Qed.

  (** Convergent coefficients of a fixed vector give a convergent
      sequence. *)
  Lemma is_lim_scalar_coeff (a : nat -> R) (l : R) (w : F) (h : Un_cv a l)
    : is_lim (fun k => scalar (a k) w) eventually (scalar l w).
  Proof.
    apply (snd (is_lim_sequence_metric_iff (norm_dist nF) _ _)). intros e he.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nF) w) as h0.
    assert (hw : 0 < nF w + 1) by linarith.
    refine (Trunc_functor (-1) _ (h _ (Rdiv_pos _ _ he hw))). intros [N hN].
    refine (N; fun n hn => _).
    assert (d : norm_dist nF (scalar l w) (scalar (a n) w) = nF w * Rdist (a n) l).
    { unfold norm_dist. rewrite <- (scalar_neg_l (a n)), <- (scalar_plus_l l).
      rewrite (normed_scalar (abs := Rabs)), (Rdist_sym (a n) l). exact (Rmult_comm _ _). }
    rewrite d. exact (mult_lt_of_lt_div (nF w) e _ h0 he (hN n hn)).
  Qed.

  (** * 2. Maps of finite rank *)

  (** Axler's proof of 10.67, with the coefficients [f_j] bounded by
      [c ‖v‖]. *)
  Theorem iscompact_finite_rank (T : E -> F) (m : nat) (f : Fin m -> E -> R) (w : Fin m -> F)
      (c : R) (hc : 0 ≤ c) (hf : forall j v, Rabs (f j v) ≤ c * nE v)
      (hT : forall v, T v = sum_fin m (fun j => scalar (f j v) (w j)))
    : IsCompactOperator nE nF T.
  Proof.
    intros u hu. strip_truncations. destruct hu as [M hM].
    destruct (bolzano_weierstrass_fvec m (fun k j => f j (u k)) (c * M)
                (fun k j => Rle_trans _ _ _ (hf j (u k)) (Rmult_le_compat_l _ _ _ hc (hM k))))
      as [phi [hphi [l hl]]].
    refine (tr (phi; (hphi, (sum_fin m (fun j => scalar (l j) (w j)); _)))).
    refine (transport (fun g => is_lim g eventually _)
              (path_forall _ _ (fun k => (hT (u (phi k)))^)) _).
    exact (is_lim_sum_fin m (fun j k => scalar (f j (u (phi k))) (w j)) _
             (fun j => is_lim_scalar_coeff _ (l j) (w j) (hl j))).
  Qed.

End FiniteRank.

Section UnitExpansion.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {E V : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus V, Zero V, Neg V, Scalar R V}
    (nE : E -> R) `{!IsNormed E nE} (ip : V -> V -> R) `{!IsInnerProduct V ip}.

  (** Axler's 10.67: the coefficients [⟨T v, e_j⟩] are bounded by
      Cauchy–Schwarz. *)
  Theorem iscompact_unit_expansion (T : E -> V)
      `{!IsBoundedLinear (K := R) nE (inner_norm ip) T} (m : nat) (e : Fin m -> V)
      (he : forall j, inner_norm ip (e j) = 1)
      (hT : forall v, T v = sum_fin m (fun j => scalar (ip (T v) (e j)) (e j)))
    : IsCompactOperator nE (inner_norm ip) T.
  Proof.
    intros u hu. pose proof (bounded_const nE (inner_norm ip) T) as b.
    strip_truncations. destruct b as [c [hc hb]].
    refine (iscompact_finite_rank nE (inner_norm ip) T m (fun j v => ip (T v) (e j)) e c hc (fun j v => _) hT u (tr hu)).
    refine (Rle_trans _ _ _ (inner_abs_le_norm ip _ _) (Rle_rewrite_l _ (hb v))).
    rewrite he. cring_paths.
  Qed.

End UnitExpansion.

(** * 3. Examples *)

(** The identity of [R] has rank one, so it is compact: Bolzano and
    Weierstrass. *)
Example iscompact_id_R `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsCompactOperator Rabs Rabs (idmap : R -> R).
Proof.
  refine (iscompact_finite_rank Rabs Rabs idmap 1 (fun _ v => v) (fun _ => 1) 1 Rle_0_1
            (fun _ v => Rle_rewrite_r _ (Rle_refl (Rabs v))) (fun v => _)).
  - exact (Rmult_1_l _)^.
  - cbn. unfold scalar, scalar_self. cring_paths.
Qed.
