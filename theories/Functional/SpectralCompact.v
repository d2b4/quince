(** The spectral theorem for a compact self-adjoint operator [T] on a
    real inner product space: there are orthogonal eigenvectors [e_k]
    with eigenvalues [λ_k], unit vectors where [λ_k ≠ 0], with [|λ_k|]
    decreasing to [0], such that
    [T f = Σ_k λ_k ⟨f, e_k⟩ e_k] for every [f], the series converging in
    norm ([spectral_compact_selfadjoint]).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), 10.106(b), p. 329: [T f = Σ_{k∈Ω} α_k ⟨f, e_k⟩ e_k]
    over a countable orthonormal family with nonzero real [α_k], for [T]
    on a real or complex Hilbert space. Here the space is real and need
    not be complete; the family is a sequence, padded with [e_k = 0],
    [λ_k = 0] when [T] has finite rank, and ordered by decreasing [|λ_k|].
    Axler derives (b) from (a), an orthonormal basis of [V] of
    eigenvectors, built from an orthonormal basis of each null space
    [null(T − α I)]; (a) is not proved here. The proof here applies
    Axler's 10.99 to each deflation [D_n] of [SpectralSequence]:
    [D_n f = T f − Σ_{j<n} λ_j ⟨f, e_j⟩ e_j] has norm at most
    [|λ_n| ‖f‖], and [λ_n → 0] because otherwise the unit vectors [e_n]
    would have images [λ_n e_n] at distance at least [inf |λ_n|] from
    each other, against compactness ([eigen_tends_zero]). The choices
    are dependent choice at [nat * V] (in 10.99) and at the states
    [(V → V) × (V × R)] of the construction.

    Contents:
    1. The eigenvalues tend to [0]
    2. Convergence of the partial sums
    3. The theorem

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
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Hierarchy Require Import DependentChoice.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import FilterLimit.
From Quince.Topology Require Import FilterConstructions.
From Quince.Topology Require Import MetricLimit.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Sequences.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import CompactOperator.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import FredholmSeparated.
From Quince.Functional Require Import SpectralDeflation.
From Quince.Functional Require Import SpectralSequence.

Local Open Scope hierarchy_scope.

Section Spectral.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Local Notation nrm := (inner_norm ip).

  #[local] Instance open_spectral_V : Open V := open_metric (norm_dist (inner_norm ip)).

  (** * 1. The eigenvalues tend to [0] *)

  Section Tends.

    Context (T : V -> V) (cT : IsCompactOperator nrm nrm T) (e : nat -> V) (lam : nat -> R)
      (sys : IsEigenSystem ip T e lam).

    Lemma eigen_decrease_le (m n : nat) (h : (m <= n)%nat) : Rabs (lam n) ≤ Rabs (lam m).
    Proof.
      induction h as [| n h IH]; [exact (Rle_refl _) |].
      exact (Rle_trans _ _ _ (snd sys n) IH).
    Qed.

    (** If [|λ_n| ≥ ε] for all [n], the [e_n] are unit vectors and
        [‖T e_j − T e_k‖ ≥ |λ_j| ≥ ε], against compactness. *)
    Lemma eigen_tends_zero (eps : R) (he : 0 < eps)
      : merely {N : nat & forall n, (N <= n)%nat -> Rabs (lam n) < eps}.
    Proof.
      destruct (LEM (merely {N : nat & Rabs (lam N) < eps}) _) as [y | no].
      - refine (Trunc_functor (-1) _ y). intros [N hN].
        exact (N; fun n h => Rle_lt_trans _ _ _ (eigen_decrease_le N n h) hN).
      - assert (big : forall N, eps ≤ Rabs (lam N)).
        { intro N.
          destruct (ordered_field_trichotomy (Rabs (lam N)) eps) as [[l | p] | g].
          - elim (no (tr (N; l))).
          - rewrite p. exact (Rle_refl _).
          - exact (Rlt_le_incl _ _ g). }
        assert (unit : forall N, nrm (e N) = 1).
        { intro N. apply (snd (fst (fst sys)) N). intro z.
          pose proof (big N) as b. rewrite z, Rabs_R0 in b. linarith. }
        refine (Empty_rec (compact_not_separated ip T cT e 1
                             (fun k => Rle_rewrite_l (unit k)^ (Rle_refl _)) eps he
                             (fun j k l => _))).
        rewrite !(fst (fst (fst (fst sys)))).
        refine (Rle_trans _ _ _ (big j)
                  (norm_ge_orthogonal_unit ip (lam j) (e j) _ (unit j) _)).
        rewrite (inner_neg_r ip), (inner_scalar_r ip),
          (snd (fst (fst (fst sys))) j k
             (fun p => lt_irrefl _ (transport (fun i => (i < k)%nat) p l))).
        cring_paths.
    Qed.

    Lemma eigen_cv_zero : Un_cv lam 0.
    Proof.
      intros eps he. refine (Trunc_functor (-1) _ (eigen_tends_zero eps he)). intros [N hN].
      exact (N; fun n h => Rlt_rewrite_l (Rdist_0_r _)^ (hN n h)).
    Qed.

  End Tends.

  (** * 2. Convergence of the partial sums *)

  Section Converge.

    Context (T : V -> V) (D : nat -> V -> V) (e : nat -> V) (lam : nat -> R)
      (hD0 : D 0%nat = T) (stage : forall n, IsSpectralStage ip (D n))
      (top : forall n, IsTopEigen ip (D n) (e n) (lam n))
      (next : forall n, D (S n) = deflate ip (D n) (e n) (lam n)).

    (** [‖T f − Σ_{j<n} λ_j ⟨f, e_j⟩ e_j‖ = ‖D_n f‖ ≤ |λ_n| ‖f‖ → 0]. *)
    Lemma partial_converges (f : V) : is_lim (eigen_partial ip e lam f) eventually (T f).
    Proof.
      pose proof (isnormed_inner ip).
      pose proof (stage_eigen_system ip T D e lam hD0 stage top next) as sys.
      pose proof (transport (fun M => IsCompactOperator nrm nrm M) hD0
                    (snd (fst (stage 0%nat)))) as cT.
      apply (snd (is_lim_sequence_metric_iff (norm_dist nrm) _ _)). intros eps he.
      assert (hf : 0 < nrm f + 1) by (pose proof (inner_norm_nonneg ip f); linarith).
      assert (he' : 0 < eps / (nrm f + 1)) by positivity.
      refine (Trunc_functor (-1) _ (eigen_tends_zero T cT e lam sys _ he')). intros [N hN].
      refine (N; fun n h => _). unfold norm_dist.
      rewrite <- (stage_remainder ip T D e lam hD0 next f n).
      pose proof (snd (top n) f) as b. pose proof (hN n h) as l.
      pose proof (inner_norm_nonneg ip f) as nf.
      pose proof (Rmult_le_compat_r (nrm f) _ _ nf (Rlt_le_incl _ _ l)) as m.
      assert (q : eps / (nrm f + 1) * nrm f + eps / (nrm f + 1) = eps)
        by (cfield_paths; positivity).
      linarith.
    Qed.

  End Converge.

  (** * 3. The theorem *)

  (** Axler's 10.106(b), with the eigenvalues in decreasing absolute
      value and tending to [0]. *)
  Theorem spectral_compact_selfadjoint `{HasDependentChoice (nat * V)}
      `{HasDependentChoice ((V -> V) * (V * R))} (T : V -> V) `{!IsModuleHom (R := R) T}
      (cT : IsCompactOperator nrm nrm T) (sT : IsSelfAdjoint ip T)
    : merely {e : nat -> V & {lam : nat -> R &
        (IsEigenSystem ip T e lam * Un_cv lam 0
         * forall f, is_lim (eigen_partial ip e lam f) eventually (T f))%type}}.
  Proof.
    refine (Trunc_functor (-1) _ (stage_sequence_exists ip T ((_, cT), sT))).
    intros [D [e [lam [[[hD0 stage] top] next]]]].
    pose proof (stage_eigen_system ip T D e lam hD0 stage top next) as sys.
    exact (e; (lam; ((sys, eigen_cv_zero T cT e lam sys),
                     partial_converges T D e lam hD0 stage top next))).
  Qed.

End Spectral.
