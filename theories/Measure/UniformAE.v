(** Uniform convergence almost everywhere. [uₙ → l] uniformly almost
    everywhere when for each [ε > 0] there is an [N] past which, for each
    [n], [|uₙ - l| < ε] off a null set. It gives convergence almost
    everywhere, off the union of countably many null sets. When the
    partial sums of [aₙ²] converge uniformly almost everywhere, the
    terms [aₙ²] tend to [0] uniformly almost everywhere, each the
    difference of two partial sums; for non-negative [aₙ] this makes
    [aₙ ≤ 1] almost everywhere from some [N] on. Examples: the index of
    a constant sequence.

    Re-proved from FormalML QLearn/uniform_converge
    ([is_lim_seq'_uniform_almost], [is_lim_seq'_uniform_is_lim_almost],
    [uniform_converge_sq], [uniform_converge_sum_sq],
    [uniform_converge_sum_sq_le_1]; lines 1-296 read; the module names
    no author; IBM's FormalML project).
    Changes: over any measure rather than a probability space; the index
    [N] given, not merely shown to exist, since [ae] carries its null
    set and is no proposition; the limit of the partial sums any
    function, not [Lim_seq]; distances by [Rdist].

    Contents:
    1. Uniform convergence almost everywhere
    2. Series of squares
    3. Examples

    Layer: Measure.

    Provenance: FormalML; module QLearn/uniform_converge
    (`is_lim_seq'_uniform_almost`, `is_lim_seq'_uniform_is_lim_almost`,
    `uniform_converge_sq`, `uniform_converge_sum_sq`,
    `uniform_converge_sum_sq_le_1`, lines 1-296 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 424 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal Measure AlmostEverywhere AELimit.

Local Open Scope hierarchy_scope.

Section UniformAE.

  (** * 1. Uniform convergence almost everywhere *)

  Definition uniform_ae_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (u : nat -> X -> R) (l : X -> R) : Type
    := forall eps : R, 0 < eps
       -> {N : nat & forall n : nat, (N <= n)%nat -> ae mu (fun x => Rdist (u n x) (l x) < eps)}.

  Lemma uniform_ae_cv_const `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (l : X -> R) : uniform_ae_cv mu (fun _ => l) l.
  Proof.
    intros eps he. exists 0%nat. intros n _.
    exact (ae_of_all mu _ (fun x => transport (fun r => r < eps) (Rdist_eq _)^ he)).
  Defined. (* data: the index, which uniform_ae_cv_const_index reduces *)

  (** Off the null sets for [ε = 1/(k+1)] and every [n], the sequence converges. *)
  Lemma uniform_ae_cv_ae `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (u : nat -> X -> R) (l : X -> R) (h : uniform_ae_cv mu u l)
    : ae mu (fun x => Un_cv (fun n => u n x) (l x)).
  Proof.
    pose (N k := (h (/ INR (S k)) (Rinv_pos _ (INR_S_pos k))).1).
    assert (a : forall k, ae mu (fun x => forall n, (N k <= n)%nat -> Rdist (u n x) (l x) < / INR (S k))).
    { intros k. refine (ae_countable mu (fun n x => (N k <= n)%nat -> _) (fun n => _)).
      destruct (dec (N k <= n)%nat) as [hn | hn].
      - exact (ae_mono mu _ _ (fun x v _ => v) ((h _ _).2 n hn)).
      - exact (ae_of_all mu _ (fun x hn' => Empty_rec (hn hn'))). }
    refine (ae_mono mu _ _ (fun x hx eps he => _) (ae_countable mu _ a)).
    refine (Trunc_functor (-1) _ (archimedes_inv eps he)). intros [k hk].
    exists (N k). intros n hn. exact (Rle_lt_trans _ _ _ (Rlt_le_incl _ _ (hx k n hn)) hk).
  Qed.

  (** * 2. Series of squares *)

  (** [aₙ²] is the distance between the partial sums to [n + 1] and to [n]. *)
  Lemma uniform_ae_cv_square `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (a : nat -> X -> R) (L : X -> R)
    (h : uniform_ae_cv mu (fun n x => sum_range (fun k => a k x * a k x) n) L)
    : uniform_ae_cv mu (fun n x => a n x * a n x) (fun _ => 0).
  Proof.
    intros eps he. destruct (h (eps / 2) ltac:(linarith)) as [N hN]. exists N. intros n hn.
    refine (ae_mono mu _ _ (fun x v => _) (ae_and mu _ _ (hN n hn) (hN (S n) (leq_succ_r hn)))).
    destruct v as [v1 v2]. set (s := sum_range (fun k => a k x * a k x)) in *.
    pose proof (Rdist_tri (s (S n)) (s n) (L x)) as t. pose proof (Rdist_sym (L x) (s n)) as r.
    assert (e : Rdist (s (S n)) (s n) = Rdist (a n x * a n x) 0).
    { unfold Rdist. apply ap. change (s n + a n x * a n x - s n = a n x * a n x - 0). cring_paths. }
    cbn beta in v1, v2 |- *. rewrite r, e in t. linarith.
  Qed.

  (** A non-negative [a] with [a² < 1] is at most [1]. *)
  Lemma uniform_ae_square_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (a : nat -> X -> R) (a0 : forall n, ae mu (fun x => 0 ≤ a n x))
    (h : uniform_ae_cv mu (fun n x => a n x * a n x) (fun _ => 0))
    : {N : nat & forall n, (N <= n)%nat -> ae mu (fun x => a n x ≤ 1)}.
  Proof.
    destruct (h 1 Rlt_0_1) as [N hN]. exists N. intros n hn.
    refine (ae_mono mu _ _ (fun x v => _) (ae_and mu _ _ (a0 n) (hN n hn))).
    destruct v as [p q]. cbn in p, q. rewrite Rdist_0_r, (Rabs_pos_eq _ (Rle_0_sqr _)) in q.
    destruct (Rle_lt_dec (a n x) 1) as [l | l]; [exact l |].
    pose proof (Rmult_le_pos (a n x - 1) (a n x) ltac:(linarith) p) as m.
    assert (e : (a n x - 1) * a n x = a n x * a n x - a n x) by cring_paths.
    rewrite e in m. linarith.
  Qed.

  Lemma uniform_ae_sum_square_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (a : nat -> X -> R) (a0 : forall n, ae mu (fun x => 0 ≤ a n x))
    (L : X -> R) (h : uniform_ae_cv mu (fun n x => sum_range (fun k => a k x * a k x) n) L)
    : {N : nat & forall n, (N <= n)%nat -> ae mu (fun x => a n x ≤ 1)}.
  Proof. exact (uniform_ae_square_le_one mu a a0 (uniform_ae_cv_square mu a L h)). Qed.

  (** * 3. Examples *)

  (** A constant sequence converges from the index [0] on. *)
  Example uniform_ae_cv_const_index `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (l : X -> R) : (uniform_ae_cv_const mu l 1 Rlt_0_1).1 = 0%nat.
  Proof. reflexivity. Qed.
End UniformAE.
