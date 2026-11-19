(** Sequential weak compactness in a separable Hilbert space: a bounded
    sequence has a weakly convergent subsequence. The diagonal
    extraction of [Analysis/DiagonalSubsequence], applied to
    [⟨e k, u n⟩ / (‖e k‖ + 1)], bounded by [M], gives an increasing
    index along which [⟨e k, u n⟩] converges for every term [e k] of a
    dense sequence. Along it [⟨z, u n⟩] is Cauchy for every [z], by density
    and the bound [‖u n‖ ≤ M]; the limit [z ↦ lim ⟨z, u n⟩] is linear and
    bounded by [M ‖z‖], so Riesz's theorem represents it by a vector
    [x], and [x] is the weak limit.

    Original, following T. Schmidt, "Calculus of Variations", lecture
    notes, Universität Hamburg, version of 2020-03-09, section 2.3,
    p. 30: the theorem "sequential weak compactness", stated there for
    a reflexive Banach space without proof, with the remark that the
    proof takes a countable dense subset and a diagonal sequence. Here
    the space is a Hilbert space with a dense sequence given as data
    ([IsDenseSeq]), a hypothesis Schmidt's weak version does not have:
    his footnote 11 says sequential weak compactness needs no
    separability. Under [ExcludedMiddle] (for Bolzano–Weierstrass and
    Riesz) and [HasTrChoice 0 nat] (for Riesz).

    Contents:
    1. The diagonal index
    2. Inner products along it are Cauchy
    3. The limit functional
    4. Weak compactness

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs
  AbsTriangle Dist.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Analysis Require Import Sequences CauchyComplete AbsoluteSeries
  LimitAlgebra LimitOrder MonotoneSubsequence DiagonalSubsequence.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm Hilbert LinearFunctional Riesz Dense.
From Quince.Differential Require Import WeakLimit.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.

(** Three distances below [eps / 2 / 2], [eps / 2] and [eps / 2 / 2]
    chain to one below [eps]. *)
Lemma Rdist_quarters `{lem : ExcludedMiddle} `{ua : Univalence} (p q p' q' eps : R)
  : Rdist p p' < eps / 2 / 2 -> Rdist p' q' < eps / 2 -> Rdist q' q < eps / 2 / 2
    -> Rdist p q < eps.
Proof.
  intros h1 h2 h3.
  refine (Rle_lt_trans _ _ _ (Rdist_tri p q p') _).
  refine (Rle_lt_trans _ _ _ (Rplus_le_compat _ _ _ _ (Rle_refl _) (Rdist_tri p' q q')) _).
  refine (Rlt_rewrite_r (y := eps / 2 / 2 + (eps / 2 + eps / 2 / 2)) _
            (Rplus_lt_compat _ _ _ _ h1 (Rplus_lt_compat _ _ _ _ h2 h3))).
  cfield_lra; exact (Rlt_neq _ Rlt_0_2).
Qed.

Section WeakCompact.

  (** * 1. The diagonal index *)

  (** [Analysis/DiagonalSubsequence] takes one bound for every
      sequence, so [⟨e k, u n⟩] is scaled by [1 / (‖e k‖ + 1)]. *)
  Definition inner_scaled `{lem : ExcludedMiddle} `{ua : Univalence}
      {V : Type} (ip : V -> V -> R) (e : nat -> V) (u : nat -> V) (k n : nat) : R
    := ip (e k) (u n) / (inner_norm ip (e k) + 1).

  Lemma norm_plus_one_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      {V : Type} (ip : V -> V -> R) (v : V) : 0 < inner_norm ip v + 1.
  Proof.
    exact (Rle_lt_trans _ _ _ (inner_norm_nonneg ip v) (Rlt_plus_pos _ _ Rlt_0_1)).
  Qed.

  Example inner_scaled_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      {V : Type} (ip : V -> V -> R) (e : nat -> V) (u : nat -> V) (k n : nat)
    : ((inner_norm ip (e k) + 1) * (inner_scaled ip e u) k n)%hierarchy = ip (e k) (u n).
  Proof.
    unfold inner_scaled; cfield_paths; exact (Rlt_neq _ (norm_plus_one_pos ip (e k))).
  Qed.

  Lemma inner_scaled_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      {V : Type} `{H0 : Plus V} `{H1 : Zero V} `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R)
      `{IsHilbert0 : !IsHilbert V ip} (e : nat -> V) (u : nat -> V) (M : R)
      (hb : forall n, inner_norm ip (u n) ≤ M) (k n : nat) : Rabs (inner_scaled ip e u k n) ≤ M.
  Proof.
    assert (hM : 0 ≤ M)
      by exact (Rle_trans _ _ _ (inner_norm_nonneg ip (u 0%nat)) (hb 0%nat)).
    pose proof (norm_plus_one_pos ip (e k)) as hc.
    unfold inner_scaled.
    rewrite Rabs_mult, (Rabs_pos_eq (/ _) (Rlt_le_incl _ _ (Rinv_pos _ hc))).
    apply (Rmult_le_reg_r _ _ _ hc).
    refine (Rle_rewrite_l (x := Rabs (ip (e k) (u n))) _ _).
    { cfield_paths; repeat split; positivity. }
    refine (Rle_trans _ _ _ (inner_abs_le_norm ip (e k) (u n)) _).
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (inner_norm_nonneg ip (e k)) (hb n)) _).
    refine (Rle_rewrite_r (y := inner_norm ip (e k) * M + M) _ _); [cring_paths|].
    refine (Rle_rewrite_l (x := inner_norm ip (e k) * M + 0) _
              (Rplus_le_compat _ _ _ _ (Rle_refl _) hM)).
    cring_paths.
  Qed.

  Definition weak_index `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {V : Type} `{H0 : Plus V} `{H1 : Zero V} `{H2 : Neg V} `{H3 : Scalar R V}
      (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip} (e : nat -> V) (u : nat -> V) (M : R)
      (hb : forall n, inner_norm ip (u n) ≤ M) : nat -> nat
    := (diagonal_subsequence (inner_scaled ip e u) M (inner_scaled_bound ip e u M hb)).1.

  Lemma weak_index_increasing `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {V : Type} `{H0 : Plus V} `{H1 : Zero V} `{H2 : Neg V} `{H3 : Scalar R V}
      (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip} (e : nat -> V) (u : nat -> V) (M : R)
      (hb : forall n, inner_norm ip (u n) ≤ M) : increasing_index (weak_index ip e u M hb).
  Proof. exact (fst (diagonal_subsequence _ _ (inner_scaled_bound ip e u M hb)).2). Qed.

  Lemma weak_index_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {V : Type} `{H0 : Plus V} `{H1 : Zero V} `{H2 : Neg V} `{H3 : Scalar R V}
      (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip} (e : nat -> V) (u : nat -> V) (M : R)
      (hb : forall n, inner_norm ip (u n) ≤ M) (k : nat)
    : {l : R & Un_cv (fun j => ip (e k) (u (weak_index ip e u M hb j))) l}.
  Proof.
    destruct (snd (diagonal_subsequence _ _ (inner_scaled_bound ip e u M hb)).2) as [l hl].
    exists ((inner_norm ip (e k) + 1) * l k)%hierarchy.
    refine (Un_cv_ext _ _ _ _ (CV_scal (inner_norm ip (e k) + 1) _ _ (hl k))).
    intro j; exact (inner_scaled_mult ip e u k _).
  Qed.

  (** * 2. Inner products along it are Cauchy *)

  Lemma inner_sub_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      {V : Type} `{H0 : Plus V} `{H1 : Zero V} `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R)
      `{IsHilbert0 : !IsHilbert V ip} (z y w : V)
    : Rdist (ip z w) (ip y w) ≤ inner_norm ip (z - y) * inner_norm ip w.
  Proof.
    unfold Rdist.
    rewrite <- (inner_neg_l ip y w), <- (inner_plus_l ip z (- y) w).
    exact (inner_abs_le_norm ip (z - y) w).
  Qed.

  (** Within [eps / 2 / 2] of [z] by a term [e k] of the dense sequence,
      [⟨z, u n⟩] stays within [eps / 2 / 2] of [⟨e k, u n⟩], which is
      Cauchy along the index. *)
  Lemma weak_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {V : Type} `{H0 : Plus V} `{H1 : Zero V} `{H2 : Neg V} `{H3 : Scalar R V}
      (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip} (e : nat -> V)
      (he : IsDenseSeq (inner_dist ip) e) (u : nat -> V) (M : R)
      (hb : forall n, inner_norm ip (u n) ≤ M)
      (z : V) : Cauchy_crit (fun j => ip z (u (weak_index ip e u M hb j))).
  Proof.
    intros eps heps.
    assert (hM : 0 ≤ M)
      by exact (Rle_trans _ _ _ (inner_norm_nonneg ip (u 0%nat)) (hb 0%nat)).
    assert (hM1 : 0 < M + 1) by exact (Rle_lt_trans _ _ _ hM (Rlt_plus_pos _ _ Rlt_0_1)).
    assert (h2 : 0 < eps / 2) by exact (Rdiv_pos _ _ heps Rlt_0_2).
    assert (h4 : 0 < eps / 2 / 2) by exact (Rdiv_pos _ _ h2 Rlt_0_2).
    assert (hδ : 0 < eps / 2 / 2 / (M + 1)) by exact (Rdiv_pos _ _ h4 hM1).
    pose proof (he z _ hδ) as hk; strip_truncations; destruct hk as [k hk].
    destruct (weak_index_cv ip e u M hb k) as [l hl].
    pose proof (cv_cauchy _ _ hl (eps / 2) h2) as hN; strip_truncations.
    destruct hN as [N hN].
    apply tr; exists N; intros n m hn hm.
    assert (hout : forall w, inner_norm ip w ≤ M
                     -> Rdist (ip z w) (ip (e k) w) < eps / 2 / 2).
    { intros w hw.
      refine (Rle_lt_trans _ _ _ (inner_sub_bound ip z (e k) w) _).
      refine (Rle_lt_trans _ _ _ (Rmult_le_compat_l _ _ _ (inner_norm_nonneg ip _)
                (Rle_trans _ _ _ hw (Rlt_le_incl _ _ (Rlt_plus_pos _ _ Rlt_0_1)))) _).
      refine (Rlt_rewrite_r (y := eps / 2 / 2 / (M + 1) * (M + 1)) _
                (Rmult_lt_compat_r _ _ _ hM1 hk)).
      cfield_lra; first [exact (Rlt_neq _ hM1) | exact (Rlt_neq _ Rlt_0_2)]. }
    apply (Rdist_quarters _ _ _ _ eps (hout _ (hb _)) (hN n m hn hm)).
    rewrite Rdist_sym; exact (hout _ (hb _)).
  Qed.

  (** * 3. The limit functional *)

  Definition weak_value `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {V : Type} `{H0 : Plus V} `{H1 : Zero V} `{H2 : Neg V} `{H3 : Scalar R V}
      (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip} (e : nat -> V)
      (he : IsDenseSeq (inner_dist ip) e) (u : nat -> V) (M : R)
      (hb : forall n, inner_norm ip (u n) ≤ M)
      (z : V) : R := (R_complete _ (weak_cauchy ip e he u M hb z)).1.

  Example weak_value_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {V : Type} `{H0 : Plus V} `{H1 : Zero V} `{H2 : Neg V} `{H3 : Scalar R V}
      (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip} (e : nat -> V)
      (he : IsDenseSeq (inner_dist ip) e) (u : nat -> V) (M : R)
      (hb : forall n, inner_norm ip (u n) ≤ M) (z : V)
    : Un_cv (fun j => ip z (u (weak_index ip e u M hb j))) (weak_value ip e he u M hb z).
  Proof. exact (R_complete _ (weak_cauchy ip e he u M hb z)).2. Qed.

  (** Limits of sums and of scalar multiples. *)
  Global Instance ismodulehom_weak_value `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {V : Type} `{H0 : Plus V} `{H1 : Zero V} `{H2 : Neg V} `{H3 : Scalar R V}
      (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip} (e : nat -> V)
      (he : IsDenseSeq (inner_dist ip) e) (u : nat -> V) (M : R)
      (hb : forall n, inner_norm ip (u n) ≤ M) : IsModuleHom (R := R) (weak_value ip e he u M hb).
  Proof.
    split.
    - intros z1 z2.
      refine (UL_sequence _ _ _ (weak_value_cv ip e he u M hb (z1 + z2)%hierarchy) _).
      refine (Un_cv_ext _ _ _ (fun j => (inner_plus_l ip z1 z2 _)^) _).
      exact (CV_plus _ _ _ _ (weak_value_cv ip e he u M hb z1) (weak_value_cv ip e he u M hb z2)).
    - intros r z.
      refine (UL_sequence _ _ _ (weak_value_cv ip e he u M hb (scalar r z)) _).
      refine (Un_cv_ext _ _ _ (fun j => (inner_scalar_l ip r z _)^) _).
      exact (CV_scal r _ _ (weak_value_cv ip e he u M hb z)).
  Qed.

  (** [|lim ⟨z, u n⟩| ≤ M ‖z‖], since every [|⟨z, u n⟩| ≤ ‖z‖ M]. *)
  Lemma isbounded_weak_value `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {V : Type} `{H0 : Plus V} `{H1 : Zero V} `{H2 : Neg V} `{H3 : Scalar R V}
      (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip} (e : nat -> V)
      (he : IsDenseSeq (inner_dist ip) e) (u : nat -> V) (M : R)
      (hb : forall n, inner_norm ip (u n) ≤ M) : IsBounded ip (weak_value ip e he u M hb).
  Proof.
    apply tr; exists M; split.
    - exact (Rle_trans _ _ _ (inner_norm_nonneg ip (u 0%nat)) (hb 0%nat)).
    - intro z.
      apply (Un_cv_le_const _ _ _ (cv_cvabs _ _ (weak_value_cv ip e he u M hb z))); intro j.
      rewrite (Rmult_comm M).
      exact (Rle_trans _ _ _ (inner_abs_le_norm ip z _)
               (Rmult_le_compat_l _ _ _ (inner_norm_nonneg ip z) (hb _))).
  Qed.

  (** * 4. Weak compactness *)

  Theorem weak_compact `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (e : nat -> V) (he : IsDenseSeq (inner_dist ip) e) (u : nat -> V) (M : R)
      (hb : forall n, inner_norm ip (u n) ≤ M)
    : {φ : nat -> nat & increasing_index φ * {x : V & weak_lim ip (fun j => u (φ j)) x}}.
  Proof.
    exists (weak_index ip e u M hb); split; [exact (weak_index_increasing ip e u M hb)|].
    exists (riesz ip (weak_value ip e he u M hb) (isbounded_weak_value ip e he u M hb)).1.
    intro z.
    rewrite (inner_sym ip z), <- ((riesz ip (weak_value ip e he u M hb) (isbounded_weak_value ip e he u M hb)).2 z).
    exact (weak_value_cv ip e he u M hb z).
  Qed.

End WeakCompact.
