(** The Riemann integral of a uniformly continuous map [f : R -> V] on
    [[a, b]], [a ≤ b], into a complex Banach space. The sums on [n + 1]
    equal pieces ([vec_riemann_seq]) form a Cauchy sequence
    ([vec_riemann_seq_cauchy]): each is within [(b − a) e] of the sum on
    the common refinement into [(p + 1)(q + 1)] pieces once the pieces
    are shorter than the modulus of [f] for [e]. The integral is their
    limit ([has_vec_integral], unique by [has_vec_integral_unique]),
    which exists ([vec_integral_exists]) and is bounded by [(b − a) M]
    when [‖f‖ ≤ M] on [[a, b]] ([has_vec_integral_bound]).

    Written here, following Shapiro, MAT520 Lecture Notes (Princeton,
    typeset 2025-12-10), Definition 6.12, p. 49 (rendered), and
    Claim 6.14, p. 50, read for this file. The differences: Shapiro
    calls [f] integrable when its oscillation sum can be made small and
    takes the limit along any partitions of shrinking size, claiming it
    does not depend on them; here [f] is taken uniformly continuous,
    which makes the oscillation small, and the limit is along equal
    pieces, so no independence is claimed. Claim 6.14 bounds [‖∫ f‖] by
    [∫ ‖f‖]; here only the weaker bound [(b − a) M] is proved.

    Contents:
    1. Riemann sums on [[a, b]]
    2. The sums are Cauchy
    3. The integral
    4. The bound

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import Spaces.Nat.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Dist.
From Quince.Reals Require Import Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Analysis Require Import Complex.
From Quince.Analysis Require Import ComplexModulus.
From Quince.Topology Require Import MetricLimit.
From Quince.Topology Require Import CompleteMetric.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BanachRiemann.

Local Open Scope hierarchy_scope.

(** The width [(b − a) / (n + 1)] of a piece: nonnegative, and [n + 1]
    of them make [b − a]. *)
Local Lemma width_mult `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R) (n : nat)
  : INR (S n) * ((b - a) / INR (S n)) = b - a.
Proof.
  pose proof (INR_S_pos n) as h0.
  assert (nn : INR (S n) <> 0) by exact (fun z => Rlt_irrefl _ (Rlt_rewrite_r z h0)).
  cfield_paths. exact nn.
Qed.

Local Lemma width_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R) (hab : a ≤ b)
  (n : nat) : 0 ≤ (b - a) / INR (S n).
Proof.
  pose proof (INR_S_pos n) as h0.
  apply (Rmult_le_reg_l _ _ _ h0). rewrite width_mult.
  assert (z : INR (S n) * 0 = 0) by cring_paths. rewrite z. linarith.
Qed.

Section BanachIntegral.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar C V} (nrm : V -> R)
    `{!IsBanachModule V Cmod nrm}.

  (** * 1. Riemann sums on [[a, b]] *)

  (** The sum on [n + 1] equal pieces of [[a, b]]. *)
  Definition vec_riemann_seq (f : R -> V) (a b : R) (n : nat) : V
    := vec_riemann_sum f a ((b - a) / INR (S n)) (S n).

  (** A constant [c] gives [(b − a) c] at every [n]. *)
  Example vec_riemann_seq_const (c : V) (a b : R) (n : nat)
    : vec_riemann_seq (fun _ => c) a b n = scalar (C_of_R (b - a)) c.
  Proof. unfold vec_riemann_seq. rewrite vec_riemann_sum_const, width_mult. reflexivity. Qed.

  (** Uniform continuity on [[a, b]], into the norm of [V]. *)
  Definition vec_uniform_continuity_ab (f : R -> V) (a b : R) : Type
    := forall e, 0 < e -> merely {d : R & prod (0 < d)
         (forall s t, a ≤ s -> s ≤ b -> a ≤ t -> t ≤ b -> Rdist s t < d -> nrm (f s - f t) < e)}.

  Example vec_uniform_continuity_const (c : V) (a b : R)
    : vec_uniform_continuity_ab (fun _ => c) a b.
  Proof.
    intros e he. apply tr. exists 1. refine (Rlt_0_1, fun _ _ _ _ _ _ _ => _).
    rewrite (group_inv_r (A := V) (op := plus) (unit := 0) (inv := neg)),
      (normed_norm_zero Cmod nrm).
    exact he.
  Qed.

  Lemma vec_riemann_seq_bound (f : R -> V) (a b M : R) (hab : a ≤ b)
    (hM : forall s, a ≤ s -> s ≤ b -> nrm (f s) ≤ M) (n : nat)
    : nrm (vec_riemann_seq f a b n) ≤ (b - a) * M.
  Proof.
    pose proof (width_nonneg a b hab n) as hw. pose proof (width_mult a b n) as en.
    refine (Rle_trans _ _ _ (vec_riemann_sum_bound nrm f _ M hw (S n) a _) _).
    - intros s k1 k2. rewrite en in k2. apply hM; linarith.
    - rewrite en. exact (Rle_refl _).
  Qed.

  (** * 2. The sums are Cauchy *)

  (** The sum on [p + 1] pieces is within [(b − a) e] of the sum on
      [(p + 1)(q + 1)] pieces when the pieces are shorter than a
      modulus [d] of [f] for [e]. *)
  Lemma vec_riemann_seq_refine (f : R -> V) (a b e d : R) (hab : a ≤ b)
    (hd : forall s t, a ≤ s -> s ≤ b -> a ≤ t -> t ≤ b -> Rdist s t < d -> nrm (f s - f t) < e)
    (p q : nat) (hp : (b - a) / INR (S p) < d)
    : nrm (vec_riemann_seq f a b p
           - vec_riemann_sum f a ((b - a) / INR (S p * S q)%nat) (S p * S q)%nat)
      ≤ (b - a) * e.
  Proof.
    pose proof (INR_S_pos p) as hp0. pose proof (INR_S_pos q) as hq0.
    assert (np : INR (S p) <> 0) by exact (fun z => Rlt_irrefl _ (Rlt_rewrite_r z hp0)).
    assert (nq : INR (S q) <> 0) by exact (fun z => Rlt_irrefl _ (Rlt_rewrite_r z hq0)).
    set (k := (b - a) / INR (S p * S q)%nat).
    assert (ek : INR (S q) * k = (b - a) / INR (S p)).
    { unfold k. rewrite INR_mul_nat. cfield_paths. exact (np, nq). }
    pose proof (width_mult a b p) as en. pose proof (width_nonneg a b hab p) as hw.
    assert (hk : 0 ≤ k).
    { apply (Rmult_le_reg_l _ _ _ hq0). rewrite ek.
      assert (z : INR (S q) * 0 = 0) by cring_paths. rewrite z. exact hw. }
    unfold vec_riemann_seq. rewrite <- ek.
    refine (Rle_trans _ _ _ (vec_riemann_sum_refine nrm f k e hk (S q) (S p) a _) _).
    - rewrite ek, en. intros t s k1 k2 k3 k4.
      apply Rlt_le_incl, hd; try linarith.
      refine (Rle_lt_trans _ _ _ _ hp). apply Rabs_le; linarith.
    - rewrite ek, en. exact (Rle_refl _).
  Qed.

  Theorem vec_riemann_seq_cauchy (f : R -> V) (a b : R) (hab : a ≤ b)
    (hu : vec_uniform_continuity_ab f a b)
    : IsCauchy (norm_dist nrm) (vec_riemann_seq f a b).
  Proof.
    intros eps heps.
    set (c := 2 * (b - a + 1)).
    assert (ec : c = 2 * (b - a + 1)) by reflexivity. clearbody c.
    assert (hc : 0 < c) by (rewrite ec; linarith).
    assert (nc : c <> 0) by exact (fun z => Rlt_irrefl _ (Rlt_rewrite_r z hc)).
    set (e := eps / c).
    assert (ee : e * c = eps) by (unfold e; cfield_paths; exact nc).
    assert (he : 0 < e).
    { apply (Rmult_lt_reg_l _ _ _ hc).
      assert (z : c * 0 = 0) by cring_paths. assert (z' : c * e = e * c) by cring_paths.
      rewrite z, z', ee. exact heps. }
    clearbody e.
    pose proof (hu e he) as hd. strip_truncations. destruct hd as [d [hd0 hd]].
    pose proof (archimedes ((b - a) / d)) as hN. strip_truncations. destruct hN as [N hN].
    apply tr. exists N. intros p q hp hq.
    assert (hw : forall r, (N <= r)%nat -> (b - a) / INR (S r) < d).
    { intros r hr. pose proof (INR_S_pos r) as h0.
      assert (nd : d <> 0) by exact (fun z => Rlt_irrefl _ (Rlt_rewrite_r z hd0)).
      apply (Rmult_lt_reg_l _ _ _ h0). rewrite width_mult.
      pose proof (INR_le N (S r) (leq_succ_r hr)) as k.
      pose proof (Rmult_lt_compat_l _ _ _ hd0 (Rlt_le_trans _ _ _ hN k)) as k3.
      assert (e1 : d * ((b - a) / d) = b - a) by (cfield_paths; exact nd).
      assert (z : d * INR (S r) = INR (S r) * d) by cring_paths.
      rewrite e1, z in k3. exact k3. }
    unfold norm_dist.
    refine (Rle_lt_trans _ _ _ (normed_minus_split Cmod nrm _
      (vec_riemann_sum f a ((b - a) / INR (S p * S q)%nat) (S p * S q)%nat) _) _).
    pose proof (vec_riemann_seq_refine f a b e d hab hd p q (hw p hp)) as k1.
    pose proof (vec_riemann_seq_refine f a b e d hab hd q p (hw q hq)) as k2.
    rewrite (nat_mul_comm (S q) (S p)), (normed_minus_sym Cmod nrm) in k2.
    assert (q2 : (b - a) * e * 2 + 2 * e = eps) by (rewrite <- ee, ec; cring_paths).
    linarith.
  Qed.

  (** * 3. The integral *)

  (** [I] is the limit of the sums on equal pieces. *)
  Definition has_vec_integral (f : R -> V) (a b : R) (I : V) : Type
    := forall e, 0 < e
       -> merely {N : nat & forall n, (N <= n)%nat -> nrm (I - vec_riemann_seq f a b n) < e}.

  Example has_vec_integral_const (c : V) (a b : R)
    : has_vec_integral (fun _ => c) a b (scalar (C_of_R (b - a)) c).
  Proof.
    intros e he. apply tr. exists 0%nat. intros n _.
    rewrite vec_riemann_seq_const, (group_inv_r (A := V) (op := plus) (unit := 0) (inv := neg)),
      (normed_norm_zero Cmod nrm).
    exact he.
  Qed.

  Theorem has_vec_integral_unique (f : R -> V) (a b : R) (I J : V)
    (hI : has_vec_integral f a b I) (hJ : has_vec_integral f a b J) : I = J.
  Proof.
    exact (lim_unique (norm_dist nrm) (vec_riemann_seq f a b) I J
      (snd (is_lim_sequence_metric_iff (norm_dist nrm) _ I) hI)
      (snd (is_lim_sequence_metric_iff (norm_dist nrm) _ J) hJ)).
  Qed.

  Definition vec_integral_exists (f : R -> V) (a b : R) (hab : a ≤ b)
    (hu : vec_uniform_continuity_ab f a b)
    : {I : V & has_vec_integral f a b I}.
  Proof.
    destruct (lim_complete (norm_dist nrm) (vec_riemann_seq f a b)
                (vec_riemann_seq_cauchy f a b hab hu)) as [I l].
    exact (I; fst (is_lim_sequence_metric_iff (norm_dist nrm) _ I) l).
  Defined. (* data: the integral is its first component *)

  Definition vec_integral (f : R -> V) (a b : R) (hab : a ≤ b)
    (hu : vec_uniform_continuity_ab f a b) : V
    := (vec_integral_exists f a b hab hu).1.

  Lemma vec_integral_spec (f : R -> V) (a b : R) (hab : a ≤ b)
    (hu : vec_uniform_continuity_ab f a b)
    : has_vec_integral f a b (vec_integral f a b hab hu).
  Proof. exact (vec_integral_exists f a b hab hu).2. Qed.

  Example vec_integral_const (c : V) (a b : R) (hab : a ≤ b)
    : vec_integral (fun _ => c) a b hab (vec_uniform_continuity_const c a b)
      = scalar (C_of_R (b - a)) c.
  Proof.
    exact (has_vec_integral_unique _ a b _ _ (vec_integral_spec _ a b hab _)
             (has_vec_integral_const c a b)).
  Qed.

  (** * 4. The bound *)

  (** [‖∫ f‖ ≤ (b − a) M] when [‖f‖ ≤ M] on [[a, b]]. *)
  Theorem has_vec_integral_bound (f : R -> V) (a b M : R) (I : V) (hab : a ≤ b)
    (hM : forall s, a ≤ s -> s ≤ b -> nrm (f s) ≤ M) (hI : has_vec_integral f a b I)
    : nrm I ≤ (b - a) * M.
  Proof.
    apply Rle_of_lt_plus. intros e he.
    pose proof (hI e he) as hN. strip_truncations. destruct hN as [N hN].
    pose proof (hN N (leq_refl N)) as k1.
    pose proof (vec_riemann_seq_bound f a b M hab hM N) as k2.
    pose proof (normed_triangle_inv Cmod nrm I (vec_riemann_seq f a b N)) as k3.
    pose proof (Rle_abs (nrm I - nrm (vec_riemann_seq f a b N))).
    linarith.
  Qed.

End BanachIntegral.
