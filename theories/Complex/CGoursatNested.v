(** Goursat's descent: the triangles got by [quarter_step] from a start of sides
    at most [d], the sides halving. Their first vertices are a Cauchy sequence;
    its limit is within three sides of the whole of each triangle, and the
    integral is at most a quarter at each step.

    Original. T. Tao, Math 246A, Notes 3 (2016-10-02), Theorem 8, read in the
    page's text, for the argument; the set here is any closed convex one, so
    that Complex/CGoursat can stay away from an exceptional point.

    Contents:
    1. Halving
    2. The nested triangles

    Layer: Complex.
    Dependencies: Complex CLimit, CSegment, CTriangle; Analysis Sequences,
    Complex, ComplexModulus, ComplexCauchy; Reals Axioms, Derived, Ring,
    Order, Inequalities, Archimedean; Numbers Linarith; Algebra CRingTactic;
    Hierarchy Notations; HoTT Basics, Truncations.Core, ExcludedMiddle,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import CRingTactic.
From Quince.Analysis Require Import Sequences Complex ComplexModulus ComplexCauchy.
From Quince.Complex Require Import CLimit CSegment CTriangle.
Local Open Scope hierarchy_scope.

(** * 1. Halving *)


Fixpoint halve (d : R) (n : nat) : R :=
  match n with
  | O => d
  | S k => halve d k / 2
  end.

Example halve_1 : halve 2 1 = 2 / 2 := idpath.

Lemma halve_pos (d : R) (hd : 0 < d) (n : nat) : 0 < halve d n.
Proof.
  induction n as [| n IH]; [exact hd | exact (Rhalf_pos _ IH)].
Qed.

Lemma halve_mult_INR (d : R) (hd : 0 < d) (n : nat) : halve d n * INR (S n) ≤ d.
Proof.
  induction n as [| n IH].
  - assert (e : d * (1 + 0) = d) by ring_paths.
    exact (Rle_of_eq _ _ e).
  - pose proof (Rlt_le_incl _ _ (halve_pos d hd n)) as P.
    pose proof (Rmult_le_pos _ _ P (INR_nonneg n)) as Q.
    pose proof Rlt_0_2 as P2.
    assert (e1 : halve d (S n) * INR (S (S n)) = halve d n + halve d n * INR n / 2).
    { cbn [halve INR]. field_lra. }
    assert (e2 : halve d n * INR (S n) = halve d n + halve d n * INR n).
    { cbn [INR]. ring_paths. }
    assert (Q2 : 0 ≤ halve d n * INR n / 2)
      by exact (Rmult_le_pos _ _ Q (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))).
    rewrite e1. rewrite e2 in IH. linarith.
Qed.

Lemma halve_small (d : R) (hd : 0 < d) (eps : R) (heps : 0 < eps)
  : merely {N : nat & halve d N < eps}.
Proof.
  refine (Trunc_rec _ (archimedes_inv (eps / d) (Rdiv_pos _ _ heps hd))).
  intros [N HN]. apply tr. exists N.
  pose proof (INR_S_pos N) as P.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ P)) (halve_mult_INR d hd N)) as A.
  assert (e : halve d N * INR (S N) * / INR (S N) = halve d N) by field_lra.
  rewrite e in A.
  pose proof (Rmult_lt_compat_l _ _ _ hd HN) as B.
  assert (e2 : d * (eps / d) = eps) by field_lra.
  rewrite e2 in B. exact (Rle_lt_trans _ _ _ A B).
Qed.

(** * 2. The nested triangles *)

Section Nested.
  Context `{ExcludedMiddle} (f : C -> C) (X : C -> Type)
    (conv : forall a b t, X a -> X b -> 0 ≤ t -> t ≤ 1 -> X (Csegment a b t))
    (hc : forall z, X z -> C_continuous_at f z).

  Context (d : R) (hd : 0 < d) (s0 : GState f X d).

  Fixpoint gseq (n : nat) : GState f X (halve d n) :=
    match n return GState f X (halve d n) with
    | O => s0
    | S k => (quarter_step f X conv hc _ (gseq k)).1
    end.

  Definition guide (n : nat) : C := ga (gseq n).

  Example guide_0 : guide 0 = ga s0 := idpath.

  Lemma guide_step (n : nat) : Cmod (guide (S n) - guide n) ≤ halve d n.
  Proof. exact (fst (quarter_step f X conv hc _ (gseq n)).2). Qed.

  Lemma guide_dist (N n : nat) (hn : (N <= n)%nat)
    : Cmod (guide n - guide N) ≤ 2 * (halve d N - halve d n).
  Proof.
    induction hn as [| m hm IH].
    - rewrite Cmod_sub_self.
      assert (e : 2 * (halve d N - halve d N) = 0) by ring_paths.
      rewrite e. exact (Rle_refl 0).
    - assert (e : guide (S m) - guide N
                  = (guide (S m) - guide m) + (guide m - guide N)) by cring_paths.
      rewrite e. refine (Rle_trans _ _ _ (Cmod_triangle _ _) _).
      pose proof (guide_step m) as G.
      pose proof Rlt_0_2 as P2.
      assert (e2 : 2 * (halve d N - halve d (S m))
                   = halve d m + 2 * (halve d N - halve d m)).
      { cbn [halve]. field_lra. }
      rewrite e2. linarith.
  Qed.

  Lemma guide_cauchy : C_Cauchy_crit guide.
  Proof.
    intros eps heps.
    assert (P4 : 0 < 4) by (pose proof Rlt_0_1; pose proof Rlt_0_2; linarith).
    refine (Trunc_rec _ (halve_small d hd (eps / 4) (Rdiv_pos _ _ heps P4))).
    intros [N HN]. apply tr. exists N. intros n m hn hm.
    pose proof (guide_dist N n hn) as A. pose proof (guide_dist N m hm) as B.
    pose proof (halve_pos d hd n) as Pn. pose proof (halve_pos d hd m) as Pm.
    assert (e : guide n - guide m = (guide n - guide N) + - (guide m - guide N)) by cring_paths.
    rewrite e. refine (Rle_lt_trans _ _ _ (Cmod_triangle _ _) _).
    rewrite Cmod_neg.
    pose proof (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2) as P22.
    assert (e4 : eps / 4 * 4 = eps) by field_lra.
    rewrite <- e4. linarith.
  Qed.

  Definition glimit : C := (C_complete guide guide_cauchy).1.

  Lemma guide_cv : C_cv guide glimit.
  Proof. exact (C_complete guide guide_cauchy).2. Qed.

  Lemma guide_limit_dist (N : nat) : Cmod (glimit - guide N) ≤ 2 * halve d N.
  Proof.
    apply Rle_of_lt_plus. intros eps heps.
    refine (Trunc_rec _ (guide_cv eps heps)). intros [M HM].
    pose proof (HM (nat_add M N) (leq_add_r M N)) as A.
    pose proof (guide_dist N (nat_add M N) (leq_add_l N M)) as B.
    pose proof (halve_pos d hd (nat_add M N)) as P.
    assert (e : glimit - guide N
                = - (guide (nat_add M N) - glimit) + (guide (nat_add M N) - guide N))
      by cring_paths.
    rewrite e. refine (Rle_lt_trans _ _ _ (Cmod_triangle _ _) _).
    rewrite Cmod_neg. linarith.
  Qed.

  (** The other two vertices are within a side of the guide. *)
  Lemma vertices_near (N : nat)
    : prod (prod (Cmod (ga (gseq N) - glimit) ≤ 3 * halve d N)
             (Cmod (gb (gseq N) - glimit) ≤ 3 * halve d N))
        (Cmod (gc (gseq N) - glimit) ≤ 3 * halve d N).
  Proof.
    pose proof (guide_limit_dist N) as L. unfold guide in L.
    destruct (gsides (gseq N)) as [[sab _] sca].
    rewrite Cmod_swap in L. pose proof (halve_pos d hd N) as P.
    assert (e3 : 3 * halve d N = 2 * halve d N + halve d N) by ring_paths.
    rewrite e3.
    refine (_, _, _).
    - linarith.
    - assert (e : gb (gseq N) - glimit = - (ga (gseq N) - gb (gseq N)) + (ga (gseq N) - glimit))
        by cring_paths.
      rewrite e. refine (Rle_trans _ _ _ (Cmod_triangle _ _) _). rewrite Cmod_neg. linarith.
    - assert (e : gc (gseq N) - glimit = (gc (gseq N) - ga (gseq N)) + (ga (gseq N) - glimit))
        by cring_paths.
      rewrite e. refine (Rle_trans _ _ _ (Cmod_triangle _ _) _). linarith.
  Qed.

  (** A quarter at each step: [e²] shrinks by [4], as the integral may. *)
  Lemma integral_scale (N : nat)
    : Cmod (gI s0) * (halve d N * halve d N) ≤ Cmod (gI (gseq N)) * (d * d).
  Proof.
    induction N as [| N IH].
    - exact (Rle_refl _).
    - pose proof (snd (quarter_step f X conv hc _ (gseq N)).2) as Q. change (Cmod (gI (gseq N)) ≤ 4 * Cmod (gI (gseq (S N)))) in Q.
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hd hd)) Q) as A.
      pose proof Rlt_0_2 as P2.
      pose proof (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2) as P22.
      assert (P4 : 0 < 4) by (pose proof Rlt_0_1; linarith).
      assert (e : Cmod (gI s0) * (halve d (S N) * halve d (S N))
                  = Cmod (gI s0) * (halve d N * halve d N) / 4).
      { cbn [halve]. field_lra. }
      assert (e2 : 4 * Cmod (gI (gseq (S N))) * (d * d) / 4
                   = Cmod (gI (gseq (S N))) * (d * d)) by field_lra.
      rewrite e, <- e2.
      refine (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ P4)) _).
      exact (Rle_trans _ _ _ IH A).
  Qed.
End Nested.

