(** The square root, defined by cases on the trichotomy of the order:
    exp (ln x / 2) on the positive reals and 0 elsewhere. It is
    non-negative, squares to its argument on the non-negative reals,
    and fixes 0 and 1; on the positive reals it halves the logarithm
    and is multiplicative. It is monotone, bounds [Rabs a] when
    [a * a ≤ b], and is the only non-negative root, so it is
    multiplicative on the non-negative reals ([sqrt_le_mono] moved here
    from SeriesThresholds and [abs_le_sqrt] from MDP/SoftmaxStep on
    2026-10-21, for the complex modulus; [abs_lt_of_sqr_lt], here from
    2026-11-06, moved to Reals/AbsTriangle on 2026-11-13, known defect
    S24-4).

    Original. The lemma names follow Rocq Stdlib's R_sqrt.v; the
    definition does not: Stdlib builds sqrt from a completeness
    argument, Quince from the exponential and logarithm.

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln.
Local Open Scope hierarchy_scope.

Definition sqrt `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : R :=
  match Rlt_trichotomy 0 x with
  | inl (inl _) => exp (ln x / 2)
  | _ => 0
  end.

Lemma sqrt_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 ≤ sqrt x.
Proof.
  unfold sqrt. destruct (Rlt_trichotomy 0 x) as [[H | H] | H].
  - left. exact (exp_pos _).
  - right. reflexivity.
  - right. reflexivity.
Qed.

Lemma sqrt_lt_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 < x -> 0 < sqrt x.
Proof.
  intro Hx. unfold sqrt. destruct (Rlt_trichotomy 0 x) as [[H | H] | H].
  - exact (exp_pos _).
  - destruct H. exact (Empty_rec (Rlt_irrefl _ Hx)).
  - exact (Empty_rec (Rlt_asym _ _ Hx H)).
Qed.

Lemma sqrt_sqrt `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 ≤ x -> sqrt x * sqrt x = x.
Proof.
  intro Hx. unfold sqrt. destruct (Rlt_trichotomy 0 x) as [[H | H] | H].
  - refine ((exp_plus _ _)^ @ ap exp _ @ exp_ln x H).
    pose proof Rlt_0_2. cfield_lra.
  - destruct H. cring_paths.
  - exact (Empty_rec (Rlt_not_le x 0 H Hx)).
Qed.

Lemma sqrt_0 `{lem : ExcludedMiddle} `{ua : Univalence} : sqrt 0 = 0.
Proof.
  unfold sqrt. destruct (Rlt_trichotomy 0 0) as [[H | H] | H].
  - exact (Empty_rec (Rlt_irrefl _ H)).
  - reflexivity.
  - reflexivity.
Qed.

Lemma sqrt_1 `{lem : ExcludedMiddle} `{ua : Univalence} : sqrt 1 = 1.
Proof.
  unfold sqrt. destruct (Rlt_trichotomy 0 1) as [[H | H] | H].
  - refine (ap exp _ @ exp_0). rewrite ln_1. cring_paths.
  - exact (Empty_rec (R1_neq_R0 H^)).
  - exact (Empty_rec (Rlt_asym _ _ H Rlt_0_1)).
Qed.

Lemma sqrt_exp_ln `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : 0 < x -> sqrt x = exp (ln x / 2).
Proof.
  intro Hx. unfold sqrt. destruct (Rlt_trichotomy 0 x) as [[H | H] | H].
  - reflexivity.
  - destruct H. exact (Empty_rec (Rlt_irrefl _ Hx)).
  - exact (Empty_rec (Rlt_asym _ _ Hx H)).
Qed.

Lemma ln_sqrt `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 < x -> ln (sqrt x) = ln x / 2.
Proof. intro Hx. rewrite (sqrt_exp_ln x Hx). exact (ln_exp _). Qed.

Lemma sqrt_mult `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : 0 < x -> 0 < y -> sqrt (x * y) = sqrt x * sqrt y.
Proof.
  intros Hx Hy. rewrite (sqrt_exp_ln _ (Rmult_lt_0_compat _ _ Hx Hy)), (sqrt_exp_ln x Hx),
    (sqrt_exp_ln y Hy), <- exp_plus, (ln_mult x y Hx Hy).
  apply ap. pose proof Rlt_0_2. cfield_lra.
Qed.

Lemma inv_sqrt_pos `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) (hy : 0 < y) : 0 < / sqrt y.
Proof. exact (Rinv_pos _ (sqrt_lt_pos y hy)). Qed.

Lemma inv_sqrt_mul `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : R) (hy : 0 < y) : / sqrt y * / sqrt y = / y.
Proof.
  pose proof (sqrt_lt_pos y hy) as s.
  refine (_ @ ap (fun u => / u) (sqrt_sqrt y (Rlt_le_incl _ _ hy))). cfield_lra.
Qed.

(** * The order: monotone, the only non-negative root *)

Lemma sqrt_le_mono `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) (hx : 0 ≤ x) (hxy : x ≤ y) : sqrt x ≤ sqrt y.
Proof.
  destruct (Rle_lt_dec (sqrt x) (sqrt y)) as [h | h]; [exact h |].
  pose proof (sqrt_pos y) as sy. pose proof (sqrt_sqrt x hx) as ex.
  pose proof (sqrt_sqrt y (Rle_trans _ _ _ hx hxy)) as ey.
  assert (px : 0 < sqrt x) by linarith.
  pose proof (Rmult_lt_compat_r _ _ _ px h) as a1.
  pose proof (Rmult_le_compat_l _ _ _ sy (Rlt_le_incl _ _ h)) as a2.
  rewrite ex in a1. rewrite ey in a2. assert (c : y < x) by linarith.
  destruct (Rlt_not_le _ _ c hxy).
Qed.

Lemma abs_le_sqrt `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : R) (h : a * a ≤ b) : Rabs a ≤ sqrt b.
Proof.
  destruct (Rle_lt_dec (Rabs a) (sqrt b)) as [k | k]; [exact k |].
  assert (hb : 0 ≤ b) by (pose proof (Rle_0_sqr a); linarith).
  pose proof (sqrt_pos b) as s0.
  pose proof (Rmult_le_compat_l _ _ _ s0 (Rlt_le_incl _ _ k)) as k1.
  pose proof (Rmult_lt_compat_r _ _ _ (Rle_lt_trans _ _ _ s0 k) k) as k2.
  rewrite (sqrt_sqrt b hb) in k1.
  assert (e : Rabs a * Rabs a = a * a).
  { rewrite <- Rabs_mult. exact (Rabs_pos_eq _ (Rle_0_sqr a)). }
  rewrite e in k2. destruct (Rlt_not_le _ _ (Rle_lt_trans _ _ _ k1 k2) h).
Qed.

(** A non-negative [r] with [r * r = x] is [sqrt x]. *)
Lemma sqrt_unique `{lem : ExcludedMiddle} `{ua : Univalence}
  (x r : R) (hr : 0 ≤ r) (e : r * r = x) : sqrt x = r.
Proof.
  destruct e. pose proof (sqrt_sqrt (r * r) (Rle_0_sqr r)) as ss.
  pose proof (sqrt_pos (r * r)) as s0. set (s := sqrt (r * r)) in *.
  destruct (Rlt_trichotomy s r) as [[l | q] | g]; [| exact q |].
  - assert (pr : 0 < r) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ s0 (Rlt_le_incl _ _ l)) as k1.
    pose proof (Rmult_lt_compat_r _ _ _ pr l) as k2.
    assert (k : s * s < r * r) by linarith. rewrite ss in k. destruct (Rlt_irrefl _ k).
  - assert (ps : 0 < s) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ hr (Rlt_le_incl _ _ g)) as k1.
    pose proof (Rmult_lt_compat_r _ _ _ ps g) as k2.
    assert (k : r * r < s * s) by linarith. rewrite ss in k. destruct (Rlt_irrefl _ k).
Qed.

Lemma sqrt_square `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (hx : 0 ≤ x) : sqrt (x * x) = x.
Proof. exact (sqrt_unique _ x hx idpath). Qed.

Lemma sqrt_mult_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) : sqrt (x * y) = sqrt x * sqrt y.
Proof.
  apply sqrt_unique.
  - exact (Rmult_le_pos _ _ (sqrt_pos x) (sqrt_pos y)).
  - refine (_ @ ap011 mult (sqrt_sqrt x hx) (sqrt_sqrt y hy)). cring_paths.
Qed.

Example sqrt_one `{lem : ExcludedMiddle} `{ua : Univalence} : sqrt 1 = 1 := sqrt_1.
