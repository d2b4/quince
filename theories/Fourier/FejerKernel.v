(** The Dirichlet and Fejér kernels on [R]. [dirichlet N x] is
    [(1 + 2 Σ_{k<N} cos ((k + 1) x))/(2π)] and [fejer_kernel N x] is the mean of
    [dirichlet 0, …, dirichlet N]. Multiplying by [sin (x/2)] telescopes both,
    which gives their closed forms where [sin (x/2) ≠ 0], and [(N + 1)/(2π)] for
    the Fejér kernel where [sin (x/2) = 0]. Hence the Fejér kernel is non-negative,
    even and of period [2π]. [Fourier/FejerIntegral] holds its integral and tail.

    Original over [Fourier/TrigIntegrals]. The properties are those of
    Proposition 173 in C. Rodriguez's MIT 18.102 lecture notes by A. Lin (Spring
    2021), lecture of April 15, p. 83, read on the rendered page. The proofs here
    multiply by [sin (x/2)] rather than following theirs.

    Contents:
    1. The kernels
    2. Multiplying by [sin (x/2)]
    3. Closed forms and values
    4. Non-negative, even, periodic, continuous
    5. Examples

    Layer: Fourier.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations OrderedSquares RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.

From Quince.Analysis Require Import Continuity TrigSeries TrigIdentities Pi.

From Quince.Fourier Require Import TrigIntegrals CircleMeasure.

Local Open Scope hierarchy_scope.

(** * 1. The kernels *)

Definition dirichlet (N : nat) (x : R) : R
  := / (2 * pi) * (1 + 2 * sum_range (fun k => cos (INR (S k) * x)) N).

Definition fejer_kernel (N : nat) (x : R) : R
  := / INR (S N) * sum_range (fun k => dirichlet k x) (S N).

Lemma sum_range_succ_r (f : nat -> R) (n : nat)
  : sum_range f (S n) = sum_range f n + f n.
Proof. reflexivity. Qed.

Lemma sum_range_congr_R (f g : nat -> R) (e : forall k, f k = g k) (n : nat)
  : sum_range f n = sum_range g n.
Proof.
  induction n as [| n IH]; [reflexivity |].
  rewrite !sum_range_succ_r, IH, e. reflexivity.
Qed.

Lemma sum_range_of_zero (n : nat) : sum_range (fun _ : nat => 0 : R) n = 0.
Proof.
  induction n as [| n IH]; [reflexivity |].
  rewrite sum_range_succ_r, IH. ring_paths.
Qed.

Section Kernels.

  Context `{ExcludedMiddle}.

  (** * 2. Multiplying by [sin (x/2)] *)

  Lemma one_minus_cos (x : R) : 1 - cos x = 2 * (sin (x / 2) * sin (x / 2)).
  Proof.
    pose proof Rlt_0_2.
    assert (e : x = x / 2 + x / 2) by field_lra.
    pose proof (snd (sin_cos_plus (x / 2) (x / 2))) as c.
    rewrite <- e in c.
    pose proof (sin2_cos2 (x / 2)) as s.
    rewrite c. refine (ap (fun t => t - _) s^ @ _). ring_paths.
  Qed.

  Lemma dirichlet_sum_sin (N : nat) (x : R)
    : sin (x / 2) * (1 + 2 * sum_range (fun k => cos (INR (S k) * x)) N)
      = sin ((INR N + / 2) * x).
  Proof.
    pose proof Rlt_0_2.
    induction N as [| N IH].
    - assert (e : (INR 0%nat + / 2) * x = x / 2) by (cbn; ring_paths).
      rewrite e. cbn. ring_paths.
    - rewrite sum_range_succ_r.
      pose proof (sin_cos_product (x / 2) (INR (S N) * x)) as p.
      assert (e1 : x / 2 + INR (S N) * x = (INR (S N) + / 2) * x) by ring_paths.
      assert (e2 : x / 2 - INR (S N) * x = - ((INR N + / 2) * x)) by (cbn; field_lra).
      rewrite e1, e2, (fst (sin_cos_neg _)) in p.
      assert (r : sin (x / 2) * (1 + 2 * (sum_range (fun k => cos (INR (S k) * x)) N
                                          + cos (INR (S N) * x)))
                  = sin (x / 2) * (1 + 2 * sum_range (fun k => cos (INR (S k) * x)) N)
                    + 2 * (sin (x / 2) * cos (INR (S N) * x))) by ring_paths.
      rewrite r, IH, p. field_lra.
  Qed.

  Lemma sin_half_sum (n : nat) (x : R)
    : sin (x / 2) * sum_range (fun k => sin ((INR k + / 2) * x)) n = (1 - cos (INR n * x)) / 2.
  Proof.
    pose proof Rlt_0_2.
    induction n as [| n IH].
    - assert (e : INR 0%nat * x = 0) by (cbn; ring_paths).
      rewrite e, cos_0. cbn. ring_paths.
    - rewrite sum_range_succ_r.
      pose proof (sin_sin_product (x / 2) ((INR n + / 2) * x)) as p.
      assert (e1 : x / 2 - (INR n + / 2) * x = - (INR n * x)) by ring_paths.
      assert (e2 : x / 2 + (INR n + / 2) * x = INR (S n) * x) by (cbn; field_lra).
      rewrite e1, e2, (snd (sin_cos_neg _)) in p.
      assert (r : sin (x / 2) * (sum_range (fun k => sin ((INR k + / 2) * x)) n
                                 + sin ((INR n + / 2) * x))
                  = sin (x / 2) * sum_range (fun k => sin ((INR k + / 2) * x)) n
                    + sin (x / 2) * sin ((INR n + / 2) * x)) by ring_paths.
      rewrite r, IH, p. ring_paths.
  Qed.

  Lemma dirichlet_mul_sin (N : nat) (x : R)
    : 2 * pi * sin (x / 2) * dirichlet N x = sin ((INR N + / 2) * x).
  Proof.
    pose proof two_pi_pos.
    rewrite <- dirichlet_sum_sin. unfold dirichlet.
    assert (r : forall s a : R, 2 * pi * s * (/ (2 * pi) * a) = (/ (2 * pi) * (2 * pi)) * (s * a))
      by (intros; ring_paths).
    rewrite r, (Rinv_l_left _ (Rlt_neq _ two_pi_pos)). ring_paths.
  Qed.

  Lemma sum_dirichlet_square (n : nat) (x : R)
    : 2 * pi * (sin (x / 2) * sin (x / 2)) * sum_range (fun k => dirichlet k x) n
      = (1 - cos (INR n * x)) / 2.
  Proof.
    rewrite <- sin_half_sum.
    induction n as [| n IH].
    - cbn. ring_paths.
    - rewrite !sum_range_succ_r, <- dirichlet_mul_sin.
      assert (r : forall a b s : R,
                 2 * pi * (s * s) * (a + b) = 2 * pi * (s * s) * a + s * (2 * pi * s * b))
        by (intros; ring_paths).
      rewrite r, IH. ring_paths.
  Qed.

  Lemma sum_dirichlet_sin (N : nat) (x : R)
    : 2 * pi * (sin (x / 2) * sin (x / 2)) * sum_range (fun k => dirichlet k x) (S N)
      = sin (INR (S N) * (x / 2)) * sin (INR (S N) * (x / 2)).
  Proof.
    pose proof Rlt_0_2.
    rewrite sum_dirichlet_square, one_minus_cos.
    assert (e : INR (S N) * x / 2 = INR (S N) * (x / 2)) by ring_paths.
    rewrite e. field_lra.
  Qed.

  (** * 3. Closed forms and values *)

  Theorem dirichlet_closed (N : nat) (x : R) (hx : sin (x / 2) <> 0)
    : dirichlet N x = sin ((INR N + / 2) * x) / (2 * pi * sin (x / 2)).
  Proof.
    pose proof pi_pos. pose proof Rlt_0_2.
    rewrite <- dirichlet_mul_sin.
    field_paths; repeat first [ split | apply Rlt_Req_neq'; assumption
                              | intros r; elim (hx (Req_paths _ _ r)) ].
  Qed.

  Theorem fejer_closed (N : nat) (x : R) (hx : sin (x / 2) <> 0)
    : fejer_kernel N x
      = sin (INR (S N) * (x / 2)) * sin (INR (S N) * (x / 2))
        / (2 * pi * INR (S N) * (sin (x / 2) * sin (x / 2))).
  Proof.
    pose proof pi_pos. pose proof Rlt_0_2. pose proof (INR_S_pos N).
    rewrite <- sum_dirichlet_sin. unfold fejer_kernel.
    field_paths; repeat first [ split | apply Rlt_Req_neq'; assumption
                              | intros r; elim (hx (Req_paths _ _ r)) ].
  Qed.

  Lemma sum_range_one (n : nat) : sum_range (fun _ => 1) n = INR n.
  Proof.
    induction n as [| n IH]; [reflexivity |].
    rewrite sum_range_succ_r, IH. cbn. ring_paths.
  Qed.

  Lemma sin_cos_INR_of_zero (x : R) (hx : sin (x / 2) = 0) (k : nat)
    : (sin (INR k * x) = 0) * (cos (INR k * x) = 1).
  Proof.
    assert (c : cos x = 1).
    { pose proof (one_minus_cos x) as e. rewrite hx in e.
      assert (z : 1 - cos x = 0) by (rewrite e; ring_paths).
      refine ((_ : cos x = 1 - (1 - cos x)) @ _); [ring_paths | rewrite z; ring_paths]. }
    assert (s : sin x = 0).
    { apply square_zero. pose proof (sin2_cos2 x) as e. rewrite c in e.
      refine ((_ : sin x * sin x = sin x * sin x + 1 * 1 - 1) @ _); [ring_paths |].
      rewrite e. ring_paths. }
    induction k as [| k [IHs IHc]].
    - assert (e : INR 0%nat * x = 0) by (cbn; ring_paths).
      rewrite e. exact (sin_0, cos_0).
    - assert (e : INR (S k) * x = INR k * x + x) by (cbn; ring_paths).
      rewrite e, (fst (sin_cos_plus _ _)), (snd (sin_cos_plus _ _)), IHs, IHc, s, c.
      split; ring_paths.
  Qed.

  Lemma dirichlet_of_zero (x : R) (hx : sin (x / 2) = 0) (N : nat)
    : dirichlet N x = / (2 * pi) * (1 + 2 * INR N).
  Proof.
    unfold dirichlet.
    rewrite (sum_range_congr_R _ (fun _ => 1) (fun k => snd (sin_cos_INR_of_zero x hx (S k)))).
    rewrite sum_range_one. reflexivity.
  Qed.

  Lemma sum_dirichlet_of_zero (x : R) (hx : sin (x / 2) = 0) (n : nat)
    : sum_range (fun k => dirichlet k x) n = / (2 * pi) * (INR n * INR n).
  Proof.
    induction n as [| n IH].
    - cbn. ring_paths.
    - rewrite sum_range_succ_r, IH, (dirichlet_of_zero x hx). cbn. ring_paths.
  Qed.

  Theorem fejer_of_zero (N : nat) (x : R) (hx : sin (x / 2) = 0)
    : fejer_kernel N x = INR (S N) / (2 * pi).
  Proof.
    pose proof pi_pos. pose proof Rlt_0_2. pose proof (INR_S_pos N).
    unfold fejer_kernel. rewrite (sum_dirichlet_of_zero x hx). field_lra.
  Qed.

  Corollary fejer_zero (N : nat) : fejer_kernel N 0 = INR (S N) / (2 * pi).
  Proof.
    apply fejer_of_zero.
    assert (e : (0 : R) / 2 = 0) by ring_paths.
    rewrite e. exact sin_0.
  Qed.

  (** * 4. Non-negative, even, periodic, continuous *)

  Lemma sin_half_square_pos (x : R) (hx : sin (x / 2) <> 0)
    : 0 < sin (x / 2) * sin (x / 2).
  Proof.
    destruct (Rle_lt_dec (sin (x / 2) * sin (x / 2)) 0) as [l | l]; [| exact l].
    elim (hx (square_zero _ (Rle_antisym _ _ l (square_nonneg _)))).
  Qed.

  Lemma sum_dirichlet_nonneg (N : nat) (x : R)
    : 0 ≤ sum_range (fun k => dirichlet k x) (S N).
  Proof.
    pose proof two_pi_pos as hp.
    destruct (LEM (sin (x / 2) = 0) _) as [z | nz].
    - rewrite (sum_dirichlet_of_zero x z).
      exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rinv_pos _ hp)) (square_nonneg _)).
    - refine (nonneg_of_mult_pos_l (2 * pi * (sin (x / 2) * sin (x / 2))) _ _ _).
      + exact (Rmult_lt_0_compat _ _ hp (sin_half_square_pos x nz)).
      + rewrite sum_dirichlet_sin. exact (square_nonneg _).
  Qed.

  Theorem fejer_nonneg (N : nat) (x : R) : 0 ≤ fejer_kernel N x.
  Proof.
    exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos N)))
             (sum_dirichlet_nonneg N x)).
  Qed.

  Lemma dirichlet_even (N : nat) (x : R) : dirichlet N (- x) = dirichlet N x.
  Proof.
    unfold dirichlet. do 3 apply ap. apply sum_range_congr_R. intros k.
    assert (e : INR (S k) * - x = - (INR (S k) * x)) by ring_paths.
    rewrite e. exact (snd (sin_cos_neg _)).
  Qed.

  Theorem fejer_even (N : nat) (x : R) : fejer_kernel N (- x) = fejer_kernel N x.
  Proof.
    unfold fejer_kernel. apply ap. apply sum_range_congr_R. intros k. exact (dirichlet_even k x).
  Qed.

  Lemma cos_add_INR_two_pi (k : nat) (y : R) : cos (y + INR k * (2 * pi)) = cos y.
  Proof.
    induction k as [| k IH].
    - apply ap. cbn. ring_paths.
    - assert (e : y + INR (S k) * (2 * pi) = y + INR k * (2 * pi) + 2 * pi) by (cbn; ring_paths).
      rewrite e, (snd (sin_cos_two_pi _)). exact IH.
  Qed.

  Lemma dirichlet_periodic (N : nat) (x : R) : dirichlet N (x + 2 * pi) = dirichlet N x.
  Proof.
    unfold dirichlet. do 3 apply ap. apply sum_range_congr_R. intros k.
    assert (e : INR (S k) * (x + 2 * pi) = INR (S k) * x + INR (S k) * (2 * pi)) by ring_paths.
    rewrite e. exact (cos_add_INR_two_pi _ _).
  Qed.

  Theorem fejer_periodic (N : nat) (x : R) : fejer_kernel N (x + 2 * pi) = fejer_kernel N x.
  Proof.
    unfold fejer_kernel. apply ap. apply sum_range_congr_R. intros k. exact (dirichlet_periodic k x).
  Qed.

End Kernels.

Lemma continuity_pt_sum_range (f : nat -> R -> R) (n : nat) (x : R)
  (h : forall k, continuity_pt (f k) x)
  : continuity_pt (fun y => sum_range (fun k => f k y) n) x.
Proof.
  induction n as [| n IH].
  - exact (continuity_pt_const 0 x).
  - exact (continuity_pt_plus _ _ x IH (h n)).
Qed.

Lemma continuity_pt_dirichlet (N : nat) (x : R) : continuity_pt (dirichlet N) x.
Proof.
  apply continuity_pt_scal, continuity_pt_plus; [apply continuity_pt_const |].
  apply continuity_pt_scal, continuity_pt_sum_range. intros k.
  exact (continuity_pt_cos_freq _ x).
Qed.

Lemma continuity_pt_fejer (N : nat) (x : R) : continuity_pt (fejer_kernel N) x.
Proof.
  apply continuity_pt_scal.
  apply (continuity_pt_sum_range (fun k => dirichlet k)). intros k.
  exact (continuity_pt_dirichlet k x).
Qed.

(** * 5. Examples *)

Example dirichlet_zero_at (x : R) : dirichlet 0%nat x = / (2 * pi) * (1 + 2 * 0) := idpath.

Example dirichlet_one_at (x : R)
  : dirichlet 1%nat x = / (2 * pi) * (1 + 2 * (0 + cos (INR 1%nat * x)))
  := idpath.

Example fejer_kernel_zero_at (x : R) : fejer_kernel 0%nat x = / INR 1%nat * (0 + dirichlet 0%nat x)
  := idpath.

Example fejer_kernel_one_at (x : R)
  : fejer_kernel 1%nat x = / INR 2%nat * (0 + dirichlet 0%nat x + dirichlet 1%nat x)
  := idpath.
