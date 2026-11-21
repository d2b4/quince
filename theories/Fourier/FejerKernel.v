(** The Dirichlet and Fejér kernels on [R]. [dirichlet N x] is
    [(1 + 2 Σ_{k<N} cos ((k + 1) x))/(2π)] and [fejer_kernel N x] is the mean of
    [dirichlet 0, …, dirichlet N]. Multiplying by [sin (x/2)] telescopes both,
    which gives their closed forms where [sin (x/2) ≠ 0], and [(N + 1)/(2π)] for
    the Fejér kernel where [sin (x/2) = 0]. [Fourier/KernelProperties] holds what
    follows of its shape, [Fourier/FejerIntegral] its integral and tail.

    Original over [Fourier/TrigIntegrals]. In C. Rodriguez's MIT 18.102 lecture
    notes by A. Lin (Spring 2021, complete notes from OCW), read on the rendered
    pages, [dirichlet_closed] with [dirichlet_of_zero] is the closed form of
    Proposition 170 (p. 81), and [fejer_closed] with [fejer_zero] that of
    Proposition 173 (lecture of April 15, p. 83). The notes reach the kernels as
    geometric sums of [e^{inx}]; here they are sums of cosines, and the proofs
    multiply by [sin (x/2)] rather than following theirs.

    Contents:
    1. The kernels
    2. Multiplying by [sin (x/2)]
    3. Closed forms and values
    4. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations OrderedSquares RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Analysis Require Import TrigSeries TrigIdentities Pi.
From Quince.Fourier Require Import TrigIntegrals.

Local Open Scope hierarchy_scope.

(** * 1. The kernels *)

Definition dirichlet `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat) (x : R) : R
  := / (2 * pi) * (1 + 2 * sum_range (fun k => cos (INR (S k) * x)) N).

Definition fejer_kernel `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat) (x : R) : R
  := / INR (S N) * sum_range (fun k => dirichlet k x) (S N).

Section Kernels.

  (** * 2. Multiplying by [sin (x/2)] *)

  Lemma one_minus_cos `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : 1 - cos x = 2 * (sin (x / 2) * sin (x / 2)).
  Proof.
    pose proof Rlt_0_2.
    assert (e : x = x / 2 + x / 2) by cfield_lra.
    pose proof (snd (sin_cos_plus (x / 2) (x / 2))) as c.
    rewrite <- e in c.
    pose proof (sin2_cos2 (x / 2)) as s.
    rewrite c. refine (ap (fun t => t - _) s^ @ _). cring_paths.
  Qed.

  Lemma dirichlet_sum_sin `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat) (x : R)
    : sin (x / 2) * (1 + 2 * sum_range (fun k => cos (INR (S k) * x)) N)
      = sin ((INR N + / 2) * x).
  Proof.
    pose proof Rlt_0_2.
    induction N as [| N IH].
    - assert (e : (INR 0%nat + / 2) * x = x / 2) by (cbn; cring_paths).
      rewrite e. cbn. cring_paths.
    - rewrite sum_range_succ.
      pose proof (sin_cos_product (x / 2) (INR (S N) * x)) as p.
      assert (e1 : x / 2 + INR (S N) * x = (INR (S N) + / 2) * x) by cring_paths.
      assert (e2 : x / 2 - INR (S N) * x = - ((INR N + / 2) * x)) by (cbn; cfield_lra).
      rewrite e1, e2, (fst (sin_cos_neg _)) in p.
      assert (r : sin (x / 2) * (1 + 2 * (sum_range (fun k => cos (INR (S k) * x)) N
                                          + cos (INR (S N) * x)))
                  = sin (x / 2) * (1 + 2 * sum_range (fun k => cos (INR (S k) * x)) N)
                    + 2 * (sin (x / 2) * cos (INR (S N) * x))) by cring_paths.
      rewrite r, IH, p. cfield_lra.
  Qed.

  Lemma sin_half_sum `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (x : R)
    : sin (x / 2) * sum_range (fun k => sin ((INR k + / 2) * x)) n = (1 - cos (INR n * x)) / 2.
  Proof.
    pose proof Rlt_0_2.
    induction n as [| n IH].
    - assert (e : INR 0%nat * x = 0) by (cbn; cring_paths).
      rewrite e, cos_0. cbn. cring_paths.
    - rewrite sum_range_succ.
      pose proof (sin_sin_product (x / 2) ((INR n + / 2) * x)) as p.
      assert (e1 : x / 2 - (INR n + / 2) * x = - (INR n * x)) by cring_paths.
      assert (e2 : x / 2 + (INR n + / 2) * x = INR (S n) * x) by (cbn; cfield_lra).
      rewrite e1, e2, (snd (sin_cos_neg _)) in p.
      assert (r : sin (x / 2) * (sum_range (fun k => sin ((INR k + / 2) * x)) n
                                 + sin ((INR n + / 2) * x))
                  = sin (x / 2) * sum_range (fun k => sin ((INR k + / 2) * x)) n
                    + sin (x / 2) * sin ((INR n + / 2) * x)) by cring_paths.
      rewrite r, IH, p. cring_paths.
  Qed.

  Lemma dirichlet_mul_sin `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat) (x : R)
    : 2 * pi * sin (x / 2) * dirichlet N x = sin ((INR N + / 2) * x).
  Proof.
    pose proof two_pi_pos.
    rewrite <- dirichlet_sum_sin. unfold dirichlet.
    assert (r : forall s a : R, 2 * pi * s * (/ (2 * pi) * a) = (/ (2 * pi) * (2 * pi)) * (s * a))
      by (intros; cring_paths).
    rewrite r, (Rinv_l_left _ (Rlt_neq _ two_pi_pos)). cring_paths.
  Qed.

  Lemma sum_dirichlet_square `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (x : R)
    : 2 * pi * (sin (x / 2) * sin (x / 2)) * sum_range (fun k => dirichlet k x) n
      = (1 - cos (INR n * x)) / 2.
  Proof.
    rewrite <- sin_half_sum.
    induction n as [| n IH].
    - cbn. cring_paths.
    - rewrite !sum_range_succ, <- dirichlet_mul_sin.
      assert (r : forall a b s : R,
                 2 * pi * (s * s) * (a + b) = 2 * pi * (s * s) * a + s * (2 * pi * s * b))
        by (intros; cring_paths).
      rewrite r, IH. cring_paths.
  Qed.

  Lemma sum_dirichlet_sin `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat) (x : R)
    : 2 * pi * (sin (x / 2) * sin (x / 2)) * sum_range (fun k => dirichlet k x) (S N)
      = sin (INR (S N) * (x / 2)) * sin (INR (S N) * (x / 2)).
  Proof.
    pose proof Rlt_0_2.
    rewrite sum_dirichlet_square, one_minus_cos.
    assert (e : INR (S N) * x / 2 = INR (S N) * (x / 2)) by cring_paths.
    rewrite e. cfield_lra.
  Qed.

  (** * 3. Closed forms and values *)

  Theorem dirichlet_closed `{lem : ExcludedMiddle} `{ua : Univalence}
      (N : nat) (x : R) (hx : sin (x / 2) <> 0)
    : dirichlet N x = sin ((INR N + / 2) * x) / (2 * pi * sin (x / 2)).
  Proof.
    pose proof pi_pos. pose proof Rlt_0_2.
    rewrite <- dirichlet_mul_sin.
    cfield_paths; repeat first [ split | apply Rlt_neq; assumption
                              | intros r; elim (hx r) ].
  Qed.

  Theorem fejer_closed `{lem : ExcludedMiddle} `{ua : Univalence}
      (N : nat) (x : R) (hx : sin (x / 2) <> 0)
    : fejer_kernel N x
      = sin (INR (S N) * (x / 2)) * sin (INR (S N) * (x / 2))
        / (2 * pi * INR (S N) * (sin (x / 2) * sin (x / 2))).
  Proof.
    pose proof pi_pos. pose proof Rlt_0_2. pose proof (INR_S_pos N).
    rewrite <- sum_dirichlet_sin. unfold fejer_kernel.
    cfield_paths; repeat first [ split | apply Rlt_neq; assumption
                              | intros r; elim (hx r) ].
  Qed.

  Lemma sin_cos_INR_of_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (hx : sin (x / 2) = 0) (k : nat)
    : (sin (INR k * x) = 0) * (cos (INR k * x) = 1).
  Proof.
    assert (c : cos x = 1).
    { pose proof (one_minus_cos x) as e. rewrite hx in e.
      assert (z : 1 - cos x = 0) by (rewrite e; cring_paths).
      refine ((_ : cos x = 1 - (1 - cos x)) @ _); [cring_paths | rewrite z; cring_paths]. }
    assert (s : sin x = 0).
    { apply square_zero. pose proof (sin2_cos2 x) as e. rewrite c in e.
      refine ((_ : sin x * sin x = sin x * sin x + 1 * 1 - 1) @ _); [cring_paths |].
      rewrite e. cring_paths. }
    induction k as [| k [IHs IHc]].
    - assert (e : INR 0%nat * x = 0) by (cbn; cring_paths).
      rewrite e. exact (sin_0, cos_0).
    - assert (e : INR (S k) * x = INR k * x + x) by (cbn; cring_paths).
      rewrite e, (fst (sin_cos_plus _ _)), (snd (sin_cos_plus _ _)), IHs, IHc, s, c.
      split; cring_paths.
  Qed.

  Lemma dirichlet_of_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (hx : sin (x / 2) = 0) (N : nat)
    : dirichlet N x = / (2 * pi) * (1 + 2 * INR N).
  Proof.
    unfold dirichlet.
    rewrite (sum_range_ext _ (fun _ => 1) _ (fun k _ => snd (sin_cos_INR_of_zero x hx (S k)))).
    rewrite sum_range_const, <- INR_of_nat, Rmult_1_r. reflexivity.
  Qed.

  Lemma sum_dirichlet_of_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (hx : sin (x / 2) = 0) (n : nat)
    : sum_range (fun k => dirichlet k x) n = / (2 * pi) * (INR n * INR n).
  Proof.
    induction n as [| n IH].
    - cbn. cring_paths.
    - rewrite sum_range_succ, IH, (dirichlet_of_zero x hx). cbn. cring_paths.
  Qed.

  Theorem fejer_of_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (N : nat) (x : R) (hx : sin (x / 2) = 0)
    : fejer_kernel N x = INR (S N) / (2 * pi).
  Proof.
    pose proof pi_pos. pose proof Rlt_0_2. pose proof (INR_S_pos N).
    unfold fejer_kernel. rewrite (sum_dirichlet_of_zero x hx). cfield_lra.
  Qed.

  Corollary fejer_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (N : nat) : fejer_kernel N 0 = INR (S N) / (2 * pi).
  Proof.
    apply fejer_of_zero.
    assert (e : (0 : R) / 2 = 0) by cring_paths.
    rewrite e. exact sin_0.
  Qed.

End Kernels.

(** * 4. Examples *)

Example dirichlet_zero_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : dirichlet 0%nat x = / (2 * pi) * (1 + 2 * 0) := idpath.

Example dirichlet_one_at `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : dirichlet 1%nat x = / (2 * pi) * (1 + 2 * (0 + cos (INR 1%nat * x)))
  := idpath.

Example fejer_kernel_zero_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : fejer_kernel 0%nat x = / INR 1%nat * (0 + dirichlet 0%nat x)
  := idpath.

Example fejer_kernel_one_at `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : fejer_kernel 1%nat x = / INR 2%nat * (0 + dirichlet 0%nat x + dirichlet 1%nat x)
  := idpath.
