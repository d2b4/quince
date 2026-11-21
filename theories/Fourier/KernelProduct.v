(** The trigonometric system's product sums to the Dirichlet kernel: the sum of
    [trig n t * trig n x] over the first [2 N + 1] codes is [dirichlet N (x - t)].

    Original over [Fourier/TrigFunctions] and [Fourier/FejerKernel]. It serves the means of
    Proposition 173 in C. Rodriguez's MIT 18.102 lecture notes by A. Lin (Spring 2021),
    p. 83, read on the rendered page. The proof sums the products of the real system
    directly.

    Contents:
    1. The product sum

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import TrigSeries TrigIdentities Pi Sqrt.
From Quince.Fourier Require Import TrigFunctions FejerKernel.

Local Open Scope hierarchy_scope.

(** * 1. The product sum *)

Lemma trig_half_double (N : nat) : trig_half (N + N)%nat = (N, false).
Proof.
  induction N as [| N IH]; [reflexivity |].
  change (S N + S N)%nat with (S (N + S N))%nat. rewrite nat_add_succ_r.
  cbn [trig_half]. rewrite IH. reflexivity.
Qed.

Section Kernel.

  Lemma trig_even `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat) (x : R)
    : trig (N + N)%nat x = trig_norm N * cos (INR N * x).
  Proof. unfold trig. rewrite trig_half_double. reflexivity. Qed.

  Lemma trig_odd `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat) (x : R)
    : trig (S (N + N))%nat x = / sqrt pi * sin (INR (S N) * x).
  Proof. unfold trig. cbn [trig_half]. rewrite trig_half_double. reflexivity. Qed.

  Lemma cos_freq_difference `{lem : ExcludedMiddle} `{ua : Univalence} (a x t : R)
    : cos (a * (x - t)) = cos (a * t) * cos (a * x) + sin (a * t) * sin (a * x).
  Proof.
    assert (e : a * (x - t) = a * x + - (a * t)) by cring_paths.
    rewrite e, (snd (sin_cos_plus _ _)), (fst (sin_cos_neg _)), (snd (sin_cos_neg _)).
    cring_paths.
  Qed.

  Lemma trig_even_succ `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat) (x : R)
    : trig (S (S (N + N)))%nat x = / sqrt pi * cos (INR (S N) * x).
  Proof. unfold trig. cbn [trig_half]. rewrite trig_half_double. reflexivity. Qed.

  Lemma trig_kernel_sum `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat) (t x : R)
    : sum_range (fun n => trig n t * trig n x) (S (N + N))%nat = dirichlet N (x - t).
  Proof.
    pose proof pi_pos as hpi. pose proof Rlt_0_2.
    induction N as [| N IH].
    - change (0 + trig 0 t * trig 0 x = / (2 * pi) * (1 + 2 * 0)).
      change (0 + / sqrt (2 * pi) * cos (INR 0 * t) * (/ sqrt (2 * pi) * cos (INR 0 * x))
              = / (2 * pi) * (1 + 2 * 0)).
      assert (e : forall y, cos (INR 0 * y) = 1).
      { intros y. refine (ap cos _ @ cos_0). cbn. cring_paths. }
      rewrite e, e.
      pose proof (inv_sqrt_mul (2 * pi) two_pi_pos) as q.
      refine (_ @ ap (fun u => u * 1) q @ _); cring_paths.
    - change (S N + S N)%nat with (S (N + S N))%nat. rewrite nat_add_succ_r.
      rewrite sum_range_succ, sum_range_succ, IH, trig_odd, trig_odd, trig_even_succ, trig_even_succ.
      unfold dirichlet at 1 2. rewrite sum_range_succ, cos_freq_difference.
      pose proof (inv_sqrt_mul pi hpi) as q.
      generalize (sum_range (fun k => cos (INR (S k) * (x - t))) N),
        (sin (INR (S N) * t)), (sin (INR (S N) * x)),
        (cos (INR (S N) * t)), (cos (INR (S N) * x)). intros u st sx ct cx.
      refine ((_ : _ = / (2 * pi) * (1 + 2 * u) + (/ sqrt pi * / sqrt pi) * (st * sx + ct * cx)) @ _).
      + cring_paths.
      + rewrite q. cfield_lra.
  Qed.

End Kernel.
