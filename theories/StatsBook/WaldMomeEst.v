(** Method-of-moments estimates for Wald-distributed data.
    For a sample [y] of size [n], given as [y : nat -> R] read at
    [0, ..., n - 1], with sample mean [ȳ] ([smean], D/mean-samp) and
    unbiased sample variance [v̄] ([svar_unb], D/var-samp), P423's
    estimates are [γ̂ = √(ȳ/v̄)] ([wald_gamma_hat]) and
    [α̂ = √(ȳ³/v̄)] ([wald_alpha_hat]). The page matches [ȳ] and [v̄] to
    the Wald mean [α/γ] and variance [α/γ³] ([wald_mean], [wald_var] of
    StatsBook/WaldMome, which proves the squared forms) and solves for
    [γ] and [α]: any positive [γ], [α] whose moments match are [γ̂]
    ([wald_mome_gamma]) and [α̂] ([wald_mome_alpha]), the latter through
    the page's steps [α = ȳ γ] and [ȳ √(ȳ/v̄) = √(ȳ³/v̄)]
    ([sqrt_mean_cube]). The converse, that [γ̂] and [α̂] match the
    moments whenever [ȳ] and [v̄] are positive ([wald_mome_solves]), is
    not on the page; it shows the estimates exist for such data. The
    Wald distribution itself, and its mean and variance (P/wald-mean,
    P/wald-var), are not formalised: the moments are the formulas.

    Source: StatProofBook P423 (wald-mome), "Method of moments for
    Wald-distributed data", Thomas J. Faulkenberry, 2023-10-30,
    https://statproofbook.github.io/P/wald-mome; with D/mean-samp
    ("Sample mean") and D/var-samp ("Sample variance"), read at commit
    c93146bf.

    Contents:
    1. The estimates
    2. Matching the moments

    Layer: StatsBook.

    Provenance: StatProofBook; module P423 (wald-mome), with D/mean-samp,
    D/var-samp; commit c93146bfb023d90e0f1037d48b88bf354e87494a; 58 upstream
    lines; reproved.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities Derived.
From Quince.Analysis Require Import Sqrt.
From Quince.StatsBook Require Import WaldMome CorrSampZ.
Local Open Scope hierarchy_scope.

(** * 1. The estimates *)

(** P423's [γ̂ = √(ȳ/v̄)]. *)
Definition wald_gamma_hat `{lem : ExcludedMiddle} `{ua : Univalence} (y : nat -> R) (n : nat) : R
  := sqrt (smean y n / svar_unb y n).

Example wald_gamma_hat_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (y : nat -> R) (n : nat)
  : wald_gamma_hat y n = sqrt (smean y n / svar_unb y n) := idpath.

(** P423's [α̂ = √(ȳ³/v̄)]. *)
Definition wald_alpha_hat `{lem : ExcludedMiddle} `{ua : Univalence} (y : nat -> R) (n : nat) : R
  := sqrt (smean y n * smean y n * smean y n / svar_unb y n).

Example wald_alpha_hat_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (y : nat -> R) (n : nat)
  : wald_alpha_hat y n
    = sqrt (smean y n * smean y n * smean y n / svar_unb y n) := idpath.

(** P423's step [ȳ √(ȳ/v̄) = √(ȳ²) √(ȳ/v̄) = √(ȳ³/v̄)]. *)
Lemma sqrt_mean_cube `{lem : ExcludedMiddle} `{ua : Univalence} (m v : R) : 0 < m -> 0 < v ->
  m * sqrt (m / v) = sqrt (m * m * m / v).
Proof.
  intros hm hv.
  refine (ap (fun a => a * sqrt (m / v))
             (sqrt_square m (Rlt_le_incl _ _ hm))^ @ _).
  rewrite <- (sqrt_mult _ _ (Rmult_lt_0_compat _ _ hm hm) (Rdiv_pos _ _ hm hv)).
  apply ap. cfield_lra.
Qed.

(** * 2. Matching the moments *)

(** P423, [γ]: matching moments force [γ = √(ȳ/v̄)]. *)
Theorem wald_mome_gamma `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : nat -> R) (n : nat) (gamma alpha : R)
  : 0 < gamma -> 0 < alpha ->
    smean y n = wald_mean gamma alpha -> svar_unb y n = wald_var gamma alpha ->
    gamma = wald_gamma_hat y n.
Proof.
  intros hg ha em ev. unfold wald_gamma_hat. rewrite em, ev.
  symmetry. apply sqrt_unique.
  - exact (Rlt_le_incl _ _ hg).
  - symmetry. exact (wald_mome_gamma_sq gamma alpha hg ha).
Qed.

(** P423, [α]: matching moments force [α = ȳ γ = √(ȳ³/v̄)]. *)
Theorem wald_mome_alpha `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : nat -> R) (n : nat) (gamma alpha : R)
  : 0 < gamma -> 0 < alpha ->
    smean y n = wald_mean gamma alpha -> svar_unb y n = wald_var gamma alpha ->
    alpha = wald_alpha_hat y n.
Proof.
  intros hg ha em ev.
  assert (hm : 0 < smean y n) by (rewrite em; exact (Rdiv_pos _ _ ha hg)).
  assert (hv : 0 < svar_unb y n).
  { rewrite ev. apply (Rdiv_pos _ _ ha).
    exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hg hg) hg). }
  assert (e : alpha = smean y n * gamma).
  { rewrite em. unfold wald_mean. cfield_lra. }
  rewrite e, (wald_mome_gamma y n gamma alpha hg ha em ev).
  exact (sqrt_mean_cube _ _ hm hv).
Qed.

(** The converse, not on the page: for positive [ȳ] and [v̄] the
    estimates match the moments. *)
Theorem wald_mome_solves `{lem : ExcludedMiddle} `{ua : Univalence} (y : nat -> R) (n : nat)
  : 0 < smean y n -> 0 < svar_unb y n ->
    (wald_mean (wald_gamma_hat y n) (wald_alpha_hat y n) = smean y n)
    * (wald_var (wald_gamma_hat y n) (wald_alpha_hat y n) = svar_unb y n).
Proof.
  intros hm hv. unfold wald_alpha_hat, wald_gamma_hat.
  rewrite <- (sqrt_mean_cube _ _ hm hv).
  pose proof (sqrt_lt_pos _ (Rdiv_pos _ _ hm hv)) as hg.
  pose proof (sqrt_sqrt _ (Rlt_le_incl _ _ (Rdiv_pos _ _ hm hv))) as e.
  set (g := sqrt (smean y n / svar_unb y n)) in *. unfold wald_mean, wald_var.
  split.
  - cfield_lra.
  - assert (e2 : smean y n * g / (g * g * g) = smean y n / (g * g))
      by cfield_lra.
    rewrite e2, e. cfield_lra.
Qed.
