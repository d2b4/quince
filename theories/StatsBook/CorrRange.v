(** Correlation always falls between -1 and +1.
    StatProofBook P300 (corr-range).
    -1 <= rho(X,Y) <= 1.
    The last step of the page's proof: for a real rho with
    0 <= 2 + 2 rho and 0 <= 2 - 2 rho, -1 <= rho <= 1. The variance of
    X / sigma_X ± Y / sigma_Y, which gives 0 <= 2 ± 2 rho, is not
    computed here.

    Source: StatProofBook P300 (corr-range), "Correlation always falls
    between -1 and +1", Joram Soch, 2021-12-14,
    https://statproofbook.github.io/P/corr-range.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a step of the stated theorem's proof); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem corr_range : forall rho : R,
  0 ≤ 2 + 2 * rho ->
  0 ≤ 2 - 2 * rho ->
  (neg 1 ≤ rho) * (rho ≤ 1).
Proof.
  intros rho H1 H2.
  split.
  - (* neg 1 ≤ rho *)
    destruct (Rle_lt_dec (neg 1) rho) as [H | Hneg].
    + exact H.
    + (* rho < neg 1 *)
      pose proof (Rmult_lt_compat_l 2 rho (neg 1) Rlt_0_2 Hneg) as Hm.
      assert (Hm' : 2 * rho < neg 2).
      { assert (p : 2 * neg 1 = neg 2) by cring_paths. rewrite <- p. exact Hm. }
      pose proof (Rplus_lt_compat_l 2 (2 * rho) (neg 2) Hm') as Ha.
      assert (Ha' : 2 + 2 * rho < 0).
      { assert (p : 2 + neg 2 = 0) by cring_paths. rewrite <- p. exact Ha. }
      exact (Empty_rec (Rlt_not_le (2 + 2 * rho) 0 Ha' H1)).
  - (* rho ≤ 1 *)
    destruct (Rle_lt_dec rho 1) as [H | Hneg].
    + exact H.
    + (* 1 < rho *)
      pose proof (Rmult_lt_compat_l 2 1 rho Rlt_0_2 Hneg) as Hm.
      assert (Hm' : 2 < 2 * rho).
      { assert (p : 2 * 1 = 2) by cring_paths.
        exact (transport (fun w => w < 2 * rho) p Hm). }
      pose proof (Rplus_lt_compat_l (neg (2 * rho)) 2 (2 * rho) Hm') as Ha.
      assert (Ha' : 2 - 2 * rho < 0).
      { assert (pA : neg (2 * rho) + 2 = 2 - 2 * rho) by cring_paths.
        assert (pB : neg (2 * rho) + 2 * rho = 0) by cring_paths.
        rewrite <- pA. rewrite <- pB. exact Ha. }
      exact (Empty_rec (Rlt_not_le (2 - 2 * rho) 0 Ha' H2)).
Qed.

End Classical.
