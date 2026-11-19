(** The sample mean minimises the sum of squared errors: for a non-empty
    list of reals, no constant has a smaller sum of squared residuals
    than the sample mean ([mean_minimizes_sse]), and a constant with the
    mean's sum is the mean ([sse_eq_mean]), so the mean is the only
    minimiser.

    Source: Original. The least-squares fact behind StatProofBook P369
    (anova1-ols) and P469 (mean-mse), which has no StatProofBook page
    of its own; reached through the ledger's StatProofBook route (a
    Rocq Stdlib proof kept outside the repository, then the HoTT port).
    Layer: StatsBook.
    License: CC BY-SA 4.0, the license of this directory; see the
    LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory Operations Notations CRingTactic.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.StatsBook Require Import StatsLibList.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem mean_minimizes_sse (l : list R) (c : R)
  : (0 < length l)%nat -> sse (mean l) l ≤ sse c l.
Proof.
  intro H. refine (Rle_rewrite_r (sse_decomp_mean l c H)^ _).
  refine (Rle_rewrite_l _ (Rplus_le_compat_l (sse (mean l) l) 0 _
            (Rle_rewrite_r _ (Rmult_le_pos _ _ (INR_nonneg (length l))
                                (Rle_0_sqr (c - mean l)))))); cring_paths.
Qed.

(** One group: a parameter with the same sum of squared errors as the
    group's mean is the mean. *)
Lemma sse_eq_mean (g : list R) (mu : R)
  : (0 < length g)%nat -> sse mu g = sse (mean g) g -> mu = mean g.
Proof.
  intros Hpos Heq. rewrite (sse_decomp_mean g mu Hpos) in Heq.
  pose proof (INR_length_pos g Hpos) as Hn.
  assert (H0 : INR (length g) * ((mu - mean g) * (mu - mean g)) = 0).
  { refine (_ @ ap (fun s => s - sse (mean g) g) Heq @ _); cring_paths. }
  assert (Hsq : (mu - mean g) * (mu - mean g) = 0).
  { pose (q := (mu - mean g) * (mu - mean g)). change (q = 0).
    refine (_ @ (ap (fun t => t * q) (Rinv_l_left _ (Rlt_neq _ Hn)))^ @ _
            @ ap (fun s => / INR (length g) * s) H0 @ _).
    all: subst q; cring_paths. }
  pose proof (OrderedSquares.square_zero _ Hsq) as Hz.
  refine ((_ @ ap (fun s => s + mean g) Hz) @ _); cring_paths.
Qed.

End Classical.
