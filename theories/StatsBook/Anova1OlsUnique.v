(** Ordinary least squares for one-way analysis of variance: the
    group means are the only minimiser of the residual sum of squares
    when every group is non-empty.
    StatProofBook P369 (anova1-ols) finds the estimates by setting the
    derivatives of the residual sum of squares to zero, so its
    estimates are the only stationary point; `StatsBook/Anova1Ols`
    proves that the group means are a minimiser. This file proves,
    over lists of reals, that they are the only one: the residual sum
    of squares at any other parameters is strictly larger, through
    `StatsLibList`'s decomposition `sse c l = sse (mean l) l + n (c - mean l)²`
    in place of the page's derivatives.

    Source: StatProofBook P369 (anova1-ols), "Ordinary least squares for one-way analysis of variance", Joram Soch, 2022-11-06,
    https://statproofbook.github.io/P/anova1-ols.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the uniqueness of the stated estimates); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory Operations Notations.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.StatsBook Require Import StatsLibList MeanMinimizesSse Anova1Ols.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** One group: a parameter with the same sum of squared errors as the
    group's mean is the mean. *)
Lemma sse_eq_mean (g : list R) (mu : R)
  : (0 < length g)%nat -> sse mu g = sse (mean g) g -> mu = mean g.
Proof.
  intros Hpos Heq. rewrite (sse_decomp_mean g mu Hpos) in Heq.
  pose proof (INR_length_pos g Hpos) as Hn.
  assert (H0 : INR (length g) * ((mu - mean g) * (mu - mean g)) = 0).
  { refine (_ @ ap (fun s => s - sse (mean g) g) Heq @ _); ring_paths. }
  assert (Hsq : (mu - mean g) * (mu - mean g) = 0).
  { pose (q := (mu - mean g) * (mu - mean g)). change (q = 0).
    refine (_ @ (ap (fun t => t * q) (Rinv_l_left _ (Rlt_neq _ Hn)))^ @ _
            @ ap (fun s => / INR (length g) * s) H0 @ _).
    all: subst q; ring_paths. }
  pose proof (OrderedSquares.square_zero _ Hsq) as Hz.
  refine ((_ @ ap (fun s => s + mean g) Hz) @ _); ring_paths.
Qed.

(** The residual sum of squares at parameters other than the group
    means is never equal to its value at the means. *)
Theorem anova1_ols_rss_eq (groups : list (list R)) (mus : list R)
  : length groups = length mus
    -> (forall g, InList g groups -> (0 < length g)%nat)
    -> rss groups mus = rss groups (optimal_mus groups)
    -> mus = optimal_mus groups.
Proof.
  revert mus; induction groups as [| g gs IH]; intros [| mu mus] Hlen Hpos Heq.
  - reflexivity.
  - inversion Hlen.
  - inversion Hlen.
  - change (sse mu g + rss gs mus = sse (mean g) g + rss gs (optimal_mus gs)) in Heq.
    pose proof (mean_minimizes_sse g mu (Hpos g (inl idpath))) as H1.
    pose proof (anova1_ols_minimizes_rss gs mus (path_nat_succ _ _ Hlen)
                  (fun g' i => Hpos g' (inr i))) as H2.
    pose proof (OrderedSquares.sub_nonneg_of_le _ _ H1) as D1.
    pose proof (OrderedSquares.sub_nonneg_of_le _ _ H2) as D2.
    assert (Hs : (sse mu g - sse (mean g) g)
                 + (rss gs mus - rss gs (optimal_mus gs)) = 0).
    { refine (_ @ ap (fun s => s - (sse (mean g) g + rss gs (optimal_mus gs))) Heq @ _);
        ring_paths. }
    pose proof (OrderedSquares.nonneg_plus_zero_l _ _ D1 D2 Hs) as E1.
    pose proof (OrderedSquares.nonneg_plus_zero_r _ _ D1 D2 Hs) as E2.
    assert (F1 : sse mu g = sse (mean g) g).
    { refine ((_ @ ap (fun s => s + sse (mean g) g) E1) @ _); ring_paths. }
    assert (F2 : rss gs mus = rss gs (optimal_mus gs)).
    { refine ((_ @ ap (fun s => s + rss gs (optimal_mus gs)) E2) @ _); ring_paths. }
    change (mu :: mus = mean g :: optimal_mus gs).
    rewrite (sse_eq_mean g mu (Hpos g (inl idpath)) F1).
    rewrite (IH mus (path_nat_succ _ _ Hlen) (fun g' i => Hpos g' (inr i)) F2).
    reflexivity.
Qed.

(** P369's estimates are the unique minimiser: parameters at which
    the residual sum of squares is least are the group means. *)
Theorem anova1_ols_unique (groups : list (list R)) (mus : list R)
  : length groups = length mus
    -> (forall g, InList g groups -> (0 < length g)%nat)
    -> (forall mus', length groups = length mus' -> rss groups mus ≤ rss groups mus')
    -> mus = optimal_mus groups.
Proof.
  intros Hlen Hpos Hmin.
  apply (anova1_ols_rss_eq groups mus Hlen Hpos).
  apply Rle_antisym.
  - apply Hmin. unfold optimal_mus. exact (length_list_map _ _)^.
  - exact (anova1_ols_minimizes_rss groups mus Hlen Hpos).
Qed.
