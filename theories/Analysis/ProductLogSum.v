(** Positive products and their logarithms. For a sequence of positive
    reals, the products of its first [n] terms converge to a positive
    [l] exactly when the sums of the logarithms of its first [n] terms
    converge to [ln l], by the continuity of [ln] and [exp]. A limit of
    reals bounded below by a positive constant is positive, so products
    bounded below by one converge exactly when their log sums do.
    Example: the constant sequence 1 has products and log sums constant.

    Re-proved from FormalML QLearn/infprod ([series_seq],
    [log_product_iff_sum_logs], [derivable_pt_ln],
    [log_product_iff_product], [is_product_iff_is_log_sum],
    [is_lim_seq_pos], [ex_product_iff_ex_log_sum]; lines 406-480;
    Koundinya Vajjha, Avraham Shinnar, Barry Trager, Vasily Pestun,
    Nathan Fulton; IBM's FormalML project).
    Changes: the sums are [sum_range] over the first [n] terms, matching
    the products, rather than Coquelicot's series; continuity from
    Analysis/Continuity's [continuity_seq] with [continuity_ln] and
    [continuity_exp], so upstream's derivability of [ln] is not needed;
    existence of a limit is a Σ-type with the limit named.

    Contents:
    1. Limits of products and of log sums
    2. Existence
    3. Examples

    Layer: Analysis.

    Provenance: FormalML; module QLearn/infprod (`series_seq`,
    `log_product_iff_sum_logs`, `derivable_pt_ln`, `log_product_iff_product`,
    `is_product_iff_is_log_sum`, `is_lim_seq_pos`,
    `ex_product_iff_ex_log_sum`, lines 406-480 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 2035 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations RangeSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Exp ExpDerivative Ln LnDerivative Continuity Sequences
  LimitOrder InfiniteProduct.
Local Open Scope hierarchy_scope.

Section LogSum.

  Context (a : nat -> R) (h : forall k, 0 < a k).

  Local Notation log_sum n := (sum_range (fun k => ln (a k)) n).

  (** * 1. Limits of products and of log sums *)

  Theorem prod_lim_log_sum `{lem : ExcludedMiddle} `{ua : Univalence} (l : R) (hl : 0 < l)
    : Un_cv (prod_range a) l -> Un_cv (fun n => log_sum n) (ln l).
  Proof.
    intros c. refine (Un_cv_ext _ _ _ (fun n => ln_prod_range a h n) _).
    exact (continuity_seq ln _ l (continuity_ln l hl) c).
  Qed.

  Theorem log_sum_lim_prod `{lem : ExcludedMiddle} `{ua : Univalence} (s : R)
    : Un_cv (fun n => log_sum n) s -> Un_cv (prod_range a) (exp s).
  Proof.
    intros c. refine (Un_cv_ext _ _ _ (fun n => _) (continuity_seq exp _ s (continuity_exp s) c)).
    cbn beta. rewrite exp_sum_range. apply fold_range_ext. intros k _. exact (exp_ln _ (h k)).
  Qed.

  Theorem prod_lim_iff_log_sum `{lem : ExcludedMiddle} `{ua : Univalence} (l : R) (hl : 0 < l)
    : Un_cv (prod_range a) l <-> Un_cv (fun n => log_sum n) (ln l).
  Proof.
    split; [exact (prod_lim_log_sum l hl) |].
    intros c. exact (transport (Un_cv _) (exp_ln l hl) (log_sum_lim_prod _ c)).
  Qed.

  (** * 2. Existence *)

  Lemma lim_pos_lower `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> R) (lb l : R) (hlb : 0 < lb) (b : forall n, lb ≤ u n)
    (c : Un_cv u l) : 0 < l.
  Proof. exact (Rlt_le_trans _ _ _ hlb (Un_cv_ge_const u l lb c b)). Qed.

  Theorem prod_ex_iff_log_sum_ex `{lem : ExcludedMiddle} `{ua : Univalence}
      (lb : R) (hlb : 0 < lb) (b : forall n, lb ≤ prod_range a n)
    : {l : R & Un_cv (prod_range a) l} <-> {s : R & Un_cv (fun n => log_sum n) s}.
  Proof.
    split.
    - intros [l c]. exact (ln l; prod_lim_log_sum l (lim_pos_lower _ lb l hlb b c) c).
    - intros [s c]. exact (exp s; log_sum_lim_prod s c).
  Qed.

End LogSum.

(** * 3. Examples *)

Example log_sum_ones `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : sum_range (fun k => ln ((fun _ : nat => 1) k)) n = 0.
Proof.
  rewrite <- (ln_prod_range (fun _ => 1) (fun _ => Rlt_0_1)). refine (_ @ ln_1). apply ap.
  induction n as [| n IH]; [reflexivity |]. rewrite prod_range_S, IH. exact (Rmult_1_r _).
Qed.
