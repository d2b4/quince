(** The corrected AIC converges to the AIC as the sample size grows.
    AICc = AIC + 2 k (k + 1) / (n - k - 1); the denominator is written
    with the sample size offset by k + 2, so the sequence is total, and
    the corrected values tend to the AIC in the sense of `Un_cv`.
    StatProofBook P316 (aicc-aic).

    Source: StatProofBook P316 (aicc-aic), "Corrected Akaike information criterion converges to uncorrected Akaike information criterion when infinite data are available", Joram Soch, 2022-03-18,
    https://statproofbook.github.io/P/aicc-aic.
    Layer: StatsBook.
    Provenance: StatProofBook; module P316 (aicc-aic); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 141 upstream lines; reproved.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder.
Local Open Scope hierarchy_scope.

(** The correction term for k parameters. *)
Definition aicc_correction (k : nat) : R := 2 * INR k * (INR k + 1).

(** The offset keeping the denominator positive for every n. *)
Definition denom_offset (k : nat) : nat := S (S k).

(** The corrected AIC as a function of the (offset) sample size n. *)
Definition aicc_seq `{lem : ExcludedMiddle} `{ua : Univalence} (aic : R) (k : nat) (n : nat) : R :=
  aic + aicc_correction k / INR (n + denom_offset k)%nat.

Example aicc_correction_unfold (k : nat)
  : aicc_correction k = 2 * INR k * (INR k + 1) := idpath.
Example denom_offset_O : denom_offset O = S (S O) := idpath.
Example aicc_seq_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (aic : R) (k n : nat)
  : aicc_seq aic k n = aic + aicc_correction k / INR (n + denom_offset k)%nat
  := idpath.

(** The reciprocal of the offset sample size tends to zero. *)
Lemma Un_cv_inv_INR_offset `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat)
  : Un_cv (fun n => / INR (n + denom_offset k)%nat) 0.
Proof.
  refine (Un_cv_ext _ _ _ _
            (Un_cv_shift (fun n => / INR (S n)) 0 (S k) Un_cv_inv_INR)).
  intro n. exact (ap (fun m => / INR m) (nat_add_succ_r n (S k))^).
Qed.

Theorem aicc_converges_to_aic `{lem : ExcludedMiddle} `{ua : Univalence}
  (aic : R) (k : nat) : Un_cv (aicc_seq aic k) aic.
Proof.
  pose proof (CV_plus _ _ _ _ (Un_cv_const aic)
               (CV_scal (aicc_correction k) _ _ (Un_cv_inv_INR_offset k))) as H.
  refine (transport (Un_cv (aicc_seq aic k)) _ H). cring_paths.
Qed.
