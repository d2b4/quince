(** The trigonometric functions on [R]. A code is a pair of a whole number and a
    Boolean: [(k, true)] is [sin ((k + 1) x)/√π], [(k, false)] is [cos (k x)/√π], and
    [(0, false)] is the constant [1/√(2π)], whose normalising factor is the one that
    differs. [trig_half] enumerates the codes without repetition, so [trig] is one
    sequence of functions, and [trig_sum] its combinations. [Fourier/TrigSystem] holds
    their orthonormality.

    Original over [Fourier/CircleMeasure]. S. Axler, Measure, Integration & Real
    Analysis (GTM 282, 2020), author's PDF dated 12 June 2026, 11.1 and the paragraph
    after it, p. 340, states the family. The enumeration follows the
    [trigonometric_set] of L. Paulson's Isabelle AFP entry [Fourier], for its shape.

    Contents:
    1. The codes and their enumeration
    2. The functions
    3. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity TrigSeries TrigBounds Pi Sqrt.
From Quince.Measure Require Import MeasurableMap MeasurableReal Borel.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The codes and their enumeration *)

Definition trig_step (c : nat * Bool) : nat * Bool
  := if snd c then (S (fst c), false) else (fst c, true).

Fixpoint trig_half (n : nat) : nat * Bool
  := match n with
     | O => (O, false)
     | S m => trig_step (trig_half m)
     end.

Lemma trig_step_injective (c d : nat * Bool) (e : trig_step c = trig_step d) : c = d.
Proof.
  destruct c as [a []], d as [b []]; unfold trig_step in e; cbn in e.
  - exact (ap (fun k => (k, true)) (path_nat_succ _ _ (ap fst e))).
  - exact (Empty_rec (false_ne_true (ap snd e))).
  - exact (Empty_rec (true_ne_false (ap snd e))).
  - exact (ap (fun k => (k, false)) (ap fst e)).
Qed.

Lemma trig_step_ne_start (c : nat * Bool) : trig_step c <> (O, false).
Proof.
  destruct c as [a []]; unfold trig_step; cbn; intros e.
  - exact (neq_nat_zero_succ a (ap fst e)^).
  - exact (true_ne_false (ap snd e)).
Qed.

Lemma trig_half_injective (m n : nat) (e : trig_half m = trig_half n) : m = n.
Proof.
  revert n e. induction m as [| m IH]; intros n e; destruct n as [| n].
  - reflexivity.
  - elim (trig_step_ne_start _ e^).
  - elim (trig_step_ne_start _ e).
  - exact (ap S (IH n (trig_step_injective _ _ e))).
Qed.

Section TrigFunctions.

  (** * 2. The functions *)

  Definition trig_norm `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) : R
    := match k with
       | O => / sqrt (2 * pi)
       | S _ => / sqrt pi
       end.

  Definition trig_code `{lem : ExcludedMiddle} `{ua : Univalence} (c : nat * Bool) (x : R) : R
    := if snd c then / sqrt pi * sin (INR (S (fst c)) * x)
       else trig_norm (fst c) * cos (INR (fst c) * x).

  Definition trig `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : R -> R := trig_code (trig_half n).

  Lemma continuity_pt_trig_code `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : nat * Bool) (x : R) : continuity_pt (trig_code c) x.
  Proof.
    destruct c as [a []]; unfold trig_code; cbn;
      apply continuity_pt_scal; [apply continuity_pt_sin_freq | apply continuity_pt_cos_freq].
  Qed.

  Lemma continuity_pt_trig `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (x : R) : continuity_pt (trig n) x.
  Proof. exact (continuity_pt_trig_code _ x). Qed.

  Global Instance measurable_trig `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : IsMeasurableMap (trig n)
    := measurable_of_continuity_pt _ (continuity_pt_trig n).

  (** The trigonometric polynomial with coefficients [a], of the first [M] functions. *)
  Definition trig_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nat -> R) (M : nat) (x : R) : R
    := sum_range (fun n => a n * trig n x) M.

  Lemma continuity_pt_trig_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nat -> R) (M : nat) (x : R)
    : continuity_pt (trig_sum a M) x.
  Proof.
    apply (continuity_pt_sum_range (fun n y => a n * trig n y)). intros k.
    exact (continuity_pt_scal _ _ x (continuity_pt_trig k x)).
  Qed.

  Lemma trig_norm_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) : trig_norm k ≤ / sqrt pi.
  Proof.
    destruct k as [| k]; cbn; [| exact (Rle_refl _)].
    apply (Rinv_le_contravar _ _ (sqrt_lt_pos _ pi_pos)).
    apply (sqrt_le_mono _ _ (Rlt_le_incl _ _ pi_pos)).
    pose proof pi_pos. linarith.
  Qed.

  Lemma trig_norm_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) : 0 ≤ trig_norm k.
  Proof.
    destruct k as [| k]; apply Rlt_le_incl; [exact (inv_sqrt_pos _ two_pi_pos)
                                            | exact (inv_sqrt_pos _ pi_pos)].
  Qed.

  Lemma trig_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (x : R) : Rabs (trig n x) ≤ / sqrt pi.
  Proof.
    unfold trig. destruct (trig_half n) as [a []]; unfold trig_code; cbn; rewrite Rabs_mult.
    - rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (inv_sqrt_pos _ pi_pos))).
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (inv_sqrt_pos _ pi_pos))
                    (sin_abs_le (INR a.+1 * x))) as l.
      exact (transport (fun t => _ ≤ t) (Rmult_1_r _) l).
    - rewrite (Rabs_pos_eq _ (trig_norm_nonneg a)).
      pose proof (Rmult_le_compat_l _ _ _ (trig_norm_nonneg a) (cos_abs_le (INR a * x))) as l.
      exact (Rle_trans _ _ _ (transport (fun t => _ ≤ t) (Rmult_1_r _) l) (trig_norm_bound a)).
  Qed.

End TrigFunctions.

(** * 3. Examples *)

Example trig_half_three : trig_half 3%nat = (1%nat, true) := idpath.

Example trig_half_four : trig_half 4%nat = (2%nat, false) := idpath.

Example trig_step_at (k : nat) : trig_step (k, true) = (S k, false) := idpath.

Example trig_norm_at `{lem : ExcludedMiddle} `{ua : Univalence}
    : trig_norm 1%nat = / sqrt pi := idpath.

Example trig_zero_at `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : trig 0%nat x = / sqrt (2 * pi) * cos (INR 0%nat * x)
  := idpath.

Example trig_one_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : trig 1%nat x = / sqrt pi * sin (INR 1%nat * x)
  := idpath.

Example trig_two_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : trig 2%nat x = / sqrt pi * cos (INR 1%nat * x)
  := idpath.

Example trig_code_at `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (x : R)
  : trig_code (k, true) x = / sqrt pi * sin (INR (S k) * x)
  := idpath.

Example trig_sum_one_at `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (x : R)
  : trig_sum a 1%nat x = 0 + a 0%nat * trig 0%nat x := idpath.
