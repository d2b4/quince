(** Sample statistics over lists of reals: the mean, the sum of squared
    errors about a constant, the centred sum, the shift and mean
    decompositions of the sum of squared errors, and the one-way ANOVA
    sums of squares.

    Source: StatProofBook, definitions shared by the list-based proofs
    in this directory (P4, P369, P370, P377, P273); no single page.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory Operations Notations
  Monoid Ring OrderedRing CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap ListConcat.
From Quince.Reals Require Import Axioms Order Inequalities Archimedean.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The mean and the sum of squared errors *)

Definition mean (l : list R) : R := list_sum l / INR (length l).

Definition sse (c : R) (l : list R) : R
  := list_sum (list_map (fun x => (x - c) * (x - c)) l).

Example mean_single (x : R) : mean (x :: nil) = (x + 0) / (1 + 0) := idpath.
Example sse_nil (c : R) : sse c nil = 0 := idpath.

Definition list_sum_cons (x : R) (l : list R) : list_sum (x :: l) = x + list_sum l
  := idpath.
Definition sse_cons (c x : R) (l : list R)
  : sse c (x :: l) = (x - c) * (x - c) + sse c l
  := idpath.
Definition INR_S (n : nat) : INR (S n) = 1 + INR n := idpath.

Lemma INR_length_pos (l : list R) : (0 < length l)%nat -> 0 < INR (length l).
Proof. exact (INR_lt O (length l)). Qed.

(** * 2. Centred sums *)

Lemma list_sum_map_sub_const (l : list R) (m : R)
  : list_sum (list_map (fun x => x - m) l) = list_sum l - INR (length l) * m.
Proof.
  induction l as [| x l IH]; [change (0 = 0 - 0 * m); cring_paths |].
  cbn [list_map length]. rewrite !list_sum_cons, IH, INR_S. cring_paths.
Qed.

Lemma list_sum_centered_zero (l : list R)
  : (0 < length l)%nat -> list_sum (list_map (fun x => x - mean l) l) = 0.
Proof.
  intro H. pose proof (INR_length_pos l H) as Hn.
  rewrite list_sum_map_sub_const. unfold mean. cfield_lra.
Qed.

(** * 3. Sums of squared errors *)

Lemma sse_app (c : R) (l l' : list R) : sse c (l ++ l') = sse c l + sse c l'.
Proof. unfold sse. rewrite list_map_app. exact (fold_list_app (op := plus) _ _). Qed.

Lemma sse_concat (c : R) (ls : list (list R))
  : sse c (list_concat ls) = list_sum (list_map (sse c) ls).
Proof.
  induction ls as [| l ls IH]; [reflexivity |].
  rewrite list_concat_cons, sse_app, IH. reflexivity.
Qed.

Lemma sse_shift (l : list R) (c m : R)
  : sse c l = sse m l + INR (length l) * (c - m) * (c - m)
              - 2 * (c - m) * list_sum (list_map (fun x => x - m) l).
Proof.
  induction l as [| x l IH];
    [change (0 = 0 + 0 * (c - m) * (c - m) - 2 * (c - m) * 0); cring_paths |].
  cbn [list_map length]. rewrite !sse_cons, !list_sum_cons, IH, INR_S. cring_paths.
Qed.

Lemma sse_decomp_mean (l : list R) (c : R)
  : (0 < length l)%nat
    -> sse c l = sse (mean l) l + INR (length l) * (c - mean l) * (c - mean l).
Proof.
  intro H.
  rewrite (sse_shift l c (mean l)), list_sum_centered_zero; [cring_paths | exact H].
Qed.

(** * 4. One-way ANOVA sums of squares *)

Definition overall_mean (groups : list (list R)) : R := mean (list_concat groups).

Definition total_ss (groups : list (list R)) : R
  := sse (overall_mean groups) (list_concat groups).

Definition within_ss (groups : list (list R)) : R
  := list_sum (list_map (fun g => sse (mean g) g) groups).

Definition between_ss (groups : list (list R)) : R
  := list_sum (list_map (fun g => INR (length g) * (overall_mean groups - mean g)
                                    * (overall_mean groups - mean g)) groups).

Example overall_mean_nil : overall_mean nil = 0 / 0 := idpath.
Example total_ss_nil : total_ss nil = 0 := idpath.
Example within_ss_nil : within_ss nil = 0 := idpath.
Example between_ss_nil : between_ss nil = 0 := idpath.

End Classical.
