(** Darboux sums of a sum of functions: a lower sum of [f] and a lower
    sum of [g], on two different partitions of [a, b], add to a lower
    sum of [f + g]; the same for upper sums. The proof walks the
    partition of [f]: on each of its pieces [f] is above a constant,
    the lower sum of [g] is split at the end of the piece, and the
    constant is added to every constant of [g] there. Upper sums follow
    by negation.

    Original; nothing is copied.

    Contents:
    1. Adding a constant bound on one piece
    2. Sums of lower and of upper sums

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import DarbouxSums DarbouxAlgebra.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Adding a constant bound on one piece *)

Lemma lower_sum_shift (f g : R -> R) (a c t m : R) : lower_sum g a c t
  -> (forall y, a ≤ y -> y ≤ c -> m ≤ f y)
  -> lower_sum (fun y => f y + g y) a c (m * (c - a) + t).
Proof.
  intro h. induction h as [a | a v c m' t av hm' h IH]; intro hm.
  - refine (lower_sum_eq _ _ _ 0 _ _ (lower_nil a)). cring_paths.
  - pose proof (lower_sum_le _ _ _ _ h) as vc.
    refine (lower_sum_eq _ _ _ _ _ _ (lower_cons a v c (m + m') (m * (c - v) + t) av
              (fun y h1 h2 => Rplus_le_compat _ _ _ _ (hm y h1 (Rle_trans _ _ _ h2 vc)) (hm' y h1 h2))
              (IH (fun y h1 h2 => hm y (Rle_trans _ _ _ av h1) h2)))).
    cring_paths.
Qed.

(** * 2. Sums of lower and of upper sums *)

Lemma lower_sum_plus (f g : R -> R) (a b s t : R)
  : lower_sum f a b s -> lower_sum g a b t -> lower_sum (fun y => f y + g y) a b (s + t).
Proof.
  intro h. revert t. induction h as [a | a c b m s ac hm h IH]; intros t ht.
  - refine (lower_sum_eq _ _ _ _ _ _ (lower_sum_shift f g a a t (f a) ht _)).
    + cring_paths.
    + intros y h1 h2. rewrite (Rle_antisym _ _ h2 h1). exact (Rle_refl _).
  - destruct (lower_sum_split g a b t c ht ac (lower_sum_le _ _ _ _ h)) as [t1 [t2 [[h1 h2] p]]].
    refine (lower_sum_eq _ _ _ _ _ _
              (lower_sum_concat _ a c b _ _ (lower_sum_shift f g a c t1 m h1 hm) (IH t2 h2))).
    rewrite p. cring_paths.
Qed.

Lemma upper_sum_plus (f g : R -> R) (a b S T : R)
  : upper_sum f a b S -> upper_sum g a b T -> upper_sum (fun y => f y + g y) a b (S + T).
Proof.
  intros hS hT.
  pose proof (lower_sum_opp _ a b _ (lower_sum_plus _ _ a b _ _ (upper_sum_opp f a b S hS)
                                        (upper_sum_opp g a b T hT))) as h.
  refine (upper_sum_eq _ _ _ _ _ _ (upper_sum_ext _ _ a b _ (fun y => _) h)); cring_paths.
Qed.

Example lower_sum_plus_const (c d : R)
  : lower_sum (fun y => (fun _ => c) y + (fun _ => d) y) 0 1 (c * (1 - 0) + d * (1 - 0))
  := lower_sum_plus _ _ 0 1 _ _ (lower_sum_const c 0 1 (Rlt_le_incl _ _ Rlt_0_1))
       (lower_sum_const d 0 1 (Rlt_le_incl _ _ Rlt_0_1)).

End Classical.
