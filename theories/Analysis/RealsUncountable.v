(** The reals are uncountable. Given a sequence [f] of reals, nested
    closed intervals [[a n, b n]], starting from [[0, 1]], are cut down
    in thirds so that the [(n + 1)]-st misses [f n]: if [f n] lies at or
    below the first third point the right third is kept, and otherwise
    the left third. Every [a m] lies below every [b n], so the least
    upper bound [s] of the left ends, from the completeness axiom, lies
    in every interval and differs from every [f n]. Hence no map [nat →
    R] is onto, and [R] is not countable in the sense of
    Combinatorics/Countable.

    Original: Cantor's nested-interval argument (his first proof of
    1874), written for the axiomatic reals of Reals/Axioms and
    Reals/Completeness, whose trichotomy decides which third to keep.
    agda-unimath set-theory.uncountable-sets gives the definition of an
    uncountable set used here.

    Contents:
    1. Cutting an interval to miss a point
    2. The nested intervals
    3. A real outside every sequence

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Order Inequalities Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import KFiniteTypes Countable Uncountable.
From Quince.Analysis Require Import MonotoneConvergence.

Local Open Scope hierarchy_scope.

(** * 1. Cutting an interval to miss a point *)

(** The right third of [[a, b]] when [x] is at most the first third
    point, the left third otherwise. *)
Definition avoid_step `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (ab : R * R) : R * R
  := match Rle_lt_dec x ((fst ab + fst ab + snd ab) / 3) with
     | inl _ => ((fst ab + snd ab + snd ab) / 3, snd ab)
     | inr _ => (fst ab, (fst ab + fst ab + snd ab) / 3)
     end.

Example avoid_step_example `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : (fst (avoid_step x (0, 1)) = 0) + (snd (avoid_step x (0, 1)) = 1).
Proof.
  unfold avoid_step. destruct (Rle_lt_dec _ _); [right | left]; reflexivity.
Qed.

Lemma avoid_step_spec `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (ab : R * R) (h : fst ab < snd ab)
  : (fst ab ≤ fst (avoid_step x ab)) * ((snd (avoid_step x ab) ≤ snd ab)
    * ((fst (avoid_step x ab) < snd (avoid_step x ab))
    * ((x < fst (avoid_step x ab)) + (snd (avoid_step x ab) < x)))).
Proof.
  destruct ab as [a b]. unfold avoid_step; cbn in *.
  destruct (Rle_lt_dec x ((a + a + b) / 3)) as [hx | hx]; cbn.
  - refine (_, (Rle_refl b, (_, inl _))); linarith.
  - refine (Rle_refl a, (_, (_, inr hx))); linarith.
Qed.

(** * 2. The nested intervals *)

Fixpoint nested_intervals `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : nat -> R) (n : nat) : R * R
  := match n with
     | O => (0, 1)
     | S n => avoid_step (f n) (nested_intervals f n)
     end.

Example nested_intervals_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : nat -> R) : nested_intervals f 0 = (0, 1)
  := idpath.

Section Nested.
  Context (f : nat -> R).

  Let a `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : R := fst (nested_intervals f n).
  Let b `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : R := snd (nested_intervals f n).

  Lemma nested_intervals_lt `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : a n < b n.
  Proof.
    induction n as [|n IH].
    - unfold a, b; cbn. linarith.
    - exact (fst (snd (snd (avoid_step_spec (f n) _ IH)))).
  Qed.

  Lemma nested_intervals_succ `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : (a n ≤ a (S n)) * (b (S n) ≤ b n).
  Proof.
    pose proof (avoid_step_spec (f n) _ (nested_intervals_lt n)) as h.
    exact (fst h, fst (snd h)).
  Qed.

  Lemma nested_intervals_add `{lem : ExcludedMiddle} `{ua : Univalence}
      (n k : nat) : (a n ≤ a (n + k)%nat) * (b (n + k)%nat ≤ b n).
  Proof.
    exact (Un_growing_le a (fun m => fst (nested_intervals_succ m)) n (n + k) _,
           Un_decreasing_le b (fun m => snd (nested_intervals_succ m)) n (n + k) _).
  Qed.

  Lemma nested_intervals_left_below_right `{lem : ExcludedMiddle} `{ua : Univalence}
      (m n : nat) : a m ≤ b n.
  Proof.
    apply Rlt_le_incl.
    apply (Rle_lt_trans _ (a (m + n))); [exact (fst (nested_intervals_add m n)) |].
    apply (Rlt_le_trans _ (b (m + n))); [exact (nested_intervals_lt _) |].
    rewrite nat_add_comm. exact (snd (nested_intervals_add n m)).
  Qed.

  Lemma nested_intervals_misses `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : (f n < a (S n)) + (b (S n) < f n).
  Proof.
    exact (snd (snd (snd (avoid_step_spec (f n) _ (nested_intervals_lt n))))).
  Qed.

  (** The left ends. *)
  Definition left_ends `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : HProp
    := Build_HProp (merely {n : nat & x = a n}).

  (** * 3. A real outside every sequence *)

  Theorem real_outside_sequence `{lem : ExcludedMiddle} `{ua : Univalence}
      : {s : R & forall n, f n <> s}.
  Proof.
    assert (hb : bound left_ends).
    { apply tr. exists (b 0). intros x hx. strip_truncations. destruct hx as [m p].
      rewrite p. exact (nested_intervals_left_below_right m 0). }
    destruct (completeness left_ends hb (tr (a 0; tr (0; idpath))))
      as [s [ub least]].
    exists s. intros n e.
    assert (hs : a (S n) ≤ s) by exact (ub _ (tr (S n; idpath))).
    assert (hs' : s ≤ b (S n)).
    { apply least. intros x hx. strip_truncations. destruct hx as [m p].
      rewrite p. exact (nested_intervals_left_below_right m (S n)). }
    destruct (nested_intervals_misses n) as [h | h]; rewrite e in h.
    - exact (Rlt_irrefl s (Rlt_le_trans _ _ _ h hs)).
    - exact (Rlt_irrefl s (Rle_lt_trans _ _ _ hs' h)).
  Qed.
End Nested.

Theorem not_surjection_nat_R `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : nat -> R) : ~ IsSurjection f.
Proof.
  intro sf. destruct (real_outside_sequence f) as [s hs].
  pose proof (surj_hfiber f s) as h. strip_truncations.
  exact (hs h.1 h.2).
Qed.

Theorem uncountable_R `{lem : ExcludedMiddle} `{ua : Univalence} : IsUncountable R.
Proof.
  intro c. pose proof (surjection_countable 0 c) as h. strip_truncations.
  destruct h as [g sg]. exact (not_surjection_nat_R g sg).
Qed.
