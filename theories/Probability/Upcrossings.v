(** Upcrossings of an interval [[a, b]] by a real sequence [y], counted by
    a two-state automaton. The state at time [n] says whether an
    upcrossing is under way: it starts in at [0] when [y 0 ≤ a]; from
    in it stays in while [y < b] and leaves, completing an upcrossing,
    when [b ≤ y]; from out it enters when [y ≤ a]. The count is the
    number of upcrossings completed by time [n], and the gain is the sum
    of the increments of [z = (y - a)⁺] over the steps taken in. Each
    completed upcrossing raises [z] from [0] to at least [b - a], so
    [(b - a) · count ≤ gain].

    Re-proved from FormalML ProbTheory/MartingaleConvergence
    ([upcrossing_times], [upcrossing_var], [upcrossing_bound],
    [upcrossing_bound_transform_ge]; the module names no author; IBM's
    FormalML project).
    Changes: the upcrossing times replaced by a two-state automaton,
    whose state is the predictable betting sequence [H_m] of Durrett,
    *Probability: Theory and Examples*, 5th edition, p. 220, there
    defined from the upcrossing times; the count real-valued, a sum of
    zeros and ones; the bound by one induction on the invariant
    [(b - a) · count + (z n if in) ≤ gain]. The bound is the step
    [(b - a) U_n ≤ (H · Y)_n] of Durrett's proof of Theorem 4.2.10
    (p. 221), not that theorem, which is Probability/UpcrossingInequality.

    Contents:
    1. The automaton
    2. The bound

    Layer: Probability.

    Provenance: FormalML; module ProbTheory/MartingaleConvergence
    (`upcrossing_times`, `upcrossing_var`, `upcrossing_bound`,
    `upcrossing_bound_transform_ge`, lines 40-160 and 1560-1960 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 3763 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order MinMax.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

Section Upcrossings.

  Context (a b : R).

  (** * 1. The automaton *)

  Definition upc_z `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : nat -> R) (n : nat) : R := Rmax (y n - a) 0.

  Fixpoint upc_in `{lem : ExcludedMiddle} `{ua : Univalence} (y : nat -> R) (n : nat) : Bool
    := match n with
       | O => if Rle_lt_dec (y O) a then true else false
       | S n => if upc_in y n
                then (if Rle_lt_dec b (y (S n)) then false else true)
                else (if Rle_lt_dec (y (S n)) a then true else false)
       end.

  Fixpoint upc_count `{lem : ExcludedMiddle} `{ua : Univalence} (y : nat -> R) (n : nat) : R
    := match n with
       | O => 0
       | S n => upc_count y n
                + (if upc_in y n then (if Rle_lt_dec b (y (S n)) then 1 else 0) else 0)
       end.

  Fixpoint upc_gain `{lem : ExcludedMiddle} `{ua : Univalence} (y : nat -> R) (n : nat) : R
    := match n with
       | O => 0
       | S n => upc_gain y n + (if upc_in y n then upc_z y (S n) - upc_z y n else 0)
       end.

  Example upc_count_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : nat -> R) : upc_count y O = 0 := idpath.

  Example upc_gain_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : nat -> R) : upc_gain y O = 0 := idpath.

  Example upc_in_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : nat -> R) (h : y O ≤ a) : upc_in y O = true.
  Proof. cbn. destruct (Rle_lt_dec (y O) a) as [_ | l]; [reflexivity |]. apply Empty_rec. linarith. Qed.

  (** * 2. The bound *)

  Lemma upc_z_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : nat -> R) (n : nat) : 0 ≤ upc_z y n.
  Proof. exact (Rmax_r _ _). Qed.

  Lemma upc_z_low `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : nat -> R) (n : nat) (h : y n ≤ a) : upc_z y n = 0.
  Proof. apply Rmax_right. linarith. Qed.

  Lemma upc_z_high `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : nat -> R) (n : nat) (h : b ≤ y n) : b - a ≤ upc_z y n.
  Proof. refine (Rle_trans _ _ _ _ (Rmax_l _ _)). linarith. Qed.

  Lemma upc_invariant `{lem : ExcludedMiddle} `{ua : Univalence} (y : nat -> R) (n : nat)
    : (b - a) * upc_count y n + (if upc_in y n then upc_z y n else 0) ≤ upc_gain y n.
  Proof.
    induction n as [| n IH].
    - cbn. assert (e : (b - a) * 0 = 0) by cring_paths. rewrite e.
      destruct (Rle_lt_dec (y O) a) as [l | l]; [rewrite (upc_z_low y O l) |]; linarith.
    - cbn. assert (e1 : forall t, (b - a) * (upc_count y n + t) = (b - a) * upc_count y n + (b - a) * t)
        by (intros; cring_paths).
      rewrite e1. revert IH. generalize ((b - a) * upc_count y n). intros p IH.
      assert (e0 : (b - a) * 0 = 0) by cring_paths. destruct (upc_in y n).
      + destruct (Rle_lt_dec b (y (S n))) as [l | l].
        * pose proof (upc_z_high y (S n) l). assert (e : (b - a) * 1 = b - a) by cring_paths.
          rewrite e. linarith.
        * rewrite e0. linarith.
      + rewrite e0. destruct (Rle_lt_dec (y (S n)) a) as [l | l].
        * rewrite (upc_z_low y (S n) l). linarith.
        * linarith.
  Qed.

  Theorem upc_count_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : nat -> R) (n : nat) : (b - a) * upc_count y n ≤ upc_gain y n.
  Proof.
    pose proof (upc_invariant y n) as h. pose proof (upc_z_nonneg y n). revert h.
    generalize ((b - a) * upc_count y n). intros p h. destruct (upc_in y n); linarith.
  Qed.

End Upcrossings.
