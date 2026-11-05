(** The counts of UCB on a random table of rewards are measurable.
    Arm [i]'s [s]-th reward is a measurable [rw i s : X -> R] and
    [table x] is the table of their values at [x]. By induction on the
    round, each level [{T_j(t) = v}] of each count is measurable: the
    arm played next is chosen by two [fin_argmax] over values that are
    measurable functions taken at the levels of the counts
    ([measurable_at_level], Measure/MeasurableSelect's
    [measurable_select] at [FinNat (S N)]). So [T_i(n)] is a measurable
    real function and has an expectation.

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    the run of Algorithm 3, p. 103, on the reward-stack model
    [X_t = X_{T_{A_t}(t), A_t}] that the proof of Theorem 7.1 uses,
    p. 105 (read on the rendered page). The book takes the
    measurability for granted.

    Contents:
    1. A value at a bounded level
    2. The counts are measurable

    Layer: Learning.
    Dependencies: UCB, MeasurableArgmax, ExploreCommit; Measure
    MeasurableSelect, MeasurableReal, Borel, MeasurableMap, SigmaAlgebra;
    Analysis FiniteArgmax, Ln, Sqrt; Reals Axioms, Derived, Ring, Order,
    Inequalities; Numbers Linarith; Combinatorics FiniteTypes; Hierarchy
    FinSets, FinNat, RangeSum, Operations, Notations, HPropLattice, Subsets;
    HoTT Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat RangeSum Operations Notations HPropLattice
  Subsets.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln Sqrt FiniteArgmax.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal
  MeasurableSelect.
From Quince.Learning Require Import ExploreCommit MeasurableArgmax UCB.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. A value at a bounded level *)

Section Level.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}.

  (** [x ↦ h (f x) x] is measurable when [f] is bounded, its levels are
      measurable, and each [h v] is. *)
  Lemma measurable_at_level (f : X -> nat) (N : nat) (hf : forall x, (f x <= N)%nat)
    (mf : forall v, is_measurable (fun x => Build_HProp (f x = v)))
    (h : nat -> X -> R) (mh : forall v, IsMeasurableMap (h v))
    : IsMeasurableMap (fun x => h (f x) x).
  Proof.
    refine (measurable_select (D := FinNat (S N)) (fun x => (f x; leq_succ (hf x))) _
              (fun d => h d.1) (fun d => mh d.1)).
    intro d. refine (measurable_iff _ _ (mf d.1) _). intro x. split.
    - intro p. exact (path_sigma_hprop (_; _) d p).
    - intro p. exact (ap pr1 p).
  Qed.

End Level.

(** * 2. The counts are measurable *)

Section Counts.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (k : nat) (delta : R) (rw : Fin (S k) -> nat -> X -> R)
    (mrw : forall i s, IsMeasurableMap (rw i s)).

  (** The table of rewards at the outcome [x]: arm [i]'s [s]-th reward is [rw i s x]. *)
  Definition table (x : X) : Fin (S k) -> nat -> R := fun i s => rw i s x.

  Example table_at (x : X) (i : Fin (S k)) (s : nat) : table x i s = rw i s x := idpath.

  Lemma measurable_index (j : Fin (S k)) (v : nat)
    : IsMeasurableMap (fun x => ucb_index delta (table x) j v).
  Proof.
    unfold ucb_index, stack_mean, table.
    pose proof (measurable_sum_range (fun s x => rw j s x) (fun s => mrw j s) v).
    pose proof (measurable_real_const (X := X) (/ INR v)).
    pose proof (measurable_real_const (X := X) (sqrt (2 * ln (/ delta) / INR v))).
    exact _.
  Qed.

  (** The arm played in round [t + 1] is measurable once the counts
      after [t] rounds are. *)
  Lemma measurable_ucb_arm (t : nat)
    (hl : forall j v, is_measurable (fun x => Build_HProp (ucb_counts delta (table x) t j = v)))
    (a : Fin (S k))
    : is_measurable (fun x => Build_HProp (ucb_arm delta (table x) t = a)).
  Proof.
    set (c := fun x => ucb_counts delta (table x) t).
    assert (mg : forall j, IsMeasurableMap (fun x => ucb_index delta (table x) j (c x j))).
    { intro j. exact (measurable_at_level (fun x => c x j) t
                        (fun x => ucb_counts_le delta (table x) t j) (hl j)
                        (fun v x => ucb_index delta (table x) j v) (measurable_index j)). }
    assert (mz : forall j, IsMeasurableMap (fun x => unplayed (c x) j)).
    { intro j. exact (measurable_at_level (fun x => c x j) t
                        (fun x => ucb_counts_le delta (table x) t j) (hl j)
                        (fun v _ => if dec (v = 0%nat) then 1 else 0)
                        (fun v => measurable_real_const _)). }
    set (zz := fun x => (fin_argmax k (fun j => unplayed (c x) j)).1).
    set (gg := fun x => (fin_argmax k (fun j => ucb_index delta (table x) j (c x j))).1).
    pose proof (measurable_fin_argmax k _ mz) as mzz.
    pose proof (measurable_fin_argmax k _ mg) as mgg.
    (* [W]: the arm [zz] has been played, so every arm has. *)
    set (W := fun x => Build_HProp (forall b, ~ ((zz x = b) * (c x b = 0%nat)))).
    assert (mW : is_measurable W).
    { refine (measurable_iff _ _ (measurable_fin_meet (S k)
                (fun b x => Build_HProp (~ ((zz x = b) * (c x b = 0%nat)))) _) _).
      - intro b. refine (measurable_complement_of _ _ (measurable_meet _ _ (mzz b) (hl b 0%nat)) _).
        intro x. reflexivity.
      - intro x. reflexivity. }
    pose proof (measurable_join _ _ (measurable_meet _ _ (measurable_compl _ mW) (mzz a))
                  (measurable_meet _ _ mW (mgg a))) as mj.
    refine (measurable_iff _ _ mj _). intro x.
    assert (ea : ucb_arm delta (table x) t = if dec (c x (zz x) = 0%nat) then zz x else gg x)
      by reflexivity.
    rewrite ea.
    destruct (dec (c x (zz x) = 0%nat)) as [p | np]; split.
    - intro hj. strip_truncations. destruct hj as [[nw e] | [w e]]; [exact e |].
      elim (w (zz x) (idpath, p)).
    - intro e. apply tr. left. refine (_, e). intro w. exact (w (zz x) (idpath, p)).
    - intro hj. strip_truncations. destruct hj as [[nw e] | [w e]]; [| exact e].
      elim nw. intros b [eb hb]. rewrite <- eb in hb. exact (np hb).
    - intro e. apply tr. right. refine (_, e). intros b [eb hb]. rewrite <- eb in hb.
      exact (np hb).
  Qed.

  (** The levels of the counts are measurable. *)
  Lemma measurable_counts (t : nat) (j : Fin (S k)) (v : nat)
    : is_measurable (fun x => Build_HProp (ucb_counts delta (table x) t j = v)).
  Proof.
    revert j v. induction t as [| t IH]; intros j v.
    - destruct v as [| v].
      + refine (measurable_iff _ _ measurable_top _). intro x.
        split; intros _; [reflexivity | exact tt].
      + refine (measurable_iff _ _ measurable_bot _). intro x. split; [intros [] |].
        intro e. elim (neq_nat_zero_succ v e).
    - pose proof (measurable_ucb_arm t IH j) as ma.
      assert (ms : is_measurable (fun x => Build_HProp (S (ucb_counts delta (table x) t j) = v))).
      { destruct v as [| v].
        - refine (measurable_iff _ _ measurable_bot _). intro x. split; [intros [] |].
          intro e. elim (neq_nat_zero_succ _ e^).
        - refine (measurable_iff _ _ (IH j v) _). intro x. split; intro e;
            [exact (ap S e) | exact (path_nat_succ _ _ e)]. }
      pose proof (measurable_join _ _ (measurable_meet _ _ ma ms)
                    (measurable_meet _ _ (measurable_compl _ ma) (IH j v))) as mj.
      refine (measurable_iff _ _ mj _). intro x.
      change (ucb_counts delta (table x) t.+1 j)
        with (bump (ucb_counts delta (table x) t) (ucb_arm delta (table x) t) j).
      unfold bump. destruct (dec (j = ucb_arm delta (table x) t)) as [p | np]; split.
      + intro hj. strip_truncations. destruct hj as [[e1 e2] | [n1 e2]]; [exact e2 |].
        elim (n1 p^).
      + intro e. apply tr. left. exact (p^, e).
      + intro hj. strip_truncations. destruct hj as [[e1 e2] | [n1 e2]]; [| exact e2].
        elim (np e1^).
      + intro e. apply tr. right. refine (_, e). intro e1. exact (np e1^).
  Qed.

  (** [T_i(n)] is measurable. *)
  Lemma measurable_count (n : nat) (i : Fin (S k))
    : IsMeasurableMap (fun x => INR (ucb_counts delta (table x) n i)).
  Proof.
    exact (measurable_at_level (fun x => ucb_counts delta (table x) n i) n
             (fun x => ucb_counts_le delta (table x) n i) (measurable_counts n i)
             (fun v _ => INR v) (fun v => measurable_real_const _)).
  Qed.

End Counts.
