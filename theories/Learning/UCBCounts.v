(** The counts of UCB on a random table of rewards are measurable.
    Arm [i]'s [s]-th reward is a measurable [rw i s : X -> R] and
    [table x] is the table of their values at [x]. By induction on the
    round, each level [{T_j(t) = v}] of each count is measurable: the
    arm played next is chosen by two [fin_argmax] over values that are
    finite sums, over the levels of the counts, of measurable functions
    ([measurable_at_level]). So [T_i(n)] is a measurable real function
    and has an expectation.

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
    Dependencies: UCB, ExploreCommit; Measure IndicatorReal,
    MeasurableReal, Borel, MeasurableMap, SigmaAlgebra; Analysis
    FiniteArgmax, Ln, Sqrt; Reals Axioms, Derived, Ring, Order,
    Inequalities; Numbers Linarith; Hierarchy FinSets, RangeSum,
    Operations, Notations, HPropLattice, Subsets; HoTT Basics, Types,
    Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Operations Notations HPropLattice
  Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln Sqrt FiniteArgmax.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal
  IndicatorReal.
From Quince.Learning Require Import ExploreCommit UCB.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. A value at a bounded level *)

(** Only the term at [v = w] survives. *)
Lemma sum_range_ind_out (h : nat -> R) (w n : nat) (hw : (n <= w)%nat)
  : sum_range (fun v => ind (w = v) * h v) n = 0.
Proof.
  induction n as [| n IH]; [reflexivity |].
  change (sum_range (fun v => ind (w = v) * h v) n + ind (w = n) * h n = 0).
  rewrite (IH (leq_trans (leq_succ_r (leq_refl n)) hw)).
  rewrite (ind_out (w = n)); [ring_paths |].
  intro e. rewrite e in hw. exact (lt_irrefl n hw).
Qed.

Lemma sum_range_ind_eq (h : nat -> R) (w n : nat) (hw : (w < n)%nat)
  : sum_range (fun v => ind (w = v) * h v) n = h w.
Proof.
  induction n as [| n IH]; [elim (not_lt_zero_r _ hw) |].
  change (sum_range (fun v => ind (w = v) * h v) n + ind (w = n) * h n = h w).
  destruct (dec (w = n)) as [e | ne].
  - rewrite (sum_range_ind_out h w n (transport (fun z => (n <= z)%nat) e^ (leq_refl n))).
    rewrite (ind_in _ e), e. ring_paths.
  - assert (hl : (w < n)%nat).
    { pose proof (leq_pred' hw) as l.
      destruct l as [| n l]; [elim (ne idpath) | exact (leq_succ l)]. }
    rewrite (IH hl), (ind_out _ ne). ring_paths.
Qed.

Example sum_range_ind_eq_two : sum_range (fun v => ind (1%nat = v) * INR v) 2 = INR 1
  := sum_range_ind_eq INR 1 2 _.

Section Level.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}.

  (** [x ↦ h (f x) x] is measurable when [f] is bounded, its levels are
      measurable, and each [h v] is. *)
  Lemma measurable_at_level (f : X -> nat) (N : nat) (hf : forall x, (f x <= N)%nat)
    (mf : forall v, is_measurable (fun x => Build_HProp (f x = v)))
    (h : nat -> X -> R) (mh : forall v, IsMeasurableMap (h v))
    : IsMeasurableMap (fun x => h (f x) x).
  Proof.
    set (L := fun v x => Build_HProp (f x = v)) in mf.
    assert (mr : forall v, IsMeasurableMap (fun x => rind (L v) x * h v x)).
    { intro v. pose proof (measurable_rind _ (mf v)). pose proof (mh v). exact _. }
    assert (e : (fun x => h (f x) x) = fun x => sum_range (fun v => rind (L v) x * h v x) (S N)).
    { apply path_forall; intro x. symmetry.
      refine (_ @ sum_range_ind_eq (fun v => h v x) (f x) (S N) (leq_succ (hf x))).
      apply fold_range_ext. intros v _. apply (ap (fun r => r * h v x)).
      destruct (dec (f x = v)) as [p | p].
      - rewrite (ind_in _ p). exact (rind_in (L v) _ p).
      - rewrite (ind_out _ p). exact (rind_out (L v) _ p). }
    rewrite e. exact (measurable_sum_range (fun v x => rind (L v) x * h v x) mr (S N)).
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
    { refine (measurable_iff _ _ (measurable_forall_fin (S k)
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
