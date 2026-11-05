(** The event that ETC reads arm [i]'s [s]-th reward in [n] rounds is
    independent of that reward, when the stacks' entries are one
    independent sequence [Z (enc i s)] with [enc] injective
    ([etc_gt_independent]). ETC's run depends on the table only through
    its commit, the argmax of the stack means at [m], which reads the
    entries below [m] ([etc_gt_off]). For [s ≥ m] those entries avoid
    [(i, s)], so the event lies in the σ-algebra of the other terms of
    [Z]; for [s < m] arm [i] has more than [s] plays once the explore
    phase is over and the schedule's counts before, so the event does
    not depend on the outcome ([etc_gt_const]).

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    Algorithm 1, p. 92, and the reward-stack model, section 4.6, p. 65,
    where the entries are independent; the step of the proof of
    Lemma 4.5, p. 63, that the reward of a round has the mean of its arm.

    Contents:
    1. Measurability of ETC's events
    2. The events and the entries
    3. Examples

    Layer: Learning.
    Dependencies: ETCStack, UCBEntry, StackRun, UCB, MeasurableArgmax,
    ExploreCommit; Probability IndependentLeaveOut, IndependentSelection,
    Independence, ProbabilityMeasure; Measure MeasurableSelect,
    SigmaGenerated, MeasurableReal, MeasurableMap, Borel, SigmaAlgebra;
    Analysis FiniteArgmax; Combinatorics FiniteType; Reals Axioms, Derived,
    Ring, Order; Hierarchy FinSets, RangeSum, Operations, Notations,
    HPropLattice, Subsets, Projective; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Operations Notations HPropLattice
  Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Order.
From Quince.Analysis Require Import FiniteArgmax.
From Quince.Combinatorics Require Import FiniteType.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap Borel
  MeasurableReal MeasurableSelect.
From Quince.Probability Require Import ProbabilityMeasure Independence IndependentSelection
  IndependentLeaveOut.
From Quince.Learning Require Import ExploreCommit MeasurableArgmax UCB StackRun UCBEntry ETCStack.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Measurability of ETC's events *)

Section Level.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    {k : nat} (arm : nat -> Fin (S k)) (m : nat) (rw : Fin (S k) -> nat -> X -> R)
    (mrw : forall i s, IsMeasurableMap (rw i s)).

  Lemma measurable_stack_mean_at (i : Fin (S k))
    : IsMeasurableMap (fun x => stack_mean (fun j r => rw j r x) i m).
  Proof.
    unfold stack_mean.
    pose proof (measurable_sum_range (fun s x => rw i s x) (fun s => mrw i s) m).
    pose proof (measurable_real_const (X := X) (/ INR m)).
    exact _.
  Qed.

  (** [1{s < T_i(n)}] for ETC on the table [rw] is measurable: it is a
      function of the commit, whose levels are measurable. *)
  Lemma measurable_etc_gt (n : nat) (i : Fin (S k)) (s : nat)
    : IsMeasurableMap
        (fun x => ind (s < play_counts (etc_choice arm m (fun j r => rw j r x)) n i)%nat).
  Proof.
    refine (measurable_select (fun x => stack_commit m (fun j r => rw j r x)) _
              (fun j _ => ind (s < play_counts (fun t _ => if dec (t < m * S k)%nat then arm t
                                                           else j) n i)%nat)
              (fun j => measurable_real_const _)).
    intro d.
    refine (measurable_iff _ _ (measurable_fin_argmax k (fun i x => stack_mean (fun j r => rw j r x) i m)
                                  measurable_stack_mean_at d) _).
    intro x. split; exact idmap.
  Qed.

End Level.

(** * 2. The events and the entries *)

Section Entry.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (k : nat) (Z : nat -> X -> R) (mZ : forall j, IsMeasurableMap (Z j))
    (hZ : IndependentRVSeq P Z)
    (enc : Fin (S k) -> nat -> nat)
    (henc : forall i s j r, enc i s = enc j r -> ((i = j) * (s = r))%type)
    (arm : nat -> Fin (S k)) (m : nat)
    (hcount : forall i, sum_range (fun t => ind (arm t = i)) (m * S k)%nat = INR m).

  (** [1{s < T_i(n)}] for ETC at the outcome [x]. *)
  Definition etc_gt (n : nat) (i : Fin (S k)) (s : nat) (x : X) : R
    := ind (s < play_counts (etc_choice arm m (fun j r => Z (enc j r) x)) n i)%nat.

  (** The entries below [m], and [0] elsewhere. *)
  Definition etc_off (j : Fin (S k)) (r : nat) (x : X) : R
    := if dec (r < m)%nat then Z (enc j r) x else 0.

  (** ETC's run reads the table only below [m]. *)
  Lemma etc_gt_off (n : nat) (i : Fin (S k)) (s : nat) (x : X)
    : etc_gt n i s x
      = ind (s < play_counts (etc_choice arm m (fun j r => etc_off j r x)) n i)%nat.
  Proof.
    unfold etc_gt.
    assert (e : stack_commit m (fun j r => Z (enc j r) x)
                = stack_commit m (fun j r => etc_off j r x)).
    { unfold stack_commit.
      assert (f : (fun j => stack_mean (fun j r => Z (enc j r) x) j m)
                  = (fun j => stack_mean (fun j r => etc_off j r x) j m)).
      { apply path_forall; intro j. unfold stack_mean.
        change (sum_range (fun r => Z (enc j r) x) m)
          with (fold_range plus 0 (fun r => Z (enc j r) x) m).
        rewrite (fold_range_ext _ _ _ (fun r => etc_off j r x) m).
        - reflexivity.
        - intros r l. unfold etc_off. destruct (dec (r < m)%nat) as [_ | nl];
            [reflexivity | elim (nl l)]. }
      rewrite f. reflexivity. }
    unfold etc_choice. rewrite e. reflexivity.
  Qed.

  (** For [s < m] the event does not depend on the outcome. *)
  Lemma etc_gt_const (n : nat) (i : Fin (S k)) (s : nat) (hs : (s < m)%nat) (x : X)
    : etc_gt n i s x = ind (s < play_counts (etc_choice arm m (fun _ _ => (0 : R))) n i)%nat.
  Proof.
    unfold etc_gt. destruct (leq_dichotomy n (m * S k)) as [l | l].
    - rewrite !(etc_counts_explore arm m _ n l). reflexivity.
    - pose proof (etc_counts_ge arm m hcount (fun j r => Z (enc j r) x) n (leq_succ_l l) i) as g1.
      pose proof (etc_counts_ge arm m hcount (fun _ _ => (0 : R)) n (leq_succ_l l) i) as g2.
      rewrite (ind_in _ (leq_trans hs g1)), (ind_in _ (leq_trans hs g2)).
      reflexivity.
  Qed.

  (** Measurability for the σ-algebra of the terms of [Z] other than
      [enc i s]: in lemmas of their own, as in [UCBEntry]. *)
  Lemma measurable_const_off (j N : nat) (a : R)
    : @IsMeasurableMap X R (measurable_generated (select_event Z (all_but j) N)) _ (fun _ => a).
  Proof.
    pose proof (issigmaalgebra_generated (select_event Z (all_but j) N)) as sG.
    intros A mA. destruct (LEM (A a) _) as [h | nh];
      [refine (measurable_iff _ _ measurable_top _) | refine (measurable_iff _ _ measurable_bot _)];
      intro x; cbn; split; intro w; first [exact tt | exact h | elim (nh w) | elim w].
  Qed.

  Lemma measurable_etc_off (i : Fin (S k)) (s N : nat) (hs : (m <= s)%nat)
    (hN : forall j r, (r < m)%nat -> (enc j r < N)%nat) (j : Fin (S k)) (r : nat)
    : @IsMeasurableMap X R (measurable_generated (select_event Z (all_but (enc i s)) N)) _
        (etc_off j r).
  Proof.
    unfold etc_off. destruct (dec (r < m)%nat) as [l | _].
    - assert (ne : enc j r <> enc i s).
      { intro e. destruct (henc _ _ _ _ e) as [_ q]. destruct q.
        exact (lt_irrefl _ (lt_leq_lt_trans hs l)). }
      exact (measurable_select_term Z (all_but (enc i s)) N (enc j r) (hN j r l)
               (all_but_ne (enc i s) _ ne)).
    - exact (measurable_const_off (enc i s) N 0).
  Qed.

  Lemma measurable_etc_gt_off (n : nat) (i : Fin (S k)) (s N : nat) (hs : (m <= s)%nat)
    (hN : forall j r, (r < m)%nat -> (enc j r < N)%nat)
    : @IsMeasurableMap X R (measurable_generated (select_event Z (all_but (enc i s)) N)) _
        (fun x => ind (s < play_counts (etc_choice arm m (fun j r => etc_off j r x)) n i)%nat).
  Proof.
    pose proof (issigmaalgebra_generated (select_event Z (all_but (enc i s)) N)) as sG.
    exact (@measurable_etc_gt _ _ X _ sG k arm m etc_off (measurable_etc_off i s N hs hN) n i s).
  Qed.

  (** The event that ETC reads arm [i]'s [s]-th entry is independent of
      that entry; [u] and [v] as in [UCBEntry.gt_ind_independent]. *)
  Theorem etc_gt_independent (n : nat) (i : Fin (S k)) (s : nat) (u v : R -> R)
    (mu_u : IsMeasurableMap u) (mv : IsMeasurableMap v)
    : IndependentRV P (fun x => u (etc_gt n i s x)) (fun x => v (Z (enc i s) x)).
  Proof.
    intros A B mA mB.
    destruct (dec (s < m)%nat) as [hs | hs].
    - set (a := ind (s < play_counts (etc_choice arm m (fun _ _ => (0 : R))) n i)%nat).
      assert (e : (fun x => u (etc_gt n i s x)) = fun _ => u a)
        by (apply path_forall; intro x; exact (ap u (etc_gt_const n i s hs x))).
      rewrite e.
      exact (generated_select_independent P Z mZ hZ (all_but (enc i s)) 0 (enc i s)
               (leaves_out_all_but 0 (enc i s)) (preimage v B) (mv B mB) _
               (measurable_const_off (enc i s) 0 (u a) A mA)).
    - assert (hs' : (m <= s)%nat) by exact (fst geq_iff_not_lt hs).
      destruct (enc_bound enc m) as [N hN].
      assert (e : (fun x => u (etc_gt n i s x))
                  = fun x => u (ind (s < play_counts (etc_choice arm m
                                                        (fun j r => etc_off j r x)) n i)%nat))
        by (apply path_forall; intro x; exact (ap u (etc_gt_off n i s x))).
      rewrite e.
      exact (generated_select_independent P Z mZ hZ (all_but (enc i s)) N (enc i s)
               (leaves_out_all_but N (enc i s)) (preimage v B) (mv B mB) _
               (@measurable_compose X R R _ _ _ _ u (measurable_etc_gt_off n i s N hs' hN)
                  mu_u A mA)).
  Qed.

End Entry.

(** * 3. Examples *)

(** Past [m], [etc_off] is [0]. *)
Example etc_off_late {X : Type} (k : nat) (Z : nat -> X -> R) (enc : Fin (S k) -> nat -> nat)
  (m : nat) (j : Fin (S k)) (x : X)
  : etc_off k Z enc m j m x = 0.
Proof. unfold etc_off. destruct (dec (m < m)%nat) as [l | _]; [elim (lt_irrefl _ l) | reflexivity]. Qed.

(** One arm, explored once: after two rounds it has been played twice. *)
Example etc_gt_one_arm {X : Type} (Z : nat -> X -> R) (enc : Fin 1 -> nat -> nat) (x : X)
  : etc_gt 0 Z enc (fun _ => inr tt) 1 2 (inr tt) 1 x = 1.
Proof. reflexivity. Qed.
