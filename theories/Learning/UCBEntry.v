(** The event that UCB reads arm [i]'s [s]-th reward in [n] rounds is
    independent of that reward, when the stacks' entries are one
    independent sequence: arm [i]'s [s]-th entry is [Z (enc i s)] for
    an independent [Z] and an injective [enc] ([stack_rw]). The event
    [{s < T_i(n)}] is that of the run on [table_off], the table with
    the entries below [s] in arm [i]'s stack and below [n] in the others
    and [0] elsewhere ([UCBLocal.ucb_count_gt_local]), so it lies in the
    σ-algebra of the terms of [Z] other than [enc i s]
    ([measurable_gt_ind_off]) and is independent of that term
    ([gt_ind_independent]).

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    the reward-stack model, section 4.6, p. 65, where the entries are
    independent; the step of the proof of Lemma 4.5, p. 63, that the
    reward of a round has the mean of its arm.

    Contents:
    1. Bounds for finitely many indices
    2. The event [s < T_i(n)] and the [s]-th entry
    3. Examples

    Layer: Learning.
    Dependencies: UCBLocal, UCBCounts, UCB, ExploreCommit; Probability
    IndependentLeaveOut, IndependentSelection, Independence,
    LebesgueExpectation, ProbabilityMeasure; Measure SigmaGenerated,
    MeasurableReal, MeasurableMap, Integrable, Borel, SigmaAlgebra;
    Reals Axioms, Derived, Ring, Order, Inequalities, Abs; Hierarchy
    FinSets, RangeSum, Operations, Notations, HPropLattice, Subsets,
    Projective; HoTT Basics, Types, Truncations, ExcludedMiddle,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Operations Notations HPropLattice
  Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap Borel
  MeasurableReal Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentSelection IndependentLeaveOut.
From Quince.Learning Require Import ExploreCommit UCB UCBCounts UCBLocal.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Bounds for finitely many indices *)

(** A finite family of naturals has a strict upper bound. *)
Lemma fin_bound (m : nat) (g : Fin m -> nat) : {N : nat & forall j, (g j < N)%nat}.
Proof.
  induction m as [| m IH].
  - exists 0%nat. intros [].
  - destruct (IH (fun j => g (inl j))) as [N hN].
    exists (N + S (g (inr tt)))%nat. intros [j | []].
    + exact (leq_trans (hN j) (leq_add_r _ _)).
    + exact (leq_trans (leq_refl _) (leq_add_l _ _)).
Qed.

Lemma enc_bound {k : nat} (enc : Fin (S k) -> nat -> nat) (n : nat)
  : {N : nat & forall j r, (r < n)%nat -> (enc j r < N)%nat}.
Proof.
  induction n as [| n IH].
  - exists 0%nat. intros j r l. elim (not_lt_zero_r _ l).
  - destruct IH as [N hN]. destruct (fin_bound (S k) (fun j => enc j n)) as [M hM].
    exists (N + M)%nat. intros j r l.
    destruct (dec (r = n)) as [p | np].
    + destruct p. exact (leq_trans (hM j) (leq_add_l _ _)).
    + assert (lr : (r < n)%nat).
      { destruct (equiv_leq_lt_or_eq (leq_pred' l)) as [l' | p]; [exact l' | elim (np p)]. }
      exact (leq_trans (hN j r lr) (leq_add_r _ _)).
Qed.

(** * 2. The event [s < T_i(n)] and the [s]-th entry *)

Section Entry.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (k : nat) (Z : nat -> X -> R) (mZ : forall j, IsMeasurableMap (Z j))
    (hZ : IndependentRVSeq P Z)
    (enc : Fin (S k) -> nat -> nat)
    (henc : forall i s j r, enc i s = enc j r -> ((i = j) * (s = r))%type)
    (mu : Fin (S k) -> R) (iZ : forall i s, IsIntegrable (pmeasure P) (Z (enc i s)))
    (hmu : forall i s, expectation P (Z (enc i s)) = mu i).

  (** Arm [i]'s [s]-th reward is the term [enc i s] of [Z]. *)
  Definition stack_rw (i : Fin (S k)) (s : nat) : X -> R := Z (enc i s).

  Example stack_rw_at (i : Fin (S k)) (s : nat) (x : X) : stack_rw i s x = Z (enc i s) x
    := idpath.

  Lemma measurable_stack_rw (i : Fin (S k)) (s : nat) : IsMeasurableMap (stack_rw i s).
  Proof. exact (mZ _). Qed.

  Context (delta : R).

  (** [1{s < T_i(n)}] at the outcome [x]. *)
  Definition gt_ind (n : nat) (i : Fin (S k)) (s : nat) (x : X) : R
    := ind (s < ucb_counts delta (table k stack_rw x) n i)%nat.

  Lemma measurable_gt_ind (n : nat) (i : Fin (S k)) (s : nat) : IsMeasurableMap (gt_ind n i s).
  Proof.
    exact (measurable_at_level (fun x => ucb_counts delta (table k stack_rw x) n i) n
             (fun x => ucb_counts_le delta (table k stack_rw x) n i)
             (measurable_counts k delta stack_rw measurable_stack_rw n i)
             (fun v _ => ind (s < v)%nat) (fun v => measurable_real_const _)).
  Qed.

  Lemma integrable_gt_ind (n : nat) (i : Fin (S k)) (s : nat)
    : IsIntegrable (pmeasure P) (gt_ind n i s).
  Proof.
    pose proof (measurable_gt_ind n i s).
    refine (integrable_bounded P _ 1 _). intro x. unfold gt_ind, ind.
    destruct (dec _).
    - rewrite (Rabs_right _ (Rlt_le_incl _ _ Rlt_0_1)). exact (Rle_refl _).
    - rewrite Rabs_R0. exact (Rlt_le_incl _ _ Rlt_0_1).
  Qed.

  (** The table that agrees with the stacks below [s] in arm [i]'s and
      below [n] in the others, and is [0] elsewhere. *)
  Definition table_off (i : Fin (S k)) (s n : nat) (j : Fin (S k)) (r : nat) (x : X) : R
    := if dec (r < below_bound i s n j)%nat then Z (enc j r) x else 0.

  (** Its entries are measurable for the terms of [Z] other than [enc i s]. *)
  Lemma measurable_table_off (i : Fin (S k)) (s n N : nat)
    (hN : forall j r, (r < s + n)%nat -> (enc j r < N)%nat) (j : Fin (S k)) (r : nat)
    : @IsMeasurableMap X R (measurable_generated (select_event Z (all_but (enc i s)) N)) _
        (table_off i s n j r).
  Proof.
    pose proof (issigmaalgebra_generated (select_event Z (all_but (enc i s)) N)) as sG.
    unfold table_off. destruct (dec (r < below_bound i s n j)%nat) as [l | _].
    - assert (ne : enc j r <> enc i s).
      { intro e. destruct (henc _ _ _ _ e) as [p q]. destruct p, q.
        unfold below_bound in l. destruct (dec (j = j)) as [_ | nj];
          [exact (lt_irrefl _ l) | exact (nj idpath)]. }
      assert (lb : (below_bound i s n j <= s + n)%nat).
      { unfold below_bound. destruct (dec (j = i)); [exact (leq_add_r _ _) | exact (leq_add_l _ _)]. }
      exact (measurable_select_term Z (all_but (enc i s)) N (enc j r)
               (hN j r (leq_trans l lb)) (all_but_ne (enc i s) _ ne)).
    - (* [measurable_real_const] here fixes universes apart from the statement's. *)
      intros A mA. destruct (LEM (A 0) _) as [a | na];
        [refine (measurable_iff _ _ measurable_top _) | refine (measurable_iff _ _ measurable_bot _)];
        intro x; cbn; split; intro w; first [exact tt | exact a | elim (na w) | elim w].
  Qed.

  Lemma measurable_gt_ind_off (i : Fin (S k)) (s n N : nat)
    (hN : forall j r, (r < s + n)%nat -> (enc j r < N)%nat)
    : @IsMeasurableMap X R (measurable_generated (select_event Z (all_but (enc i s)) N)) _
        (fun x => ind (s < ucb_counts delta (table k (table_off i s n) x) n i)%nat).
  Proof.
    pose proof (issigmaalgebra_generated (select_event Z (all_but (enc i s)) N)) as sG.
    exact (@measurable_at_level _ _ X _ sG
             (fun x => ucb_counts delta (table k (table_off i s n) x) n i) n
             (fun x => ucb_counts_le delta (table k (table_off i s n) x) n i)
             (@measurable_counts _ _ X _ sG k delta (table_off i s n)
                (measurable_table_off i s n N hN) n i)
             (fun v _ => ind (s < v)%nat)
             (fun v => @measurable_real_const _ _ X _ sG _)).
  Qed.

  (** The event that arm [i] reads its [s]-th entry is independent of
      that entry. The maps [u] and [v], with their measurability from the
      caller, keep the universes free for [independent_product], as in
      [IndependentLeaveOut.leave_out_sum_independent]. *)
  Theorem gt_ind_independent (n : nat) (i : Fin (S k)) (s : nat) (u v : R -> R)
    (mu_u : IsMeasurableMap u) (mv : IsMeasurableMap v)
    : IndependentRV P (fun x => u (gt_ind n i s x)) (fun x => v (Z (enc i s) x)).
  Proof.
    destruct (enc_bound enc (s + n)) as [N hN].
    assert (e : gt_ind n i s
                = fun x => ind (s < ucb_counts delta (table k (table_off i s n) x) n i)%nat).
    { apply path_forall; intro x. unfold gt_ind.
      assert (ag : AgreeBelow (table k stack_rw x) (table k (table_off i s n) x)
                     (below_bound i s n)).
      { intros j r l. unfold table, table_off, stack_rw.
        destruct (dec (r < below_bound i s n j)%nat) as [_ | nl]; [reflexivity | elim (nl l)]. }
      pose proof (ucb_count_gt_local delta _ _ i s n ag) as q.
      unfold ind. destruct (dec (s < ucb_counts delta (table k stack_rw x) n i)%nat) as [a | a];
        destruct (dec (s < ucb_counts delta (table k (table_off i s n) x) n i)%nat) as [c | c];
        [reflexivity | elim (c (fst q a)) | elim (a (snd q c)) | reflexivity]. }
    intros A B mA mB. rewrite e.
    exact (generated_select_independent P Z mZ hZ (all_but (enc i s)) N (enc i s)
             (leaves_out_all_but N (enc i s)) (preimage v B) (mv B mB) _
             (@measurable_compose X R R _ _ _ _ u (measurable_gt_ind_off i s n N hN) mu_u A mA)).
  Qed.

End Entry.

(** * 3. Examples *)

(** No arm reads its [n]-th entry in [n] rounds. *)
Example gt_ind_late {X : Type} (k : nat) (Z : nat -> X -> R) (enc : Fin (S k) -> nat -> nat)
  (delta : R) (n : nat) (i : Fin (S k)) (x : X)
  : gt_ind k Z enc delta n i n x = 0.
Proof.
  unfold gt_ind. apply ind_out. intro l.
  exact (lt_irrefl _ (lt_leq_lt_trans (leq_refl n) (leq_trans l (ucb_counts_le _ _ _ _)))).
Qed.

(** The table with arm [i]'s [s]-th entry dropped is [0] there. *)
Example table_off_self {X : Type} (k : nat) (Z : nat -> X -> R) (enc : Fin (S k) -> nat -> nat)
  (i : Fin (S k)) (s n : nat) (x : X)
  : table_off k Z enc i s n i s x = 0.
Proof.
  unfold table_off, below_bound. destruct (dec (i = i)) as [_ | ni]; [| elim (ni idpath)].
  destruct (dec (s < s)%nat) as [l | _]; [elim (lt_irrefl _ l) | reflexivity].
Qed.
