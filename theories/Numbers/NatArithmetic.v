(** Arithmetic of the natural numbers: inequalities between truncated
    differences, sums and predecessors ([nataddsub_comm_ineq],
    [pred_preserves_lt], [sub_less_strict], [ineq_sub']).

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Nat.Arithmetic, lines 1–172 and 224–252; the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); its proofs are upstream's, over the
    kernel's Spaces.Nat.Core. The kernel's Spaces.Nat.Core has four of
    upstream's statements, which are not repeated: [nat_sub_add_ineq] is
    its [leq_sub_add_l], [predn_leq_n] its [pred_leq], [sub_less] its
    [leq_sub_l] and [ineq_sub] its [nat_sub_sub_cancel_r]. The rest of
    the module is Numbers/NatClimb.

    Contents:
    1. Truncated differences, sums and predecessors

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Spaces.Nat.Arithmetic (lines 1–172,
    224–252: nataddsub_comm_ineq_lemma to n_leq_m_n_leq_plus_m_k, ineq_sub');
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 179 upstream lines;
    mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Spaces.Nat.Core.

Local Set Universe Minimization ToSet.

Local Close Scope trunc_scope.
Local Open Scope nat_scope.

(** * 1. Truncated differences, sums and predecessors *)

Proposition nataddsub_comm_ineq_lemma (n m : nat)
  : n.+1 - m <= (n - m).+1.
Proof.
  revert m.
  simple_induction n n IHn.
  - simple_induction m m IHm; exact _.
  - intro m; simple_induction m m IHm.
    + apply leq_refl.
    + apply IHn.
Qed.

Proposition nataddsub_comm_ineq (n m k : nat)
  : (n + k) - m <= (n - m) + k.
Proof.
  simple_induction k k IHk.
  - destruct (nat_add_zero_r n)^, (nat_add_zero_r (n - m))^; constructor.
  - destruct (nat_add_succ_r n k)^.
    refine (leq_trans (nataddsub_comm_ineq_lemma (n+k) m) _).
    destruct (nat_add_succ_r (n - m) k)^.
    by apply leq_succ.
Qed.

Proposition i_lt_n_sum_m (n m i : nat)
  : i < n - m -> m <= n.
Proof.
  revert m i; simple_induction n n IHn.
  - intros m i l. simpl in l. contradiction (not_lt_zero_r _ _).
  - intros m i l. destruct m.
    + apply leq_zero_l.
    + apply leq_succ. simpl in l. exact (IHn m i l).
Qed.

Proposition predeqminus1 { n : nat } : n - 1 = nat_pred n.
Proof.
  simple_induction' n.
  - reflexivity.
  - apply nat_sub_zero_r.
Qed.

Proposition pred_equiv (k n : nat) : k < n -> k < S (nat_pred n).
Proof.
  intro ineq; destruct n.
  - contradiction (not_lt_zero_r _ _).
  - assumption.
Qed.

Proposition n_leq_pred_Sn (n : nat) : n <= S (nat_pred n).
Proof.
  destruct n; exact _.
Qed.

Proposition leq_implies_pred_lt (i n k : nat)
  : (n > i) -> n <= k -> nat_pred n < k.
Proof.
  intro ineq; destruct n.
  - contradiction (not_lt_zero_r i).
  - intro; assumption.
Qed.

Proposition pred_lt_implies_leq (n k : nat)
  : nat_pred n < k -> n <= k.
Proof.
  intro l; destruct n.
  - apply leq_zero_l.
  - assumption.
Qed.

Proposition lt_implies_pred_geq (i j : nat) : i < j -> i <= nat_pred j.
Proof.
  intro l; apply leq_pred in l; assumption.
Qed.

Proposition j_geq_0_lt_implies_pred_geq (i j k : nat)
  : i < j -> k.+1 <= j -> k <= nat_pred j.
Proof.
  intros l ineq.
  destruct j.
  - contradiction (not_lt_zero_r i).
  - by simpl; apply leq_pred'.
Qed.

Proposition pred_gt_implies_lt (i j : nat)
  : i < nat_pred j -> i.+1 < j.
Proof.
  intros ineq.
  assert (H := leq_succ ineq). assert (i < j) as X. {
    apply (@lt_lt_leq_trans _ (nat_pred j) _);
      [assumption  | apply pred_leq].
  }
  by rewrite <- (nat_succ_pred' j i).
Qed.

Proposition pred_preserves_lt {i n: nat} (p : i < n) m
  : (n < m) -> (nat_pred n < nat_pred m).
Proof.
  intro l.
  apply leq_pred'. destruct (symmetric_paths _ _ (nat_succ_pred' n i _)).
  set (k :=  transitive_lt i n m p l).
  destruct (symmetric_paths _ _ (nat_succ_pred' m i _)).
  assumption.
Qed.

Proposition sub_less_strict { n k : nat }
  : 0 < n -> 0 < k -> n - k < n.
Proof.
  intros l l'.
  unfold "<".
  destruct k, n;
  try (contradiction (not_lt_zero_r _ _)).
  simpl; apply leq_succ, leq_sub_l.
Qed.

Proposition n_leq_m_n_leq_plus_m_k (n m k : nat)
  : n <= m -> n <= m + k.
Proof.
  intro l; apply (leq_trans l); exact (leq_add_r m k).
Qed.

Lemma ineq_sub' (n k : nat) : k < n -> n - k = (n - k.+1).+1.
Proof.
  intro ineq.
  destruct n.
  - contradiction (not_lt_zero_r k).
  - change (n.+1 - k.+1) with (n - k). apply leq_pred' in ineq.
    by apply nat_sub_succ_l.
Qed.

