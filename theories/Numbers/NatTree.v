(** The naturals as a metric tree: Numbers/Nat's [nat_distance] is
    zero only on the diagonal and satisfies the triangle inequality, and
    the step from [m] towards [n] is the neighbour of [n] on the side of
    [m]; so [nat] is an [IsMetricTree] of Combinatorics/MetricTree.

    Translated from UniMath.Combinatorics.MetricTree ([nat_tree]; Daniel
    R. Grayson) into the Coq-HoTT foundation. Differences: the distance
    is Numbers/Nat's, the sum of the two truncated differences, where
    upstream uses MoreFoundations.Nat's [nat_dist]; the triangle
    inequality goes through the bounds [n ≤ m + d n m], and the step is
    [S n] or [nat_pred n] by the kernel's [leq_dichotomy].

    Contents:
    1. Distance lemmas
    2. The step
    3. The metric tree; examples

    Layer: Numbers.

    Provenance: UniMath; module UniMath.Combinatorics.MetricTree (nat_tree);
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 102 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Combinatorics Require Import MetricTree.
From Quince.Numbers Require Import Nat.
Local Open Scope nat_scope.

(** * 1. Distance lemmas *)

Lemma nat_distance_add_r (n k : nat) : nat_distance n (n + k) = k.
Proof.
  unfold nat_distance; cbn [plus plus_nat].
  rewrite nat_sub_r_add, nat_sub_cancel.
  exact (nat_add_sub_cancel_l k n).
Qed.

Lemma nat_distance_add_l (n k : nat) : nat_distance (n + k) n = k.
Proof. exact (nat_distance_comm _ _ @ nat_distance_add_r n k). Qed.

Lemma nat_distance_succ_r (n : nat) : nat_distance n (S n) = 1.
Proof. induction n as [| n IH]. - reflexivity. - exact IH. Qed.

Lemma nat_distance_succ_l (n : nat) : nat_distance (S n) n = 1.
Proof. exact (nat_distance_comm _ _ @ nat_distance_succ_r n). Qed.

Lemma nat_distance_zero (n m : nat) (e : nat_distance n m = 0) : n = m.
Proof.
  destruct (nat_distance_spec n m) as [p | p].
  - exact ((nat_add_zero_r n)^ @ ap (nat_add n) e^ @ p).
  - exact ((nat_add_zero_r m)^ @ ap (nat_add m) e^ @ p)^.
Qed.

Lemma nat_le_add_distance (n m : nat) : n <= m + nat_distance n m.
Proof.
  destruct (nat_distance_spec n m) as [p | p]; unfold plus, plus_nat in p.
  - refine (leq_trans (leq_add_r n (nat_distance n m)) _).
    rewrite p. exact (leq_add_r _ _).
  - rewrite p. exact (leq_refl n).
Qed.

Lemma nat_distance_le_of (n m k : nat) (p : n <= m + k) (q : m <= n + k)
  : nat_distance n m <= k.
Proof.
  destruct (nat_distance_spec n m) as [e | e]; unfold plus, plus_nat in e.
  - rewrite <- e in q. exact (leq_reflects_add_l n q).
  - rewrite <- e in p. exact (leq_reflects_add_l m p).
Qed.

Lemma nat_distance_trans (x y z : nat)
  : nat_distance x z <= nat_distance x y + nat_distance y z.
Proof.
  apply nat_distance_le_of.
  - refine (leq_trans (nat_le_add_distance x y) _).
    refine (leq_trans (nat_add_r_monotone _ (nat_le_add_distance y z)) _).
    rewrite <- nat_add_assoc, (nat_add_comm (nat_distance y z)). exact (leq_refl _).
  - refine (leq_trans (nat_le_add_distance z y) _).
    rewrite (nat_distance_comm z y).
    refine (leq_trans (nat_add_r_monotone _ (nat_le_add_distance y x)) _).
    rewrite (nat_distance_comm y x), <- nat_add_assoc. exact (leq_refl _).
Qed.

(** * 2. The step *)

(** From [m] towards [n]: the neighbour of [n] on the side of [m]. *)
Definition nat_step (m n : nat) (ne : m <> n) : nat
  := match leq_dichotomy m n with
     | inl _ => nat_pred n
     | inr _ => S n
     end.

Lemma nat_step_laws (m n : nat) (ne : m <> n)
  : (S (nat_distance m (nat_step m n ne)) = nat_distance m n)
    * (nat_distance (nat_step m n ne) n = 1).
Proof.
  unfold nat_step. destruct (leq_dichotomy m n) as [p | q].
  - pose proof (nat_distance_le p) as e. unfold plus, plus_nat in e. revert e.
    generalize (nat_distance m n) as j. intros j e. destruct e.
    destruct j as [| k].
    + elim (ne (nat_add_zero_r m)^).
    + rewrite nat_add_succ_r. split.
      * exact (ap S (nat_distance_add_r m k)).
      * exact (nat_distance_succ_r _).
  - pose proof (nat_distance_le q) as e. unfold plus, plus_nat in e. revert e.
    generalize (nat_distance (S n) m) as j. intros j e. destruct e. split.
    + refine (ap S (nat_distance_add_l (S n) j) @ _).
      change (S n + j) with (S (n + j)). rewrite <- nat_add_succ_r.
      exact (nat_distance_add_l n (S j))^.
    + exact (nat_distance_succ_l n).
Qed.

(** * 3. The metric tree *)

Global Instance ismetrictree_nat : IsMetricTree nat_distance nat_step.
Proof.
  constructor.
  - exact nat_distance_refl.
  - exact nat_distance_zero.
  - exact nat_distance_comm.
  - exact nat_distance_trans.
  - exact (fun m n ne => fst (nat_step_laws m n ne)).
  - exact (fun m n ne => snd (nat_step_laws m n ne)).
Qed.

Definition nat_tree : MetricTree := Build_MetricTree nat nat_distance nat_step _.

Local Definition two_ne_five : 2 <> 5
  := fun e => neq_nat_zero_succ 2 (path_nat_succ _ _ (path_nat_succ _ _ e)).

Example nat_step_2_5 : nat_step 2 5 two_ne_five = 4 := idpath.
Example nat_step_5_2 : nat_step 5 2 (fun e => two_ne_five e^) = 3 := idpath.
