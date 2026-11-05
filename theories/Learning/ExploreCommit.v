(** Explore-then-commit on a stochastic bandit with [k + 1] arms: the
    policy and the mean rewards of its exploration rounds. ETC plays
    each arm [m] times in its first [m (k + 1)] rounds, then commits to
    an arm whose mean reward in those rounds is largest. When the
    rewards are independent and [1]-sub-Gaussian about the arm means
    [μ_i], the gap [μ̂_i - μ_i - (μ̂_b - μ_b)] between the explore means
    of an arm and the best arm [b] is sub-Gaussian with proxy [2 / m]
    ([explore_gap_subgaussian]); ExploreCommitRegret bounds the
    pseudo-regret from it.

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    Algorithm 1 and the proof of Theorem 6.1, p. 92 (read on the
    rendered page), with Lemma 5.4 and Corollary 5.5, p. 78. The rewards
    are one independent sequence [f t], the reward of round [t] when the
    arm is the schedule's [arm t]; the schedule is any one that plays
    each arm [m] times in the first [m (k + 1)] rounds (the book's is
    round robin).

    Contents:
    1. Indicators and sums over rounds
    2. The policy
    3. The explore means and their sub-Gaussian gap

    Layer: Learning.
    Dependencies: Probability SubGaussian, Hoeffding, Independence,
    MarkovIntegral, LebesgueExpectation, ProbabilityMeasure; Measure
    IndicatorReal, MeasureMonotone, MeasurableReal, Integrable, Borel,
    MeasurableMap, SigmaAlgebra; Analysis Exp, FiniteArgmax;
    Combinatorics FiniteSum, FiniteSumRing, ListSum; Reals Axioms,
    Derived, Ring, Order, Inequalities, Archimedean; Numbers Linarith;
    Hierarchy FinSets, RangeSum, Operations, Notations, HPropLattice,
    Subsets; HoTT Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Operations Notations HPropLattice
  Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp FiniteArgmax.
From Quince.Combinatorics Require Import FiniteSum FiniteSumRing ListSum.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  MeasureMonotone IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral
  Independence SubGaussian Hoeffding.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Indicators and sums over rounds *)

(** [1] when [A] holds, [0] otherwise. *)
Definition ind (A : Type) `{Decidable A} : R := if dec A then 1 else 0.

Example ind_true : ind (0%nat = 0%nat) = 1.
Proof. reflexivity. Qed.

Lemma ind_in (A : Type) `{Decidable A} (a : A) : ind A = 1.
Proof. unfold ind. destruct (dec A) as [_ | n]; [reflexivity | elim (n a)]. Qed.

Lemma ind_out (A : Type) `{Decidable A} (n : ~ A) : ind A = 0.
Proof. unfold ind. destruct (dec A) as [a | _]; [elim (n a) | reflexivity]. Qed.

(** * 2. The policy *)

Section Policy.

  Context {X : Type} (k : nat) (arm : nat -> Fin (S k)) (f : nat -> X -> R) (m : nat).

  (** [μ̂_i]: arm [i]'s mean reward in the first [m (k + 1)] rounds. *)
  Definition explore_mean (i : Fin (S k)) (x : X) : R
    := sum_range (fun t => ind (arm t = i) * f t x) (m * S k)%nat / INR m.

  (** The commit rule [fin_argmax]: ties go to the arm it lists last. *)
  Definition commit (x : X) : Fin (S k) := (fin_argmax k (fun i => explore_mean i x)).1.

  (** ETC with commit rule [c]: the schedule, then [c]. *)
  Definition etc_action (c : X -> Fin (S k)) (t : nat) (x : X) : Fin (S k)
    := if dec (t < m * S k)%nat then arm t else c x.

  (** [T_i(n)], the number of the first [n] rounds that play arm [i]. *)
  Definition etc_count (c : X -> Fin (S k)) (n : nat) (i : Fin (S k)) (x : X) : R
    := sum_range (fun t => ind (etc_action c t x = i)) n.

End Policy.

(** [Δ_i = μ_* - μ_i]. *)
Definition gap {k : nat} (mu : Fin (S k) -> R) (best i : Fin (S k)) : R := mu best - mu i.

(** One arm paying [1] for two rounds: its explore mean is [1]. *)
Example explore_mean_one
  : explore_mean (X := Unit) 0 (fun _ => inr tt) (fun _ _ => 1) 2 (inr tt) tt = 1.
Proof.
  change ((0 + ind (inr tt = inr tt :> Fin 1) * 1 + ind (inr tt = inr tt :> Fin 1) * 1)
          / (1 + (1 + 0)) = 1).
  rewrite (ind_in _ idpath). field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
Qed.

(** One arm, explored once: in the first three rounds it is played three times. *)
Example etc_count_one
  : etc_count (X := Unit) 0 (fun _ => inr tt) 1 (fun _ => inr tt) 3 (inr tt) tt = 3.
Proof. unfold etc_count. cbn. unfold ind. cbn. ring_paths. Qed.

(** With one arm, [fin_argmax] commits to it. *)
Example commit_one : commit (X := Unit) 0 (fun _ => inr tt) (fun _ _ => 1) 1 tt = inr tt.
Proof. reflexivity. Qed.

Example etc_action_explore
  : etc_action (X := Unit) 1 (fun _ => inr tt) 1 (fun _ => inl (inr tt)) 0 tt = inr tt.
Proof. reflexivity. Qed.

Example gap_best {k : nat} (mu : Fin (S k) -> R) (best : Fin (S k)) : gap mu best best = 0.
Proof. unfold gap. ring_paths. Qed.

(** * 3. The explore means and their sub-Gaussian gap *)

Section Regret.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (k : nat) (mu : Fin (S k) -> R) (best : Fin (S k)) (hbest : forall j, mu j ≤ mu best)
    (arm : nat -> Fin (S k)) (f : nat -> X -> R)
    (mf : forall t, IsMeasurableMap (f t)) (hind : IndependentRVSeq P f)
    (hsg : forall t, SubGaussian P (fun x => f t x - mu (arm t)) 1)
    (m : nat) (hm : (0 < m)%nat)
    (hcount : forall i, sum_range (fun t => ind (arm t = i)) (m * S k)%nat = INR m).

  Lemma measurable_explore_mean (i : Fin (S k)) : IsMeasurableMap (explore_mean k arm f m i).
  Proof.
    unfold explore_mean.
    apply measurable_real_mult; [| exact (measurable_real_const _)].
    apply (measurable_sum_range (fun t x => ind (arm t = i) * f t x)). intro t.
    apply measurable_real_scal. exact (mf t).
  Qed.

  (** [μ̂_i - μ_i - (μ̂_b - μ_b)] is sub-Gaussian with proxy [2 / m]. *)
  Lemma explore_gap_subgaussian (i : Fin (S k)) (hib : i <> best)
    : SubGaussian P (fun x => (explore_mean k arm f m i x - mu i)
                              - (explore_mean k arm f m best x - mu best)) (2 / INR m).
  Proof.
    assert (hM : 0 < INR m) by exact (INR_pos _ hm).
    pose proof (Rlt_Req_neq' _ hM) as hm0.
    (* The gap is [Σ_t c_t (f_t - μ_{arm t})], [c_t = (1{arm t = i} - 1{arm t = b}) / m]. *)
    set (a := fun t => ind (arm t = i)). set (b := fun t => ind (arm t = best)).
    set (c := fun t => (a t - b t) / INR m).
    set (g := fun t x => c t * (f t x - mu (arm t))).
    assert (mh : forall t, IsMeasurableMap (fun y : R => c t * (y - mu (arm t)))).
    { intro t. pose proof (issigmaalgebra_R (H := _)) as sR.
      apply measurable_real_scal. apply measurable_real_plus;
        [exact measurable_idmap | exact (measurable_real_const _)]. }
    assert (mg : forall t, IsMeasurableMap (g t)).
    { intro t. apply measurable_real_scal. apply measurable_real_plus;
        [exact (mf t) | exact (measurable_real_const _)]. }
    assert (ig : IndependentRVSeq P g)
      by exact (independent_seq_compose P f hind (fun t y => c t * (y - mu (arm t))) mh).
    pose proof (subgaussian_sum P g mg ig (fun t => c t * c t * 1)
                  (fun t => subgaussian_scal P _ _ (c t) (hsg t)) (m * S k)%nat) as hg.
    assert (pa : forall t, a t * mu (arm t) = a t * mu i).
    { intro t. unfold a, ind. destruct (dec (arm t = i)) as [e | _]; [rewrite e |]; ring_paths. }
    assert (pb : forall t, b t * mu (arm t) = b t * mu best).
    { intro t. unfold b, ind.
      destruct (dec (arm t = best)) as [e | _]; [rewrite e |]; ring_paths. }
    assert (sg : forall n x, sum_range (fun t => g t x) n
       = (sum_range (fun t => a t * f t x) n - sum_range (fun t => b t * f t x) n
          - (mu i * sum_range a n - mu best * sum_range b n)) / INR m).
    { intros n x. induction n as [| n IH].
      - change (0 = (0 - 0 - (mu i * 0 - mu best * 0)) / INR m). field_paths. exact hm0.
      - change (sum_range (fun t => g t x) n + g n x
          = (sum_range (fun t => a t * f t x) n + a n * f n x
             - (sum_range (fun t => b t * f t x) n + b n * f n x)
             - (mu i * (sum_range a n + a n) - mu best * (sum_range b n + b n))) / INR m).
        rewrite IH. unfold g, c.
        assert (e : (a n - b n) / INR m * (f n x - mu (arm n))
                    = (a n * f n x - b n * f n x - (a n * mu (arm n) - b n * mu (arm n)))
                      / INR m) by (field_paths; exact hm0).
        rewrite e, pa, pb. field_paths. exact hm0. }
    (* Since [i ≠ b], [c_t² = (1{arm t = i} + 1{arm t = b}) / m²]. *)
    assert (pc : forall t, c t * c t * 1 = (a t + b t) / (INR m * INR m)).
    { intro t. unfold c, a, b, ind.
      destruct (dec (arm t = i)) as [e1 | n1]; destruct (dec (arm t = best)) as [e2 | n2].
      - elim (hib (e1^ @ e2)).
      - field_paths. exact hm0.
      - field_paths. exact hm0.
      - field_paths. exact hm0. }
    assert (sc : forall n, sum_range (fun t => c t * c t * 1) n
                           = (sum_range a n + sum_range b n) / (INR m * INR m)).
    { intro n. induction n as [| n IH].
      - change (0 = (0 + 0) / (INR m * INR m)). field_paths. exact hm0.
      - change (sum_range (fun t => c t * c t * 1) n + c n * c n * 1
                = (sum_range a n + a n + (sum_range b n + b n)) / (INR m * INR m)).
        rewrite IH, pc. field_paths. exact hm0. }
    assert (ha : sum_range a (m * S k)%nat = INR m) by exact (hcount i).
    assert (hb : sum_range b (m * S k)%nat = INR m) by exact (hcount best).
    assert (ef : (fun x => sum_range (fun t => g t x) (m * S k)%nat)
                 = (fun x => (explore_mean k arm f m i x - mu i)
                             - (explore_mean k arm f m best x - mu best))).
    { apply path_forall; intro x. rewrite sg, ha, hb. unfold explore_mean, a, b.
      field_paths. exact hm0. }
    assert (ep : sum_range (fun t => c t * c t * 1) (m * S k)%nat = 2 / INR m).
    { rewrite sc, ha, hb. field_paths. exact hm0. }
    rewrite ef, ep in hg. exact hg.
  Qed.

End Regret.
