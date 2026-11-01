(** The pseudo-regret of explore-then-commit on a stochastic bandit with
    [k + 1] arms. ETC plays each arm [m] times in its first [m (k + 1)]
    rounds, then commits to an arm whose mean reward in those rounds is
    largest. When the rewards are independent and [1]-sub-Gaussian about
    the arm means [μ_i], and [Δ_i = μ_* - μ_i],
    [Σ_i Δ_i E T_i(n) ≤ m Σ_i Δ_i + (n - m (k + 1)) Σ_i Δ_i e^{-m Δ_i² / 4}].

    Original, following Lattimore and Szepesvári, Bandit Algorithms
    (Cambridge University Press, 2020), authors' free online edition:
    Algorithm 1 and Theorem 6.1, p. 92 (read on the rendered page), with
    Lemma 5.4 and Corollary 5.5, p. 78. As in the book's proof,
    [E T_i(n) = m + (n - m k) P (A_{mk+1} = i)] (6.2), committing to [i]
    needs [μ̂_i ≥ μ̂_b] for the best arm [b], and
    [μ̂_i - μ_i - (μ̂_b - μ_b)] is sub-Gaussian with proxy [2 / m]. Not
    the book's statement: the bound is on the pseudo-regret
    [Σ_i Δ_i E T_i(n)], which the book's (6.1) equates with the regret by
    its Lemma 4.5, not proved here. The rewards are one
    independent sequence [f t], the reward of round [t] when the arm is
    the schedule's [arm t]; the schedule is any one that plays each arm
    [m] times in the first [m (k + 1)] rounds (the book's is round
    robin), and the commit rule any measurable argmax of the explore
    means (the book breaks ties arbitrarily); [fin_argmax] is one.

    Contents:
    1. Indicators and sums over rounds
    2. The policy
    3. The explore means and their sub-Gaussian gap
    4. The probability of committing to an arm
    5. The expected counts and the pseudo-regret
    6. Committing by [fin_argmax]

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

  (** * 4. The probability of committing to an arm *)

  Context (c : X -> Fin (S k))
    (hc : forall x j, explore_mean k arm f m j x ≤ explore_mean k arm f m (c x) x)
    (mc : forall i, is_measurable (fun x => Build_HProp (c x = i))).

  Lemma prob_commit_le (i : Fin (S k))
    : P (fun x => Build_HProp (c x = i)) ≤ exp (- (INR m * (gap mu best i * gap mu best i)) / 4).
  Proof.
    assert (hM : 0 < INR m) by exact (INR_pos _ hm).
    pose proof (Rlt_Req_neq' _ hM) as hm0.
    destruct (dec (i = best)) as [e | hib].
    - (* [Δ_b = 0], and a probability is at most [1]. *)
      rewrite e. unfold gap.
      assert (z : exp (- (INR m * ((mu best - mu best) * (mu best - mu best))) / 4) = 1).
      { refine (ap exp _ @ exp_0). ring_paths. }
      rewrite z. exact (prob_le_one P _ (mc best)).
    - (* Committing to [i] puts the gap [D] at or above [Δ_i]. *)
      set (D := fun x => (explore_mean k arm f m i x - mu i)
                         - (explore_mean k arm f m best x - mu best)).
      assert (mD : IsMeasurableMap D).
      { unfold D. pose proof (measurable_explore_mean i).
        pose proof (measurable_explore_mean best).
        repeat first [apply measurable_real_plus | apply measurable_real_opp
                      | exact (measurable_real_const _) | assumption]. }
      assert (hs : 0 < 2 / INR m) by exact (Rmult_lt_0_compat _ _ Rlt_0_2 (Rinv_pos _ hM)).
      assert (hg : 0 ≤ gap mu best i) by (unfold gap; pose proof (hbest i); linarith).
      pose proof (subgaussian_tail P D (2 / INR m) hs (explore_gap_subgaussian i hib) _ hg)
        as ht.
      assert (sub : subset (fun x => Build_HProp (c x = i)) (ge_event D (gap mu best i))).
      { intros x ex. rewrite ge_event_at. cbn in ex |- *. pose proof (hc x best) as h.
        rewrite ex in h. unfold D, gap. linarith. }
      refine (Rle_trans _ _ _ (measure_mono P _ _ (mc i) (measurable_ge_event D _) sub) _).
      refine (Rle_trans _ _ _ ht _).
      refine (Rle_rewrite_r _ (Rle_refl _)). apply ap. field_paths.
      split; [exact (Rlt_Req_neq' _ (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2)) | exact hm0].
  Qed.

  (** * 5. The expected counts and the pseudo-regret *)

  (** (6.2): [T_i(n) = m + (n - m (k + 1)) 1{c = i}]. *)
  Lemma etc_count_split (n : nat) (hn : (m * S k <= n)%nat) (i : Fin (S k)) (x : X)
    : etc_count k arm m c n i x = INR m + (INR n - INR (m * S k)%nat) * ind (c x = i).
  Proof.
    set (N := (m * S k)%nat) in *.
    assert (en : n = (N + (n - N))%nat) by exact (nat_add_sub_r_cancel hn)^.
    set (d := (n - N)%nat) in *. clearbody d. rewrite en. clear en hn.
    unfold etc_count, sum_range at 1. rewrite (fold_range_add (IsMonoid0 := R_plus_monoid) _ N d).
    (* The first [N] rounds follow the schedule, the rest commit. *)
    assert (e1 : fold_range plus 0 (fun t => ind (etc_action k arm m c t x = i)) N
                 = sum_range (fun t => ind (arm t = i)) N).
    { apply fold_range_ext. intros t ht. unfold etc_action.
      destruct (dec (t < m * S k)%nat) as [_ | nt]; [reflexivity | elim (nt ht)]. }
    assert (e2 : forall j, ind (etc_action k arm m c (N + j)%nat x = i) = ind (c x = i)).
    { intro j. unfold etc_action.
      destruct (dec (N + j < m * S k)%nat) as [h | _]; [| reflexivity].
      elim (lt_irrefl N (lt_leq_lt_trans (leq_add_r N j) h)). }
    rewrite e1, (hcount i), (fold_range_ext _ _ _ _ d (fun j _ => e2 j)), INR_add.
    assert (sc : forall K e, fold_range plus 0 (fun _ : nat => K) e = INR e * K).
    { intros K e. induction e as [| e IH]; [change (0 = 0 * K); ring_paths |].
      rewrite fold_range_succ, IH. change ((INR e) * K + K = (1 + INR e) * K). ring_paths. }
    rewrite sc. ring_paths.
  Qed.

  Lemma expect_etc_count (n : nat) (hn : (m * S k <= n)%nat) (i : Fin (S k))
    : expectation P (etc_count k arm m c n i)
      = INR m + (INR n - INR (m * S k)%nat) * P (fun x => Build_HProp (c x = i)).
  Proof.
    set (E := fun x => Build_HProp (c x = i)).
    set (K := INR n - INR (m * S k)%nat).
    assert (e : etc_count k arm m c n i = fun x => INR m + K * rind E x).
    { apply path_forall; intro x. rewrite (etc_count_split n hn i x). apply ap, ap.
      destruct (dec (c x = i)) as [h | h].
      - rewrite (ind_in _ h), rind_in; [reflexivity | exact h].
      - rewrite (ind_out _ h), rind_out; [reflexivity | exact h]. }
    rewrite e.
    pose proof (measurable_rind E (mc i)) as mr.
    assert (ir : IsIntegrable (pmeasure P) (fun x => K * rind E x)).
    { pose proof (integrable_prind P E (mc i)) as ii.
      apply (integrable_scal _ K (rind E)). }
    pose proof (integrable_const P (INR m)) as ic.
    rewrite (expectation_plus P (fun _ => INR m) (fun x => K * rind E x)).
    rewrite expectation_const, (expectation_scal P K (rind E)), (expectation_rind P E (mc i)).
    - reflexivity.
    - exact _.
  Qed.

  (** Theorem 6.1, for the pseudo-regret. *)
  Theorem etc_regret (n : nat) (hn : (m * S k <= n)%nat)
    : sum_fin (S k) (fun i => gap mu best i * expectation P (etc_count k arm m c n i))
      ≤ INR m * sum_fin (S k) (gap mu best)
        + (INR n - INR (m * S k)%nat)
          * sum_fin (S k) (fun i => gap mu best i
                                    * exp (- (INR m * (gap mu best i * gap mu best i)) / 4)).
  Proof.
    set (K := INR n - INR (m * S k)%nat).
    assert (hK : 0 ≤ K) by (unfold K; pose proof (INR_le _ _ hn); linarith).
    set (B := fun i => exp (- (INR m * (gap mu best i * gap mu best i)) / 4)).
    (* Term by term: [Δ_i (m + K P (c = i)) ≤ m Δ_i + K Δ_i e^{-m Δ_i² / 4}]. *)
    assert (pt : forall i, gap mu best i * expectation P (etc_count k arm m c n i)
                           ≤ INR m * gap mu best i + K * (gap mu best i * B i)).
    { intro i. rewrite (expect_etc_count n hn i).
      assert (hg : 0 ≤ gap mu best i) by (unfold gap; pose proof (hbest i); linarith).
      pose proof (Rmult_le_compat_l _ _ _ hK (prob_commit_le i)) as h1.
      pose proof (Rmult_le_compat_l _ _ _ hg h1) as h2.
      fold K. unfold B.
      refine (Rle_rewrite_l (x := INR m * gap mu best i
                                  + gap mu best i * (K * P (fun x => Build_HProp (c x = i))))
                _ _); [ring_paths |].
      refine (Rle_rewrite_r (y := INR m * gap mu best i
                                  + gap mu best i
                                    * (K * exp (- (INR m * (gap mu best i * gap mu best i)) / 4)))
                _ _); [ring_paths |].
      exact (Rplus_le_compat_l _ _ _ h2). }
    refine (Rle_trans _ _ _ (sum_fin_le _ _ _ pt) _).
    rewrite sum_fin_plus, <- !sum_fin_mult_l. exact (Rle_refl _).
  Qed.

End Regret.

(** * 6. Committing by [fin_argmax] *)

(** One step of [fin_argmax]: the last arm wins unless the argmax of the
    others is strictly larger. *)
Lemma fin_argmax_succ (n : nat) (h : Fin (S (S n)) -> R)
  : (fin_argmax (S n) h).1
    = match Rle_lt_dec (h (inl (fin_argmax n (fun j => h (inl j))).1)) (h (inr tt)) with
      | inl _ => inr tt
      | inr _ => inl (fin_argmax n (fun j => h (inl j))).1
      end.
Proof.
  unfold fin_argmax at 1. cbn [FinArgmax.fin_argmax_by nat_rect]. unfold FiniteArgmax.Rle_dich.
  destruct (Rle_lt_dec _ _); reflexivity.
Qed.

Section FinArgmax.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}.

  (** A set with the same points as a measurable set is measurable. *)
  Lemma measurable_iff (U V : X -> HProp) (mU : is_measurable U) (h : forall x, U x <-> V x)
    : is_measurable V.
  Proof.
    assert (e : U = V).
    { apply path_forall; intro x. exact (TruncType.path_iff_hprop_uncurried (h x)). }
    rewrite <- e. exact mU.
  Qed.

  (** Points where every one of finitely many measurable sets holds. *)
  Lemma measurable_forall_fin (n : nat) (U : Fin n -> X -> HProp)
    (mU : forall j, is_measurable (U j))
    : is_measurable (fun x => Build_HProp (forall j, U j x)).
  Proof.
    induction n as [| n IH].
    - refine (measurable_complement_of _ _ measurable_bot _). intro x. split.
      + intros _ b. exact b.
      + intros _ [].
    - pose proof (measurable_meet _ _ (IH (fun j => U (inl j)) (fun j => mU (inl j)))
                    (mU (inr tt))) as hm.
      refine (measurable_iff _ _ hm _). intro x. cbn. split.
      + intros [a b] [j | []]; [exact (a j) | exact b].
      + intro a. exact (fun j => a (inl j), a (inr tt)).
  Qed.

  (** The arm [fin_argmax] picks is a measurable function of measurable values. *)
  Lemma measurable_fin_argmax (n : nat) (g : Fin (S n) -> X -> R)
    (mg : forall j, IsMeasurableMap (g j)) (i : Fin (S n))
    : is_measurable (fun x => Build_HProp ((fin_argmax n (fun j => g j x)).1 = i)).
  Proof.
    revert g mg i. induction n as [| n IH]; intros g mg i.
    - (* One arm: the event is everything. *)
      refine (measurable_complement_of _ _ measurable_bot _). intro x. split.
      + intros _ b. exact b.
      + intros _. destruct i as [[] | []]. reflexivity.
    - set (k0 := fun x => (fin_argmax n (fun j => g (inl j) x)).1).
      assert (hk0 : forall x j, g (inl j) x ≤ g (inl (k0 x)) x)
        by (intros x j; exact ((fin_argmax n (fun j => g (inl j) x)).2 j)).
      assert (md : forall a b, is_measurable (ge_event (fun x => g b x - g a x) 0)).
      { intros a b. apply measurable_ge_event. apply measurable_real_plus;
          [exact (mg b) | apply measurable_real_opp; exact (mg a)]. }
      destruct i as [j | []].
      + (* The last arm loses: [k0 = j] and [g (inl j)] is strictly larger. *)
        pose proof (measurable_compl _ (md (inl j) (inr tt))) as mlt.
        pose proof (measurable_meet _ _ (IH (fun j => g (inl j)) (fun j => mg (inl j)) j) mlt)
          as hm.
        refine (measurable_iff _ _ hm _). intro x.
        change ((k0 x = j) * ~ (0 ≤ g (inr tt) x - g (inl j) x)
                <-> (fin_argmax n.+1 (fun j0 => g j0 x)).1 = inl j).
        rewrite fin_argmax_succ.
        change ((k0 x = j) * ~ (0 ≤ g (inr tt) x - g (inl j) x)
                <-> match Rle_lt_dec (g (inl (k0 x)) x) (g (inr tt) x) with
                    | inl _ => inr tt
                    | inr _ => inl (k0 x)
                    end = inl j).
        split.
        * intros [e l]. destruct (Rle_lt_dec (g (inl (k0 x)) x) (g (inr tt) x)) as [l' | l'].
          -- elim l. rewrite e in l'. linarith.
          -- exact (ap inl e).
        * destruct (Rle_lt_dec (g (inl (k0 x)) x) (g (inr tt) x)) as [l' | l']; intro e.
          -- elim (inr_ne_inl _ _ e).
          -- pose proof (path_sum_inl _ e) as e'. refine (e', _). intro u.
             rewrite e' in l'. linarith.
      + (* The last arm wins: it is at least every other. *)
        pose proof (measurable_forall_fin (S n) _ (fun j => md (inl j) (inr tt))) as hm.
        refine (measurable_iff _ _ hm _). intro x.
        change ((forall j, 0 ≤ g (inr tt) x - g (inl j) x)
                <-> (fin_argmax n.+1 (fun j0 => g j0 x)).1 = inr tt).
        rewrite fin_argmax_succ.
        change ((forall j, 0 ≤ g (inr tt) x - g (inl j) x)
                <-> match Rle_lt_dec (g (inl (k0 x)) x) (g (inr tt) x) with
                    | inl _ => inr tt
                    | inr _ => inl (k0 x)
                    end = inr tt).
        destruct (Rle_lt_dec (g (inl (k0 x)) x) (g (inr tt) x)) as [l | l]; split.
        * intros _. reflexivity.
        * intros _ j. pose proof (hk0 x j). linarith.
        * intro a. pose proof (a (k0 x)). elim (Rlt_irrefl (g (inr tt) x)). linarith.
        * intro e. elim (inl_ne_inr _ _ e).
  Qed.

End FinArgmax.

Section CommitArgmax.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (k : nat) (mu : Fin (S k) -> R) (best : Fin (S k)) (hbest : forall j, mu j ≤ mu best)
    (arm : nat -> Fin (S k)) (f : nat -> X -> R)
    (mf : forall t, IsMeasurableMap (f t)) (hind : IndependentRVSeq P f)
    (hsg : forall t, SubGaussian P (fun x => f t x - mu (arm t)) 1)
    (m : nat) (hm : (0 < m)%nat)
    (hcount : forall i, sum_range (fun t => ind (arm t = i)) (m * S k)%nat = INR m).

  (** Theorem 6.1, for the pseudo-regret, with [fin_argmax] as the commit rule. *)
  Corollary etc_regret_fin_argmax (n : nat) (hn : (m * S k <= n)%nat)
    : sum_fin (S k) (fun i => gap mu best i
                              * expectation P (etc_count k arm m (commit k arm f m) n i))
      ≤ INR m * sum_fin (S k) (gap mu best)
        + (INR n - INR (m * S k)%nat)
          * sum_fin (S k) (fun i => gap mu best i
                                    * exp (- (INR m * (gap mu best i * gap mu best i)) / 4)).
  Proof.
    refine (etc_regret P k mu best hbest arm f mf hind hsg m hm hcount (commit k arm f m) _ _
              n hn).
    - intros x j. exact ((fin_argmax k (fun i => explore_mean k arm f m i x)).2 j).
    - intro i. exact (measurable_fin_argmax k _ (measurable_explore_mean k arm f mf m) i).
  Qed.

End CommitArgmax.
