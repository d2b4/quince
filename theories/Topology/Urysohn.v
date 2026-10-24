(** Urysohn's lemma. In a normal space, disjoint closed [A] and [B] have
    a continuous [f : X -> [0, 1]] that is [0] on [A] and [1] on [B]
    ([urysohn]), given dependent choice on [nat * dyadic_stage X].

    The stages of Topology/UrysohnStages give opens [V_{k/2^n}] and opens
    [W_{k/2^n}] separating each from the next. [f x] is the infimum of
    the [k / 2^n] with [x] in [V_{k/2^n}] ([dyadic_inf], Badzioch's
    Lemma 10.2), at most [1] because the stages are the whole space past
    [2^n]. The set [{f < a}] is the union of the [V_{k/2^n}] with
    [k / 2^n < a], and for [0 ≤ a] the set [{a < f}] is the union of the
    [W_{k/2^n}] with [a < k / 2^n]: both unions are indexed by
    [nat * nat]. A real function whose strict sublevel and superlevel
    sets are open is continuous ([continuous_of_level_sets]).

    Original, following Badzioch, MTH 427/527 Introduction to Topology I
    (lecture notes, University at Buffalo, dated 2018-08-07): Theorem
    10.1 (p. 66), Lemma 10.2 (pp. 66-67) and the proof of 10.1 (p. 68).

    Contents:
    1. Continuity from strict level sets
    2. The function of a sequence of stages
    3. Urysohn's lemma

    Layer: Topology.
    Dependencies: Space, Compact, Metric, RealMetric, DistSet, Normal,
    Dyadic, UrysohnStages; Numbers Linarith; Reals Axioms, Derived,
    Ring, Order, Inequalities, Abs, Dist, Completeness; Analysis
    IntervalCover; Hierarchy Operations, Notations, HPropLattice,
    Subsets, DependentChoice; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets
  DependentChoice.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import IntervalCover.
From Quince.Topology Require Import Space Compact Metric RealMetric DistSet Normal Dyadic
  UrysohnStages.

Local Open Scope hierarchy_scope.

(** * 1. Continuity from strict level sets *)

Section LevelSets.

  Context `{Univalence} {X : Type} `{IsTopology X}.

  #[local] Existing Instance open_R.

  (** An open of [R] is a union of intervals [(c - e, c + e)], so its preimage is a union of
      meets of the two level sets. *)
  Lemma continuous_of_level_sets (g : X -> R)
    (hlt : forall a, is_open (fun x => Build_HProp (g x < a)))
    (hgt : forall a, is_open (fun x => Build_HProp (a < g x)))
    : IsContinuous g.
  Proof.
    intros V oV.
    pose (I := {ce : R * R & subset (ball Rdist (fst ce) (snd ce)) V}).
    refine (open_of_cover (preimage g V)
              (fun i : I => (fun x => Build_HProp (fst i.1 - snd i.1 < g x))
                            ⊓ (fun x => Build_HProp (g x < fst i.1 + snd i.1))) _ _ _).
    - intros i. apply open_meet; [apply hgt | apply hlt].
    - intros [[c e] s] x [h1 h2]. apply s. cbn in *. unfold Rdist.
      apply Rabs_def1; linarith.
    - intros x v. pose proof (fst (open_metric_iff Rdist V) oV (g x) v) as h.
      strip_truncations. destruct h as [e [pe s]]. refine (tr (((g x, e); s); _)).
      cbn. split; linarith.
  Qed.

End LevelSets.


Section DyadicInf.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsTopology X}
    (u : nat -> dyadic_stage X) (gu : forall n, dyadic_stage_good n (u n))
    (ru : forall n, dyadic_stage_refines (u n) (u (S n))).

  #[local] Existing Instance open_R.

  Lemma dyadic_stage_iter (j n k : nat) (x : X)
    : fst (u (j + n)%nat) (double_iter j k) x <-> fst (u n) k x.
  Proof.
    induction j as [| j IH]; [exact (idmap, idmap) |].
    pose proof (ru (j + n)%nat (double_iter j k) x) as r.
    exact (fun v => fst IH (fst r v), fun v => snd r (snd IH v)).
  Qed.

  Lemma dyadic_stage_mono_level (n k k' : nat) (l : (k <= k')%nat) (x : X) (v : fst (u n) k x)
    : fst (u n) k' x.
  Proof.
    induction l as [| m l IH]; [exact v |].
    exact (separates_subset _ _ _ (snd (fst (gu n)) m) x IH).
  Qed.

  (** [V_r] lies in [V_r'] when [r ≤ r'], compared at a common level. *)
  Lemma dyadic_stage_mono (k n k' m : nat) (h : dyadic k n ≤ dyadic k' m) (x : X)
    (v : fst (u n) k x)
    : fst (u m) k' x.
  Proof.
    pose proof (snd (dyadic_stage_iter m n k x) v) as va. rewrite (nat_add_comm m n) in va.
    assert (ea : dyadic (double_iter m k) (n + m) = dyadic k n)
      by (rewrite <- (nat_add_comm m n); exact (dyadic_iter m k n)).
    pose proof (dyadic_iter n k' m) as eb.
    apply (fst (dyadic_stage_iter n m k' x)). refine (dyadic_stage_mono_level _ _ _ _ x va).
    apply (dyadic_le_nat _ _ (n + m)%nat). rewrite ea, eb. exact h.
  Qed.

  (** The infimum of the dyadics [k / 2^n] with [x] in [V_{k/2^n}]. *)
  Lemma dyadic_inf_spec (x : X)
    : {c : R & (forall k n, fst (u n) k x -> c ≤ dyadic k n)
               * (forall r, (forall k n, fst (u n) k x -> r ≤ dyadic k n) -> r ≤ c)
               * (forall e, 0 < e -> merely {kn : nat * nat & fst (u (snd kn)) (fst kn) x
                                                 * (dyadic (fst kn) (snd kn) < c + e)})}%type.
  Proof.
    pose (E0 := fun r : R => Build_HProp (merely {kn : nat * nat & (fst (u (snd kn)) (fst kn) x
                                                 * (r = - dyadic (fst kn) (snd kn)))%type})).
    pose (E := fun r : R => resize_hprop (E0 r)).
    assert (inE : forall k n, fst (u n) k x -> E (- dyadic k n)).
    { intros k n v. exact (snd (resize_hprop_iff _) (tr ((k, n); (v, idpath)))). }
    assert (ubE : is_upper_bound E 0).
    { intros r hr. apply (fst (resize_hprop_iff _)) in hr.
      strip_truncations. destruct hr as [[k n] [_ e]]. rewrite e.
      pose proof (dyadic_nonneg k n). linarith. }
    destruct (completeness E (tr (0; ubE)) (tr (- dyadic 2 0; inE 2%nat 0%nat (snd (gu 0%nat) 2%nat x (leq_refl _)))))
      as [m [ub least]].
    refine (- m; ((_, _), _)).
    - intros k n v. pose proof (ub _ (inE k n v)). linarith.
    - intros r hr. assert (ubr : is_upper_bound E (- r)).
      { intros t ht. apply (fst (resize_hprop_iff _)) in ht.
        strip_truncations. destruct ht as [[k n] [v e]]. rewrite e.
        pose proof (hr k n v). linarith. }
      pose proof (least _ ubr). linarith.
    - intros e he. pose proof (lub_approx E m e (ub, least) he) as h.
      strip_truncations. destruct h as [r [er lr]]. apply (fst (resize_hprop_iff _)) in er.
      strip_truncations. destruct er as [[k n] [v ea]]. refine (tr ((k, n); (v, _))).
      rewrite ea in lr. cbn. linarith.
  Qed.

  Definition dyadic_inf (x : X) : R := (dyadic_inf_spec x).1.

  Definition dyadic_inf_le (x : X) (k n : nat) (v : fst (u n) k x) : dyadic_inf x ≤ dyadic k n
    := fst (fst (dyadic_inf_spec x).2) k n v.

  Definition dyadic_inf_greatest (x : X) (r : R)
    (h : forall k n, fst (u n) k x -> r ≤ dyadic k n)
    : r ≤ dyadic_inf x
    := snd (fst (dyadic_inf_spec x).2) r h.

  Definition dyadic_inf_approx (x : X) (e : R) (he : 0 < e)
    : merely {kn : nat * nat & fst (u (snd kn)) (fst kn) x
                               * (dyadic (fst kn) (snd kn) < dyadic_inf x + e)}%type
    := snd (dyadic_inf_spec x).2 e he.

  Lemma dyadic_inf_nonneg (x : X) : 0 ≤ dyadic_inf x.
  Proof. apply dyadic_inf_greatest. intros k n _. exact (dyadic_nonneg k n). Qed.

  (** [V_{(2^n + 1)/2^n}] is the whole space, for every [n]. *)
  Lemma dyadic_inf_le_one (x : X) : dyadic_inf x ≤ 1.
  Proof.
    destruct (Rle_lt_dec (dyadic_inf x) 1) as [le | lt]; [exact le |].
    assert (p : 0 < dyadic_inf x - 1) by linarith.
    pose proof (half_pow_small _ p) as h. strip_truncations. destruct h as [n hn].
    pose proof (dyadic_inf_le x _ n (snd (gu n) (S (pow2 n)) x (leq_refl _))) as l.
    rewrite dyadic_S, dyadic_pow2 in l. linarith.
  Qed.

  Lemma open_dyadic_inf_lt (a : R) : is_open (fun x => Build_HProp (dyadic_inf x < a)).
  Proof.
    refine (open_of_cover _ (fun i : {kn : nat * nat & dyadic (fst kn) (snd kn) < a}
                               => fst (u (snd i.1)) (fst i.1)) _ _ _).
    - intros i. exact (fst (fst (gu _)) _).
    - intros [[k n] l] x v. cbn in *. pose proof (dyadic_inf_le x k n v). linarith.
    - intros x l. cbn in l. assert (p : 0 < a - dyadic_inf x) by linarith.
      pose proof (dyadic_inf_approx x _ p) as h. strip_truncations.
      destruct h as [[k n] [v l']]. refine (tr (((k, n); _); v)). cbn in *. linarith.
  Qed.

  (** On [W_{k/2^n}] the value is at least [k / 2^n]: a point of a smaller [V_r] would lie
      in [V_{k/2^n}], which [W_{k/2^n}] misses. *)
  Lemma dyadic_inf_ge_sep (k n : nat) (x : X) (w : snd (u n) k x) : dyadic k n ≤ dyadic_inf x.
  Proof.
    apply dyadic_inf_greatest. intros k' n' v'.
    destruct (Rle_lt_dec (dyadic k n) (dyadic k' n')) as [le | lt]; [exact le |].
    elim (snd (fst (snd (fst (gu n)) k)) x (dyadic_stage_mono k' n' k n (Rlt_le_incl _ _ lt) x v') w).
  Qed.

  (** Above [a ≥ 0], a point lies in some [W_{k/2^n}] with [a < k/2^n], since two
      neighbouring dyadics fit between [a] and the value. *)
  Lemma dyadic_inf_gt_sep (a : R) (ha : 0 ≤ a) (x : X) (l : a < dyadic_inf x)
    : merely {kn : nat * nat & (a < dyadic (fst kn) (snd kn)) * snd (u (snd kn)) (fst kn) x}%type.
  Proof.
    assert (p : 0 < (dyadic_inf x - a) / 2) by linarith.
    pose proof (half_pow_small _ p) as h. strip_truncations. destruct h as [n hn].
    pose proof (dyadic_above a ha n) as h. strip_truncations. destruct h as [k [l1 l2]].
    refine (tr ((k, n); (l1, _))). apply (snd (snd (fst (gu n)) k)). intros v.
    pose proof (dyadic_inf_le x (S k) n v) as l3. rewrite dyadic_S in l3. cbn in *. linarith.
  Qed.

  Lemma open_dyadic_inf_gt (a : R) : is_open (fun x => Build_HProp (a < dyadic_inf x)).
  Proof.
    destruct (Rle_lt_dec 0 a) as [ha | ha].
    2: { refine (open_ext ⊤ _ (fun x _ => _) (fun _ _ => tt) open_top). cbn.
         pose proof (dyadic_inf_nonneg x). linarith. }
    refine (open_of_cover _ (fun i : {kn : nat * nat & a < dyadic (fst kn) (snd kn)}
                               => snd (u (snd i.1)) (fst i.1)) _ _ _).
    - intros i. exact (fst (fst (snd (fst (gu _)) _))).
    - intros [[k n] l] x w. cbn in *. pose proof (dyadic_inf_ge_sep k n x w). linarith.
    - intros x l. pose proof (dyadic_inf_gt_sep a ha x l) as h. strip_truncations.
      destruct h as [kn [l1 w]]. exact (tr ((kn; l1); w)).
  Qed.

  Lemma continuous_dyadic_inf : IsContinuous dyadic_inf.
  Proof. exact (continuous_of_level_sets _ open_dyadic_inf_lt open_dyadic_inf_gt). Qed.

  Lemma dyadic_inf_zero (x : X) (v : fst (u 0%nat) 0%nat x) : dyadic_inf x = 0.
  Proof.
    pose proof (dyadic_inf_le x 0 0 v) as l.
    assert (z : dyadic 0 0 = 0) by (unfold dyadic; cbn; ring_paths). rewrite z in l.
    exact (Rle_antisym _ _ l (dyadic_inf_nonneg x)).
  Qed.

  Lemma dyadic_inf_one (x : X) (nv : fst (u 0%nat) 1%nat x -> Empty) : dyadic_inf x = 1.
  Proof.
    refine (Rle_antisym _ _ (dyadic_inf_le_one x) (dyadic_inf_greatest x 1 (fun k n v => _))).
    pose proof (dyadic_pow2 0) as e1.
    destruct (Rle_lt_dec (dyadic k n) (dyadic 1 0)) as [le | lt].
    - elim (nv (dyadic_stage_mono k n 1 0 le x v)).
    - change (dyadic 1 0) with (dyadic (pow2 0) 0) in lt. rewrite e1 in lt.
      exact (Rlt_le_incl _ _ lt).
  Qed.

End DyadicInf.


Section Urysohn.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsTopology X} `{!IsNormal X}.

  #[local] Existing Instance open_R.

  (** Badzioch's Theorem 10.1. *)
  Theorem urysohn `{HasDependentChoice (nat * dyadic_stage X)} (A B : X -> HProp)
    (cA : closed A) (cB : closed B) (disj : forall x, A x -> B x -> Empty)
    : merely {f : X -> R & IsContinuous f * (forall x, (0 ≤ f x) * (f x ≤ 1))
                           * (forall x, A x -> f x = 0) * (forall x, B x -> f x = 1)}%type.
  Proof.
    pose proof (dyadic_stage_sequence A B cA cB disj) as h. strip_truncations.
    destruct h as [u [[[gu ru] hA] hB]].
    refine (tr (dyadic_inf u gu; (((continuous_dyadic_inf u gu ru, fun x => _), fun x a => _),
                                  fun x b => _))).
    - exact (dyadic_inf_nonneg u gu x, dyadic_inf_le_one u gu x).
    - exact (dyadic_inf_zero u gu x (hA x a)).
    - exact (dyadic_inf_one u gu ru x (fun v => hB x v b)).
  Qed.

End Urysohn.
