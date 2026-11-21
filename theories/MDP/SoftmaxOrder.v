(** An action of positive limit advantage keeps its lead. Along exact
    softmax policy gradient on an MDP (SoftmaxRate's iterates), take a
    state [x] and a listed action [ap] with [A_∞(x, ap) > 0]. From some
    time [T] on, the advantage of [ap] is positive and [Q_k(x, ap)]
    exceeds [Q_k(x, a)] for every [a] with [A_∞(x, a) ≤ 0], since
    [Q_k(x, a) ≤ Q_∞(x, a) ≤ V_∞(x) < Q_k(x, ap)]. After [T], an
    action [a] of limit advantage at most 0 whose score is at most that
    of [ap] has a gradient at most that of [ap], so its score stays at
    most that of [ap] (lemma C.8). An action whose score does not stay
    above that of [ap] from [T] on therefore has weight at most that of
    [ap] from some time on (lemma C.10, one action at a time instead of
    a maximum over a set); the case split is excluded middle.
    Agarwal et al. state C.8 for actions of limit advantage 0; the
    proof needs only [A_∞(x, a) ≤ 0]. Example: [ap]'s weight bounds
    itself.

    Original, following Agarwal, Kakade, Lee and Mahajan, "On the theory
    of policy gradient methods: optimality, approximation, and
    distribution shift", arXiv 1908.00261v5, lemmas C.8 (page 64) and
    C.10 (page 65); nothing copied.

    Contents:
    1. The lead time
    2. The lead is kept (lemma C.8)
    3. Weights eventually below that of [ap] (lemma C.10)
    4. Examples

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum.
From Quince.Reals Require Import Axioms Derived Inequalities Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.MDP Require Import Pmf StochasticPolicy SoftmaxPolicy
  SoftmaxGradient SoftmaxStep SoftmaxRate SoftmaxImprove SoftmaxLimits
  SoftmaxScores SoftmaxTrail.
Local Open Scope hierarchy_scope.

(** A sign fact of products, which [linarith] does not prove. *)
Lemma mult_nonneg_nonpos `{ua : Univalence} (u v : R) (hu : 0 ≤ u) (hv : v ≤ 0) : u * v ≤ 0.
Proof.
  pose proof (Rmult_le_compat_l _ _ _ hu hv) as h.
  refine (Rle_rewrite_r _ h). cring_paths.
Qed.

Section Order.

  Context {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (hr0 : forall s a y, 0 ≤ reward s a y) (hr1 : forall s a y, reward s a y ≤ 1)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R) (hμ0 : forall s, 0 ≤ μ s)
    (η : R) (hη0 : 0 < η) (θ1 : forall s, A s -> R) (x : X) (ap : A x).

  Local Notation th k := (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 k).
  Local Notation V k := (pol_value t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation Q k := (pol_q t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation p k := (softmax_weight acts (th k)).
  Local Notation g k := (softmax_grad t reward acts ne γ hγ0 hγ1 μ (th k)).
  Local Notation d k := (softmax_visits t acts ne γ hγ0 hγ1 μ (th k)).
  Local Notation Al hμ1 hη1 := (adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1).

  (** The property of a lead time [T]. *)
  Definition IsLeadTime `{lem : ExcludedMiddle} `{ua : Univalence} (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (T : nat) : Type
    := forall k, (T <= k)%nat
                 -> (0 < Q k x ap - V k x) * (forall a, Al hμ1 hη1 x a ≤ 0 -> Q k x a < Q k x ap).

  (** * 1. The lead time *)

  Theorem lead_time `{lem : ExcludedMiddle} `{ua : Univalence} (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
    (hp : 0 < Al hμ1 hη1 x ap) : merely {T : nat & IsLeadTime hμ1 hη1 T}.
  Proof.
    pose proof (adv_eventually_pos t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x
        ap hp)
      as h1.
    pose proof (q_lim_spec t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x ap _ hp)
        as h2.
    strip_truncations. destruct h1 as [T1 h1], h2 as [T2 h2]. apply tr.
    exists (nat_max T1 T2). intros k hk. split.
    - pose proof (h1 k (leq_trans (leq_nat_max_l T1 T2) hk)) as b.
      pose proof (Rhalf_pos _ hp). linarith.
    - intros a ha.
      pose proof (fst (Rdist_lt_bounds _ _ _ (h2 k (leq_trans (leq_nat_max_r T1 T2) hk)))) as b.
      pose proof (q_le_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 k x a).
      unfold adv_lim in ha, b. linarith.
  Qed.

  (** * 2. The lead is kept (lemma C.8) *)

  Context (T : nat).

  Lemma grad_le_lead `{lem : ExcludedMiddle} `{ua : Univalence}
    (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (hT : IsLeadTime hμ1 hη1 T)
    (k : nat) (hk : (T <= k)%nat) (a : A x) (ha : Al hμ1 hη1 x a ≤ 0)
    (h : p k x a ≤ p k x ap) : g k x a ≤ g k x ap.
  Proof.
    destruct (hT k hk) as [h0 h1]. pose proof (h1 a ha) as hq.
    unfold softmax_grad. apply Rmult_le_compat_l.
    { exact (fst (visits_bounds t acts ne γ hγ0 hγ1 μ hμ0 (th k) hμ1 x)). }
    pose proof (softmax_nonneg acts ne (th k) x a) as pa.
    pose proof (softmax_nonneg acts ne (th k) x ap) as pp.
    destruct (Rle_lt_dec (Q k x a - V k x) 0) as [hn | hn].
    - exact (Rle_trans _ _ _ (mult_nonneg_nonpos _ _ pa hn)
               (Rmult_le_pos _ _ pp (Rlt_le_incl _ _ h0))).
    - refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hn) h) _).
      apply Rmult_le_compat_l; [exact pp |]. linarith.
  Qed.

  Lemma lead_step `{lem : ExcludedMiddle} `{ua : Univalence}
    (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (hT : IsLeadTime hμ1 hη1 T)
    (k : nat) (hk : (T <= k)%nat) (a : A x) (ha : Al hμ1 hη1 x a ≤ 0)
    (h : th k x a ≤ th k x ap) : th (S k) x a ≤ th (S k) x ap.
  Proof.
    rewrite !(iter_succ t reward acts ne γ hγ0 hγ1 μ η θ1 k x).
    pose proof (grad_le_lead hμ1 hη1 hT k hk a ha (weight_mono t reward acts ne γ hγ0 hγ1 μ η θ1 x ap k a h))
      as hg.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hη0) hg).
    linarith.
  Qed.

  Theorem lead_kept `{lem : ExcludedMiddle} `{ua : Univalence}
    (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (hT : IsLeadTime hμ1 hη1 T)
    (k : nat) (hk : (T <= k)%nat) (a : A x) (ha : Al hμ1 hη1 x a ≤ 0)
    (h : th k x a ≤ th k x ap) (j : nat) (hj : (k <= j)%nat) : th j x a ≤ th j x ap.
  Proof.
    induction hj as [| j hj IH]; [exact h |].
    exact (lead_step hμ1 hη1 hT j (leq_trans hk hj) a ha IH).
  Qed.

  (** * 3. Weights eventually below that of [ap] (lemma C.10) *)

  Theorem weight_below_lead `{lem : ExcludedMiddle} `{ua : Univalence}
    (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ) (hT : IsLeadTime hμ1 hη1 T)
    (a : A x) (ha : Al hμ1 hη1 x a ≤ 0)
    (hn : ~ (forall k, (T <= k)%nat -> th k x ap < th k x a))
    : merely {K : nat & forall j, (K <= j)%nat -> p j x a ≤ p j x ap}.
  Proof.
    destruct (LEM (merely {k : nat & ((T <= k)%nat * (th k x a ≤ th k x ap))%type}) _)
      as [y | no].
    - strip_truncations. destruct y as [k [hk h]]. apply tr. exists k. intros j hj.
      exact (weight_mono t reward acts ne γ hγ0 hγ1 μ η θ1 x ap j a (lead_kept hμ1 hη1 hT k hk a ha h j hj)).
    - refine (Empty_rec (hn _)). intros k hk.
      destruct (Rle_lt_dec (th k x a) (th k x ap)) as [h | h]; [| exact h].
      destruct (no (tr (k; (hk, h)))).
  Qed.

End Order.

(** * 4. Examples *)

Section Examples.

  Context {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (hr0 : forall s a y, 0 ≤ reward s a y) (hr1 : forall s a y, reward s a y ≤ 1)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R) (hμ0 : forall s, 0 ≤ μ s)
    (η : R) (hη0 : 0 < η) (θ1 : forall s, A s -> R) (x : X) (ap : A x) (T : nat).

  (** A lead time's advantage of [ap] is positive at the time itself. *)
  Example lead_time_adv `{lem : ExcludedMiddle} `{ua : Univalence}
    (hμ1 : fsum μ = 1) (hη1 : η ≤ step_size γ)
    (hT : IsLeadTime t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 x ap hμ1 hη1 T)
    : 0 < pol_q t reward acts
            (softmax acts ne (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 T))
            γ hγ0 hγ1 x ap
          - pol_value t reward acts
              (softmax acts ne (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 T)) γ hγ0 hγ1 x.
  Proof. exact (fst (hT T (leq_refl T))). Qed.

End Examples.
