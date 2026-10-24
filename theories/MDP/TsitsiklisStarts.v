(** Starts for Tsitsiklis's lemma 3. Over a finite index set, the
    restarted runs of the averaging recursion of lemma 2 are uniformly
    small from one late start for all indices: each index has its start
    and a finite family of naturals is bounded. A nondecreasing sequence
    [G] that rises between two times rises at a single step between
    them; so when a sequence [M] below [(1 + ε) G] diverges, [G] diverges
    too, and if [G] rises only to a value above the next [M], there are
    arbitrarily late times [t₀] with [M_{t₀} ≤ G_{t₀}]. Example: a bound
    on a function over [Fin 2].

    Re-proved from FormalML QLearn/Tsitsiklis ([lemma3_pre0],
    [lemma3_pre1] and its [_beta] form; lines 2604-2824 read; the module
    names no author; IBM's FormalML project).
    Changes: any finite index set in place of vectors of length
    [n + 1], the bound of a finite family by induction on [Fin n] in
    place of [list_max]; one statement for the step sizes [α] and [β];
    the rising step found by the decidable order of the reals, without
    [ExcludedMiddle] or [push_neg]; divergence as [cv_infty].

    Contents:
    1. Uniform restarts over a finite index set
    2. Late starts

    Layer: MDP.
    Dependencies: TsitsiklisLemma2; Analysis ProductDivergent,
    Sequences; Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, Dist; Hierarchy Operations, Notations, Orders,
    Projective, FinInduction, FinNat, FinSeq, FinSets; Combinatorics
    FiniteTypes; HoTT Basics, Types, Truncations, Spaces.Nat.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat FinInduction FinSeq
  Operations Notations Orders Projective.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences ProductDivergent.
From Quince.MDP Require Import TsitsiklisLemma2.

Local Open Scope hierarchy_scope.

(** * 1. Uniform restarts over a finite index set *)

Lemma fin_nat_bound (n : nat) (f : Fin n -> nat) : {N : nat & forall i, (f i <= N)%nat}.
Proof.
  induction n as [| n IH].
  - exists 0%nat. intros [].
  - destruct (IH (fun i => f (inl i))) as [N h]. exists (N + f (inr tt))%nat.
    intros [i | []].
    + exact (leq_trans (h i) (leq_add_r N _)).
    + exact (leq_add_l _ N).
Defined. (* data: the bound, which fin_nat_bound_two reduces *)

Example fin_nat_bound_two : (fin_nat_bound 2 (fun i => match i with inl _ => 3%nat | inr _ => 5%nat end)).1
                            = 8%nat
  := idpath.

Lemma finite_nat_bound {I : Type} `{Finite I} (f : I -> nat) : merely {N : nat & forall i, (f i <= N)%nat}.
Proof.
  pose proof (merely_equiv_fin I) as e. strip_truncations. apply tr.
  destruct (fin_nat_bound _ (fun k => f (e^-1 k))) as [N h]. exists N.
  intros i. exact (transport (fun j => (f j <= N)%nat) (eissect e i) (h (e i))).
Qed.

(** Lemma 2 for each index of a finite set, with one start [T] for all. *)
Theorem tsitsiklis_lemma2_finite {I : Type} `{Finite I} (W : I -> nat -> nat -> R)
  (alpha beta w : nat -> I -> R)
  (h0 : forall i t0, W i 0%nat t0 = 0)
  (hrec : forall i t0 t, W i (S t) t0 = (1 - alpha (t + t0)%nat i) * W i t t0
                                        + beta (t + t0)%nat i * w (t + t0)%nat i)
  (ha0 : forall t i, 0 ≤ alpha t i) (ha1 : forall t i, alpha t i ≤ 1)
  (hc : forall i, Un_cv (fun n => W i n 0%nat) 0) (eps : R) (he : 0 < eps)
  : merely {T : nat & forall i t0 t, (T <= t0)%nat -> Rabs (W i t t0) ≤ eps}.
Proof.
  pose proof (finite_choice (fun i => {T : nat & forall t0 t, (T <= t0)%nat -> Rabs (W i t t0) ≤ eps})
                (fun i => tt)
                (fun i => tsitsiklis_lemma2 (W i) (fun t => alpha t i) (fun t => beta t i)
                            (fun t => w t i) (h0 i) (hrec i) (fun t => ha0 t i) (fun t => ha1 t i)
                            (hc i) eps he)) as g.
  strip_truncations. refine (Trunc_functor (-1) _ (finite_nat_bound (fun i => (g i).1))).
  intros [N hN]. exists N. intros i t0 t ht. exact ((g i).2 t0 t (leq_trans (hN i) ht)).
Qed.

(** * 2. Late starts *)

(** A nondecreasing sequence that rises between [t] and [t + m] rises at a step from [t] on. *)
Lemma rise_step (G : nat -> R) (hG : forall t, G t ≤ G (S t)) (t m : nat) (h : G t < G (t + m)%nat)
  : {k : nat & ((t <= k)%nat * (G k < G (S k)))%type}.
Proof.
  induction m as [| m IH].
  - rewrite nat_add_zero_r in h. exact (Empty_rec (Rlt_irrefl _ h)).
  - rewrite nat_add_succ_r in h. destruct (Rle_lt_dec (G (t + m)%nat) (G t)) as [l | l].
    + exists (t + m)%nat. split; [exact (leq_add_r t m) |]. exact (Rle_lt_trans _ _ _ l h).
    + exact (IH l).
Qed.

(** When [M] diverges and stays below [(1 + ε) G], and [G] rises only to a value above the next
    [M], there are arbitrarily late times with [M ≤ G]. *)
Theorem late_start (M G : nat -> R) (eps : R) (he : 0 < eps) (hM : cv_infty M)
  (hMG : forall t, M t ≤ (1 + eps) * G t) (hG : forall t, G t ≤ G (S t))
  (hjump : forall t, G t < G (S t) -> M (S t) ≤ G (S t)) (t : nat)
  : merely {t0 : nat & ((t <= t0)%nat * (M t0 ≤ G t0))%type}.
Proof.
  refine (Trunc_functor (-1) _ (hM ((1 + eps) * G t))). intros [N hN].
  assert (h : G t < G (t + S N)%nat).
  { pose proof (hN (t + S N)%nat (leq_trans (leq_succ_r (leq_refl N)) (leq_add_l _ t))) as l.
    pose proof (hMG (t + S N)%nat) as l2.
    assert (p : 0 < 1 + eps) by linarith.
    exact (Rmult_lt_reg_l _ _ _ p (Rlt_le_trans _ _ _ l l2)). }
  destruct (rise_step G hG t (S N) h) as [k [hk hr]].
  exists (S k). exact (leq_succ_r hk, hjump k hr).
Qed.
