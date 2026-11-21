(** Geometric mixing of a Markov chain under Doeblin's condition. A
    chain is a map [t] from states to mass functions over the next
    state, acting on functions by [(P v) s = E_{t s} v]; [Pⁿ] is that
    action [n] times. The chain satisfies Doeblin's condition with
    [m], [δ] and a mass function [ν] when [δ E_ν f ≤ (Pᵐ f) s] for every
    non-negative [f] and every state [s]: from every state, [m] steps
    reach [ν] with weight at least [δ]. Then [Pᵐ] shrinks the range of a
    function by the factor [1 - δ]: if [a ≤ f ≤ b], [Pᵐ f] lies between
    [(1 - δ) a + δ E_ν f] and [(1 - δ) b + δ E_ν f]. Since [P] keeps
    bounds and a stationary [d] keeps [E_d Pⁿ f = E_d f], a function with
    values in [[a, b]] has
    [|(Pᵏᵐ⁺ʳ f) s - E_d f| ≤ (1 - δ)ᵏ (b - a)] at every state: the
    chain forgets its start geometrically fast. For [0 < δ], two
    stationary distributions have the same expectation of every bounded
    function.

    Original, following D. A. Levin, Y. Peres and E. L. Wilmer, *Markov
    Chains and Mixing Times*, second edition, theorem 4.9 (p. 52), and
    S. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*
    (1993), chapter 16, theorem 16.0.2 (v) with (16.11) (p. 389), for
    uniform ergodicity under Doeblin's condition; nothing copied.
    Bounds on functions stand in for the total-variation distance.
    Theorem 4.9 assumes the chain irreducible and aperiodic; its proof
    derives from that, by proposition 1.7, the bound
    [Pʳ(x, y) ≥ δ π(y)], Doeblin's condition with [ν = π], which is the
    hypothesis here. Doeblin's condition here is Meyn and Tweedie's
    (v), the whole space [ν_m]-small, not their (iv).

    Contents:
    1. The action of n steps
    2. Doeblin's condition and the contraction of ranges
    3. Geometric mixing
    4. Examples

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder PowLimit.
From Quince.MDP Require Import Pmf PmfExpectation StationaryNorm.

Local Open Scope hierarchy_scope.

(** * 1. The action of n steps *)

(** [(Pⁿ v) s]: the expectation of [v] after [n] steps from [s]. *)
Fixpoint chain_iter {X : Type} (t : X -> Pmf X) (n : nat) (v : X -> R) : X -> R
  := match n with
     | O => v
     | S n => chain_expect t (chain_iter t n v)
     end.

Section Iterates.

  Context {X : Type} (t : X -> Pmf X).

  Lemma chain_iter_ext (n : nat) (v w : X -> R) (e : forall x, v x = w x) (s : X)
    : chain_iter t n v s = chain_iter t n w s.
  Proof.
    revert s. induction n as [| n IH]; intro s.
    - exact (e s).
    - exact (pmf_expect_ext (t s) _ _ IH).
  Qed.

  Lemma chain_iter_add (n k : nat) (v : X -> R) (s : X)
    : chain_iter t (n + k)%nat v s = chain_iter t n (chain_iter t k v) s.
  Proof.
    revert s. induction n as [| n IH]; intro s.
    - reflexivity.
    - exact (pmf_expect_ext (t s) _ _ IH).
  Qed.

  (** [Pⁿ] is affine: it commutes with scaling and adding a constant. *)
  Lemma chain_iter_affine `{ua : Univalence} (n : nat) (c e : R) (v : X -> R) (s : X)
    : chain_iter t n (fun x => c * v x + e) s = c * chain_iter t n v s + e.
  Proof.
    revert s. induction n as [| n IH]; intro s.
    - reflexivity.
    - change (pmf_expect (t s) (chain_iter t n (fun x => c * v x + e))
              = c * pmf_expect (t s) (chain_iter t n v) + e).
      rewrite (pmf_expect_ext (t s) _ _ IH), pmf_expect_plus, pmf_expect_scal, pmf_expect_const.
      reflexivity.
  Qed.

  Lemma chain_iter_lower `{ua : Univalence}
      (n : nat) (a : R) (v : X -> R) (h : forall x, a ≤ v x) (s : X)
    : a ≤ chain_iter t n v s.
  Proof.
    revert s. induction n as [| n IH]; intro s.
    - exact (h s).
    - exact (pmf_expect_lower (t s) a _ IH).
  Qed.

  Lemma chain_iter_upper `{ua : Univalence}
      (n : nat) (b : R) (v : X -> R) (h : forall x, v x ≤ b) (s : X)
    : chain_iter t n v s ≤ b.
  Proof.
    revert s. induction n as [| n IH]; intro s.
    - exact (h s).
    - exact (pmf_expect_upper (t s) b _ IH).
  Qed.

  Lemma stationary_iter `{ua : Univalence}
      (d : Pmf X) (hst : is_stationary d t) (n : nat) (v : X -> R)
    : pmf_expect d (chain_iter t n v) = pmf_expect d v.
  Proof.
    induction n as [| n IH].
    - reflexivity.
    - exact (stationary_expect d t hst _ @ IH).
  Qed.

  (** * 2. Doeblin's condition and the contraction of ranges *)

  Definition doeblin (m : nat) (δ : R) (ν : Pmf X) : Type
    := forall (f : X -> R), (forall x, 0 ≤ f x) -> forall s, δ * pmf_expect ν f ≤ chain_iter t m f s.

  Context {m : nat} {δ : R} {ν : Pmf X} (hd : doeblin m δ ν).

  Lemma doeblin_contract `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : X -> R) (a b : R) (ha : forall x, a ≤ v x) (hb : forall x, v x ≤ b)
    (s : X)
    : ((1 - δ) * a + δ * pmf_expect ν v ≤ chain_iter t m v s)
      * (chain_iter t m v s ≤ (1 - δ) * b + δ * pmf_expect ν v).
  Proof.
    assert (nl : forall x, 0 ≤ 1 * v x + - a) by (intro x; pose proof (ha x); linarith).
    assert (nu : forall x, 0 ≤ neg 1 * v x + b) by (intro x; pose proof (hb x); linarith).
    pose proof (hd _ nl s) as hl. pose proof (hd _ nu s) as hu.
    rewrite chain_iter_affine, pmf_expect_plus, pmf_expect_scal, pmf_expect_const in hl, hu.
    assert (e1 : δ * (1 * pmf_expect ν v - a) = δ * pmf_expect ν v - δ * a) by cring_paths.
    assert (e2 : δ * (neg 1 * pmf_expect ν v + b) = - (δ * pmf_expect ν v) + δ * b) by cring_paths.
    assert (e3 : (1 - δ) * a = a - δ * a) by cring_paths.
    assert (e4 : (1 - δ) * b = b - δ * b) by cring_paths.
    rewrite e1 in hl. rewrite e2 in hu. rewrite e3, e4.
    split; linarith.
  Qed.

  (** After [k m] steps a function with values in [[a, b]] has values in
      an interval of length [(1 - δ)ᵏ (b - a)]. *)
  Lemma doeblin_iter `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (v : X -> R) (a b : R) (ha : forall x, a ≤ v x)
    (hb : forall x, v x ≤ b)
    : { c : R & forall s, (c ≤ chain_iter t (k * m)%nat v s)
                          * (chain_iter t (k * m)%nat v s ≤ c + pow (1 - δ) k * (b - a)) }.
  Proof.
    induction k as [| k [c hc]].
    - exists a. intro s. split; [exact (ha s) |].
      change (v s ≤ a + 1 * (b - a)). pose proof (hb s). linarith.
    - set (w := chain_iter t (k * m)%nat v).
      exists ((1 - δ) * c + δ * pmf_expect ν w). intro s.
      change (S k * m)%nat with (m + k * m)%nat. rewrite chain_iter_add, pow_S.
      pose proof (doeblin_contract w c (c + pow (1 - δ) k * (b - a))
                    (fun x => fst (hc x)) (fun x => snd (hc x)) s) as [hl hu].
      assert (e : (1 - δ) * (c + pow (1 - δ) k * (b - a)) + δ * pmf_expect ν w
                  = (1 - δ) * c + δ * pmf_expect ν w + (1 - δ) * pow (1 - δ) k * (b - a))
        by cring_paths.
      rewrite e in hu. exact (hl, hu).
  Qed.

  (** * 3. Geometric mixing *)

  Theorem doeblin_mixing `{lem : ExcludedMiddle} `{ua : Univalence}
      (d : Pmf X) (hst : is_stationary d t) (v : X -> R) (a b : R)
    (ha : forall x, a ≤ v x) (hb : forall x, v x ≤ b) (k r : nat) (s : X)
    : Rabs (chain_iter t (k * m + r)%nat v s - pmf_expect d v) ≤ pow (1 - δ) k * (b - a).
  Proof.
    destruct (doeblin_iter k (chain_iter t r v) a b (chain_iter_lower r a v ha)
                (chain_iter_upper r b v hb)) as [c hc].
    rewrite <- (stationary_iter d hst (k * m + r)%nat v).
    rewrite (pmf_expect_ext d _ _ (chain_iter_add (k * m)%nat r v)), chain_iter_add.
    pose proof (hc s) as [h1 h2].
    pose proof (pmf_expect_lower d c _ (fun x => fst (hc x))) as h3.
    pose proof (pmf_expect_upper d _ _ (fun x => snd (hc x))) as h4.
    apply Rabs_le; linarith.
  Qed.

  (** Under Doeblin's condition with [0 < δ], a stationary distribution
      is unique in its expectations of bounded functions. *)
  Corollary doeblin_stationary_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d d' : Pmf X)
    (hst : is_stationary d t) (hst' : is_stationary d' t) (v : X -> R) (a b : R)
    (ha : forall x, a ≤ v x) (hb : forall x, v x ≤ b)
    : pmf_expect d v = pmf_expect d' v.
  Proof.
    assert (hk : forall k, Rabs (pmf_expect d v - pmf_expect d' v) ≤ pow (1 - δ) k * (b - a)).
    { intro k. destruct (doeblin_iter k v a b ha hb) as [c hc].
      rewrite <- (stationary_iter d hst (k * m)%nat v), <- (stationary_iter d' hst' (k * m)%nat v).
      pose proof (pmf_expect_lower d c _ (fun x => fst (hc x))) as h1.
      pose proof (pmf_expect_upper d _ _ (fun x => snd (hc x))) as h2.
      pose proof (pmf_expect_lower d' c _ (fun x => fst (hc x))) as h3.
      pose proof (pmf_expect_upper d' _ _ (fun x => snd (hc x))) as h4.
      apply Rabs_le; linarith. }
    assert (hq : Rabs (1 - δ) < 1) by (apply Rabs_def1; linarith).
    pose proof (CV_mult _ _ 0 (b - a) (pow_lt_1_zero _ hq) (Un_cv_const (b - a))) as hc.
    pose proof (Un_cv_ge_const _ _ _ hc hk) as h0.
    assert (e : 0 * (b - a) = 0) by cring_paths. rewrite e in h0.
    assert (h2 : pmf_expect d v - pmf_expect d' v = 0)
      by exact (Rabs_eq_0 _ (Rle_antisym _ _ h0 (Rabs_pos _))).
    transitivity ((pmf_expect d v - pmf_expect d' v) + pmf_expect d' v); [cring_paths |].
    rewrite h2. cring_paths.
  Qed.

End Iterates.

(** * 4. Examples *)

(** No steps leave a function as it is; one step of the chain that stays
    put evaluates it at the start. *)
Example chain_iter_zero {X : Type} (t : X -> Pmf X) (v : X -> R) (s : X)
  : chain_iter t 0 v s = v s
  := idpath.

Example chain_iter_ret `{ua : Univalence}
    (v : nat -> R) (a : nat) : chain_iter pmf_ret 1 v a = v a * 1 + 0
  := idpath.

(** The chain that jumps to [ν] from every state satisfies Doeblin's
    condition in one step with [δ = 1], and [ν] is stationary for it. *)
Example doeblin_jump `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (ν : Pmf X) : doeblin (fun _ => ν) 1 1 ν.
Proof.
  intros f _ s. change (1 * pmf_expect ν f ≤ pmf_expect ν f). linarith.
Qed.

Example stationary_jump `{ua : Univalence} {X : Type} (ν : Pmf X) : is_stationary ν (fun _ => ν).
Proof.
  intro f. rewrite pmf_expect_bind. exact (pmf_expect_const ν _).
Qed.
