(** The norm weighted by a stationary distribution of a finite Markov
    chain, and the chain non-expansive in it. A chain is a map [t] from
    states to mass functions over the next state; [d] is stationary for
    it when one step from [d] has [d]'s expectations. The weighted
    square norm is [‖v‖²_d = E_d v²], and the chain acts on functions by
    [(P v) s = E_{t s} v]. Jensen's inequality row by row,
    [(P v)² ≤ P (v²)], and stationarity give [‖P v‖²_d ≤ ‖v‖²_d], and
    with [2ab ≤ a² + b²] the bound [E_d (u · P u) ≤ ‖u‖²_d], the step of
    linear TD's analysis.

    Original, following Tsitsiklis and Van Roy, *An analysis of
    temporal-difference learning with function approximation* (IEEE
    Transactions on Automatic Control 42(5), 1997), lemma 1 (printed
    p. 680), [‖PJ‖_D ≤ ‖J‖_D]; nothing copied. The lemma is stated for a
    finite or countable state space under their assumption 1-1
    (irreducible, aperiodic, [π > 0]); here the mass functions are
    finitely supported, only stationarity is assumed, and the norms are
    squared. The bound [E_d (u · P u) ≤ ‖u‖²_d] is not in the lemma.
    Jensen's inequality is [MDP/PmfVariance]'s non-negative variance.

    Contents:
    1. Stationary distributions, the chain's action, the weighted norm
    2. Jensen row by row; the chain non-expansive
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.MDP Require Import Pmf PmfExpectation PmfVariance.

Local Open Scope hierarchy_scope.

(** * 1. Stationary distributions, the chain's action, the weighted norm *)

Definition is_stationary `{ua : Univalence} {X : Type} (d : Pmf X) (t : X -> Pmf X) : Type
  := forall f : X -> R, pmf_expect (pmf_bind d t) f = pmf_expect d f.

(** [(P v) s]: the expectation of [v] one step on from [s]. *)
Definition chain_expect {X : Type} (t : X -> Pmf X) (v : X -> R) (s : X) : R
  := pmf_expect (t s) v.

(** [‖v‖²_d]. *)
Definition wnorm2 {X : Type} (d : Pmf X) (v : X -> R) : R := pmf_expect d (fun s => v s * v s).

Section Stationary.

  Lemma wnorm2_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (d : Pmf X) (v : X -> R) : 0 ≤ wnorm2 d v.
  Proof. apply pmf_expect_nonneg. intro s. exact (Rle_0_sqr _). Qed.

  Lemma stationary_expect `{ua : Univalence}
      {X : Type} (d : Pmf X) (t : X -> Pmf X) (hst : is_stationary d t) (f : X -> R)
    : pmf_expect d (chain_expect t f) = pmf_expect d f.
  Proof. exact ((pmf_expect_bind d t f)^ @ hst f). Qed.

  Lemma chain_expect_minus `{ua : Univalence} {X : Type} (t : X -> Pmf X) (v w : X -> R) (s : X)
    : chain_expect t (fun x => v x - w x) s = chain_expect t v s - chain_expect t w s.
  Proof. exact (pmf_expect_minus (t s) v w). Qed.

  (** * 2. Jensen row by row; the chain non-expansive *)

  Lemma chain_jensen `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (t : X -> Pmf X) (v : X -> R) (s : X)
    : chain_expect t v s * chain_expect t v s ≤ chain_expect t (fun x => v x * v x) s.
  Proof.
    pose proof (pmf_variance_nonneg (t s) v) as h. rewrite pmf_variance_eq in h.
    unfold chain_expect. linarith.
  Qed.

  Theorem wnorm2_chain_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (d : Pmf X) (t : X -> Pmf X) (hst : is_stationary d t) (v : X -> R)
    : wnorm2 d (chain_expect t v) ≤ wnorm2 d v.
  Proof.
    unfold wnorm2. rewrite <- (stationary_expect d t hst (fun x => v x * v x)).
    exact (pmf_expect_le d _ _ (chain_jensen t v)).
  Qed.

  Theorem wdot_chain_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (d : Pmf X) (t : X -> Pmf X) (hst : is_stationary d t) (u : X -> R)
    : pmf_expect d (fun s => u s * chain_expect t u s) ≤ wnorm2 d u.
  Proof.
    pose proof (wnorm2_chain_le d t hst u) as h1.
    assert (h2 : pmf_expect d (fun s => 2 * (u s * chain_expect t u s))
                 ≤ pmf_expect d (fun s => u s * u s + chain_expect t u s * chain_expect t u s)).
    { apply pmf_expect_le. intro s.
      pose proof (Rle_0_sqr (u s - chain_expect t u s)) as q.
      assert (e : (u s - chain_expect t u s) * (u s - chain_expect t u s)
                  = u s * u s + chain_expect t u s * chain_expect t u s
                    - 2 * (u s * chain_expect t u s)) by cring_paths.
      rewrite e in q. linarith. }
    rewrite pmf_expect_scal, pmf_expect_plus in h2. unfold wnorm2 in *. linarith.
  Qed.

End Stationary.

(** * 3. Examples *)

(** At a point mass the weighted norm is the square at the point, and the chain that stays put
    acts as the identity. *)
Example wnorm2_ret `{ua : Univalence}
    (a : nat) (v : nat -> R) : wnorm2 (pmf_ret a) v = v a * v a * 1 + 0
  := idpath.

Example chain_expect_ret `{ua : Univalence}
    (v : nat -> R) (s : nat) : chain_expect pmf_ret v s = v s * 1 + 0
  := idpath.
