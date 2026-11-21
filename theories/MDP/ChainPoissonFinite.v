(** The centred Poisson solution on a finite state space. On a finite
    state space every function [g] is bounded, [|g x - E_d g|] by
    [centred_bound g = 2 Σ_x |g x|], so under Doeblin's condition its
    centring [g - E_d g] has the Poisson solution of [ChainPoisson]:
    [poisson_centred g] solves [h - P h = g - E_d g], has mean zero under
    the stationary [d], is bounded by [m (2 centred_bound g) / δ], and is
    the only solution with mean zero, every function on a finite space
    being bounded.

    Original, following A. Benveniste, M. Métivier and P. Priouret,
    *Adaptive Algorithms and Stochastic Approximations*, part II,
    chapter 2; nothing copied.

    Contents:
    1. The centred Poisson solution
    2. Examples

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations OrderedRing CRingTactic.
From Quince.Reals Require Import Axioms Derived Abs AbsTriangle.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Numbers Require Import Linarith.
From Quince.Probability Require Import FiniteSpace.
From Quince.MDP Require Import Pmf PmfExpectation StationaryNorm ChainMixing ChainPoisson.

Local Open Scope hierarchy_scope.

(** * 1. The centred Poisson solution *)

Section Centred.

  (** A bound on [|g x - E_d g|]. *)
  Definition centred_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} (g : X -> R) : R := 2 * fsum (fun x => Rabs (g x)).

  Lemma centred_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} {δ : R} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
      (g : X -> R) (x : X) : Rabs (g x - pmf_expect d g) ≤ centred_bound g.
  Proof.
    pose proof (fsum_term_le (fun y => Rabs (g y)) (fun y => Rabs_pos _) x) as h1.
    pose proof (pmf_expect_abs_bound d _ g
                  (fsum_term_le (fun y => Rabs (g y)) (fun y => Rabs_pos _))) as h2.
    pose proof (Rabs_triang (g x) (- pmf_expect d g)) as h3. rewrite Rabs_Ropp in h3.
    change (Rabs (g x) ≤ fsum (fun y => Rabs (g y))) in h1.
    unfold centred_bound. set (F := fsum (fun y => Rabs (g y))) in *. linarith.
  Qed.

  Lemma centred_lower `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} {δ : R} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
      (g : X -> R) (x : X) : - centred_bound g ≤ g x - pmf_expect d g.
  Proof.
    pose proof (centred_abs hδ hδ1 d g x). pose proof (Rabs_opp_le (g x - pmf_expect d g)). linarith.
  Qed.

  Lemma centred_upper `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} {δ : R} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
      (g : X -> R) (x : X) : g x - pmf_expect d g ≤ centred_bound g.
  Proof. exact (Rle_trans _ _ _ (Rle_abs _) (centred_abs hδ hδ1 d g x)). Qed.

  Lemma centred_mean `{ua : Univalence}
      {X : Type} (d : Pmf X) (g : X -> R) : pmf_expect d (fun x => g x - pmf_expect d g) = 0.
  Proof. rewrite pmf_expect_minus, pmf_expect_const. cring_paths. Qed.

  (** The Poisson solution of [g - E_d g]. *)
  Definition poisson_centred `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X}
      (hd : doeblin t m δ ν) (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
      (hst : is_stationary d t) (g : X -> R) : X -> R
    := poisson_sol t hd hm hδ hδ1 d (fun x => g x - pmf_expect d g) _ _ (centred_lower hδ hδ1 d g)
         (centred_upper hδ hδ1 d g) (centred_mean d g) hst.

  Theorem poisson_centred_equation `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X}
      (hd : doeblin t m δ ν) (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
      (hst : is_stationary d t) (g : X -> R) (x : X)
    : poisson_centred t hd hm hδ hδ1 d hst g x - chain_expect t (poisson_centred t hd hm hδ hδ1 d hst g) x = g x - pmf_expect d g.
  Proof. exact (poisson_equation t hd hm hδ hδ1 d _ _ _ _ _ _ hst x). Qed.

  Theorem poisson_centred_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X}
      (hd : doeblin t m δ ν) (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
      (hst : is_stationary d t)
      (g : X -> R) : pmf_expect d (poisson_centred t hd hm hδ hδ1 d hst g) = 0.
  Proof. exact (poisson_mean t hd hm hδ hδ1 d _ _ _ _ _ _ hst). Qed.

  Theorem poisson_centred_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X}
      (hd : doeblin t m δ ν) (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
      (hst : is_stationary d t) (g : X -> R) (x : X)
    : Rabs (poisson_centred t hd hm hδ hδ1 d hst g x) ≤ of_nat m * (2 * centred_bound g) / δ.
  Proof.
    pose proof (poisson_bounded t hd hm hδ hδ1 d _ _ _ (centred_lower hδ hδ1 d g) (centred_upper hδ hδ1 d g) (centred_mean d g)
                  hst x) as h.
    assert (e : centred_bound g - - centred_bound g = 2 * centred_bound g) by cring_paths.
    rewrite e in h. exact h.
  Qed.

  (** On a finite state space every solution with mean zero is
      [poisson_centred g]. *)
  Theorem poisson_centred_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X}
      (hd : doeblin t m δ ν) (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
      (hst : is_stationary d t) (g h' : X -> R)
    (he : forall x, h' x - chain_expect t h' x = g x - pmf_expect d g)
    (h0 : pmf_expect d h' = 0) (x : X)
    : h' x = (poisson_centred t hd hm hδ hδ1 d hst) g x.
  Proof.
    refine (poisson_unique t hd hδ hδ1 hm d _ _ _ _ _ _ hst h' (- fsum (fun y => Rabs (h' y)))
              (fsum (fun y => Rabs (h' y))) _ _ he h0 x).
    - intro y. pose proof (fsum_term_le (fun z => Rabs (h' z)) (fun z => Rabs_pos _) y) as h1.
      change (Rabs (h' y) ≤ fsum (fun z => Rabs (h' z))) in h1.
      pose proof (Rabs_opp_le (h' y)). set (F := fsum (fun z => Rabs (h' z))) in *. linarith.
    - intro y. exact (Rle_trans _ _ _ (Rle_abs _)
                        (fsum_term_le (fun z => Rabs (h' z)) (fun z => Rabs_pos _) y)).
  Qed.

End Centred.

(** * 2. Examples *)

(** The bound for the zero function is zero. *)
Example centred_bound_zero `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Finite X}
  : centred_bound (fun _ : X => 0) = 0.
Proof.
  unfold centred_bound. rewrite (fsum_ext _ (fun _ => 0) (fun _ => Rabs_R0)), fsum_zero.
  cring_paths.
Qed.

(** A constant has nothing to centre: its Poisson solution is zero. *)
Example poisson_centred_const `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Finite X} (t : X -> Pmf X) {m : nat} {δ : R}
  {ν : Pmf X} (hd : doeblin t m δ ν) (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
  (d : Pmf X) (hst : is_stationary d t) (c : R) (x : X)
  : poisson_centred t hd hm hδ hδ1 d hst (fun _ => c) x = 0.
Proof.
  symmetry. refine (poisson_centred_unique t hd hm hδ hδ1 d hst _ (fun _ => 0) _
                      (pmf_expect_zero d) x).
  intro y. change (0 - pmf_expect (t y) (fun _ => 0) = c - pmf_expect d (fun _ => c)).
  rewrite pmf_expect_zero, pmf_expect_const. cring_paths.
Qed.
