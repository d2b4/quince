(** The Markov noise of linear TD and its Poisson solution. Along a
    chain, linear TD moves [θ] in the direction
    [(r s + γ (Φθ) s' - (Φθ) s) φ s] at a transition [(s, s')]. Its mean
    over [s'] given [s = x] is [td_cond θ x], whose mean under [d] is
    [td_mean θ] ([LinearTDMean]); the difference is the Markov noise.
    It is affine in [θ]: [td_cond θ x j = c_j x + Σ_i A_ji x θ_i] with
    [c_j x = r x φ x j] and [A_ji x = (γ (P φ_i) x - φ x i) φ x j]. So
    [td_poisson θ x j = ĉ_j x + Σ_i Â_ji x θ_i], with [ĉ_j] and [Â_ji]
    the centred Poisson solutions of the coefficients on a finite state
    space ([ChainPoissonFinite]), solves
    [Ĝ - P Ĝ = td_cond θ - td_mean θ] with mean zero, and its change in
    [θ] is [Â (θ - θ')].

    Original, following J. N. Tsitsiklis and B. Van Roy, *An analysis of
    temporal-difference learning with function approximation* (IEEE
    Transactions on Automatic Control, 1997), section VI, and A.
    Benveniste, M. Métivier and P. Priouret, *Adaptive Algorithms and
    Stochastic Approximations*, part II, chapter 2; nothing copied.

    Contents:
    1. The TD update given the state, affine in the parameter
    2. The Poisson solution of the Markov noise
    3. Examples

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import FinSets Notations OrderedRing CRingTactic.
From Quince.Reals Require Import Axioms Abs.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum
  FiniteSumRing.
From Quince.MDP Require Import Pmf PmfExpectation StationaryNorm ChainMixing ChainPoissonFinite
  LinearTDMean.

Local Open Scope hierarchy_scope.

(** * 1. The TD update given the state, affine in the parameter *)

(** The mean of the TD update over the next state, given the state [x]. *)
Definition td_cond {X : Type} (t : X -> Pmf X) (r : X -> R) (γ : R) {n : nat}
  (φ : X -> Fin n -> R) (θ : Fin n -> R) (x : X) (j : Fin n) : R
  := (r x + γ * chain_expect t (feat φ θ) x - feat φ θ x) * φ x j.

(** Its constant coefficient [c_j x = r x φ x j]. *)
Definition td_coef_c {X : Type} (r : X -> R) {n : nat} (φ : X -> Fin n -> R) (j : Fin n) (x : X)
  : R
  := r x * φ x j.

(** Its linear coefficients [A_ji x = (γ (P φ_i) x - φ x i) φ x j]. *)
Definition td_coef_A {X : Type} (t : X -> Pmf X) (γ : R) {n : nat} (φ : X -> Fin n -> R)
  (j i : Fin n) (x : X) : R
  := (γ * chain_expect t (fun y => φ y i) x - φ x i) * φ x j.

Section Affine.

  Context {X : Type} (t : X -> Pmf X) (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R).

  Lemma chain_expect_feat `{ua : Univalence} (θ : Fin n -> R) (x : X)
    : chain_expect t (feat φ θ) x
      = sum_fin n (fun i => chain_expect t (fun y => φ y i) x * θ i).
  Proof.
    unfold chain_expect, feat. rewrite pmf_expect_sum_fin. apply sum_fin_ext. intro i.
    rewrite pmf_expect_scal_r. cring_paths.
  Qed.

  Theorem td_cond_affine `{ua : Univalence} (θ : Fin n -> R) (x : X) (j : Fin n)
    : td_cond t r γ φ θ x j
      = td_coef_c r φ j x + sum_fin n (fun i => td_coef_A t γ φ j i x * θ i).
  Proof.
    unfold td_cond, td_coef_c, td_coef_A. rewrite chain_expect_feat. unfold feat.
    assert (e : sum_fin n (fun i => (γ * chain_expect t (fun y => φ y i) x - φ x i) * φ x j * θ i)
                = (γ * sum_fin n (fun i => chain_expect t (fun y => φ y i) x * θ i)
                   - sum_fin n (fun i => φ x i * θ i)) * φ x j).
    { rewrite sum_fin_mult_l, sum_fin_minus, sum_fin_mult_r. apply sum_fin_ext. intro i.
      cring_paths. }
    rewrite e. cring_paths.
  Qed.

  (** [td_mean θ j = E_d c_j + Σ_i E_d A_ji θ_i]. *)
  Corollary td_mean_affine `{ua : Univalence} (d : Pmf X) (θ : Fin n -> R) (j : Fin n)
    : td_mean d t r γ φ θ j
      = pmf_expect d (td_coef_c r φ j)
        + sum_fin n (fun i => pmf_expect d (td_coef_A t γ φ j i) * θ i).
  Proof.
    change (td_mean d t r γ φ θ j) with (pmf_expect d (fun x => td_cond t r γ φ θ x j)).
    rewrite (pmf_expect_ext d _ _ (fun x => td_cond_affine θ x j)), pmf_expect_plus.
    rewrite pmf_expect_sum_fin. apply ap. apply sum_fin_ext. intro i.
    rewrite pmf_expect_scal_r. cring_paths.
  Qed.

End Affine.

(** * 2. The Poisson solution of the Markov noise *)

Section TDPoisson.

  Context {X : Type} `{Finite X} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X} (hd : doeblin t m δ ν)
    (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X) (r : X -> R) (γ : R) {n : nat}
    (φ : X -> Fin n -> R).

  Local Notation pc hst := (poisson_centred t hd hm hδ hδ1 d hst).

  (** [Ĝ(θ, x)_j = ĉ_j x + Σ_i Â_ji x θ_i]. *)
  Definition td_poisson `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (θ : Fin n -> R) (x : X) (j : Fin n) : R
    := (pc hst) (td_coef_c r φ j) x + sum_fin n (fun i => (pc hst) (td_coef_A t γ φ j i) x * θ i).

  Lemma chain_expect_td_poisson `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (θ : Fin n -> R) (x : X) (j : Fin n)
    : chain_expect t (fun y => (td_poisson hst) θ y j) x
      = chain_expect t ((pc hst) (td_coef_c r φ j)) x
        + sum_fin n (fun i => chain_expect t ((pc hst) (td_coef_A t γ φ j i)) x * θ i).
  Proof.
    unfold chain_expect, td_poisson. rewrite pmf_expect_plus, pmf_expect_sum_fin.
    apply ap. apply sum_fin_ext. intro i. rewrite pmf_expect_scal_r. cring_paths.
  Qed.

  (** [Ĝ - P Ĝ] is the Markov noise [td_cond θ - td_mean θ]. *)
  Theorem td_poisson_equation `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (θ : Fin n -> R) (x : X) (j : Fin n)
    : td_poisson hst θ x j - chain_expect t (fun y => (td_poisson hst) θ y j) x
      = td_cond t r γ φ θ x j - td_mean d t r γ φ θ j.
  Proof.
    rewrite (chain_expect_td_poisson hst), (@td_cond_affine _ t r γ _ φ ua), (@td_mean_affine _ t r γ _ φ ua).
    unfold td_poisson.
    transitivity (((pc hst) (td_coef_c r φ j) x - chain_expect t ((pc hst) (td_coef_c r φ j)) x)
                  + sum_fin n (fun i => (pc hst) (td_coef_A t γ φ j i) x * θ i
                                        - chain_expect t ((pc hst) (td_coef_A t γ φ j i)) x * θ i)).
    { rewrite <- sum_fin_minus. cring_paths. }
    rewrite poisson_centred_equation.
    transitivity ((td_coef_c r φ j x - pmf_expect d (td_coef_c r φ j))
                  + sum_fin n (fun i => td_coef_A t γ φ j i x * θ i
                                        - pmf_expect d (td_coef_A t γ φ j i) * θ i)).
    { apply ap. apply sum_fin_ext. intro i.
      transitivity (((pc hst) (td_coef_A t γ φ j i) x - chain_expect t ((pc hst) (td_coef_A t γ φ j i)) x)
                    * θ i); [cring_paths |].
      rewrite poisson_centred_equation. cring_paths. }
    rewrite <- sum_fin_minus. cring_paths.
  Qed.

  Theorem td_poisson_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (θ : Fin n -> R) (j : Fin n)
    : pmf_expect d (fun x => (td_poisson hst) θ x j) = 0.
  Proof.
    unfold td_poisson. rewrite pmf_expect_plus, pmf_expect_sum_fin, poisson_centred_mean.
    transitivity (0 + sum_fin n (fun _ : Fin n => 0)).
    - apply ap. apply sum_fin_ext. intro i.
      rewrite pmf_expect_scal_r, poisson_centred_mean. cring_paths.
    - rewrite sum_fin_zero. cring_paths.
  Qed.

  (** The change of [Ĝ] with the parameter is [Â (θ - θ')]. *)
  Theorem td_poisson_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (θ θ' : Fin n -> R) (x : X) (j : Fin n)
    : td_poisson hst θ x j - (td_poisson hst) θ' x j
      = sum_fin n (fun i => (pc hst) (td_coef_A t γ φ j i) x * (θ i - θ' i)).
  Proof.
    unfold td_poisson.
    transitivity (sum_fin n (fun i => (pc hst) (td_coef_A t γ φ j i) x * θ i)
                  - sum_fin n (fun i => (pc hst) (td_coef_A t γ φ j i) x * θ' i)); [cring_paths |].
    rewrite sum_fin_minus. apply sum_fin_ext. intro i. cring_paths.
  Qed.

  (** Its coefficients are bounded. *)
  Corollary td_poisson_coef_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (j i : Fin n) (x : X)
    : (Rabs ((pc hst) (td_coef_c r φ j) x) ≤ of_nat m * (2 * centred_bound (td_coef_c r φ j)) / δ)
      * (Rabs ((pc hst) (td_coef_A t γ φ j i) x)
         ≤ of_nat m * (2 * centred_bound (td_coef_A t γ φ j i)) / δ).
  Proof.
    exact (poisson_centred_bound t hd hm hδ hδ1 d hst _ x,
           poisson_centred_bound t hd hm hδ hδ1 d hst _ x).
  Qed.

End TDPoisson.

(** * 3. Examples *)

(** With zero rewards the constant coefficient vanishes, and at [θ = 0]
    the update given the state is the constant coefficient. *)
Example td_coef_c_zero `{ua : Univalence}
    {X : Type} {n : nat} (φ : X -> Fin n -> R) (j : Fin n) (x : X)
  : td_coef_c (fun _ => 0) φ j x = 0.
Proof. unfold td_coef_c. cring_paths. Qed.

Example td_cond_zero `{ua : Univalence} {X : Type} (t : X -> Pmf X) (r : X -> R) (γ : R) {n : nat}
  (φ : X -> Fin n -> R) (x : X) (j : Fin n)
  : td_cond t r γ φ (fun _ => 0) x j = td_coef_c r φ j x.
Proof.
  rewrite (@td_cond_affine _ t r γ _ φ ua).
  transitivity (td_coef_c r φ j x + sum_fin n (fun _ : Fin n => 0)).
  - apply ap. apply sum_fin_ext. intro i. cring_paths.
  - rewrite sum_fin_zero. cring_paths.
Qed.
