(** The sampled update of linear TD. A transition [(s, s')] is drawn
    from [d] and the chain [t]: [s] from [d], then [s'] from [t s]. At
    parameter [θ] the temporal-difference error is
    [δ = r s + γ (Φθ)(s') - (Φθ)(s)] and the sampled update is
    [G = δ φ(s)]; its expectation over the transition is the expected
    update [td_mean] of [MDP/LinearTDMean]. With [θs] a TD fixed point,
    [|G|² ≤ K₀ + K₁ |θ - θs|²] for constants built from finite sums over
    the states, by Cauchy-Schwarz, and the strong monotonicity of
    [td_mean] gives the drift [(θ - θs)ᵀ td_mean θ ≤ -(1 - γ) c |θ - θs|²].
    These are the two inequalities the Robbins-Siegmund lemma needs in
    [MDP/LinearTDConverge].

    Original; Tsitsiklis and Van Roy, "An analysis of temporal-difference
    learning with function approximation" (1997), for the update.

    Contents:
    1. The sampled update and its mean
    2. The drift
    3. The bound on the sampled update
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms Inequalities Abs.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum
  FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import VectorBounds.
From Quince.Probability Require Import FiniteSpace.
From Quince.MDP Require Import Pmf PmfExpectation PmfFunctor StationaryNorm
  LinearTDMean FiniteSelect.

Local Open Scope hierarchy_scope.

(** * 1. The sampled update and its mean *)

Section Sample.

  Context `{Funext} {X : Type} `{Finite X} (d : Pmf X) (t : X -> Pmf X) (r : X -> R) (γ : R) {n : nat}
    (φ : X -> Fin n -> R).

  Local Notation Φ := (feat φ).

  (** The law of a transition: [s] from [d], then [s'] from [t s]. *)
  Definition td_pair `{ua : Univalence}
      : Pmf (X * X) := pmf_bind d (fun x => pmf_map (fun y => (x, y)) (t x)).

  (** The temporal-difference error at a transition. *)
  Definition td_error (θ : Fin n -> R) (xy : X * X) : R
    := r (fst xy) + γ * Φ θ (snd xy) - Φ θ (fst xy).

  (** The sampled update at a transition. *)
  Definition td_dir (θ : Fin n -> R) (xy : X * X) (j : Fin n) : R := td_error θ xy * φ (fst xy) j.

  Lemma td_mean_pair `{ua : Univalence} (θ : Fin n -> R) (j : Fin n)
    : td_mean d t r γ φ θ j = pmf_expect td_pair (fun xy => td_dir θ xy j).
  Proof.
    unfold td_pair. rewrite pmf_expect_bind. unfold td_mean. apply pmf_expect_ext. intros x.
    rewrite pmf_expect_map. unfold td_dir, td_error, chain_expect. cbn.
    rewrite (pmf_expect_ext (t x) (fun a => (r x + γ * Φ θ a - Φ θ x) * φ x j)
               (fun a => (γ * φ x j) * Φ θ a + (r x - Φ θ x) * φ x j)).
    2:{ intro a. cring_paths. }
    rewrite pmf_expect_plus, pmf_expect_scal, pmf_expect_const. cring_paths.
  Qed.

  (** [(θ - θs) · G] at a transition. *)
  Definition td_inner (θs θ : Fin n -> R) (xy : X * X) : R
    := dot (fun i => θ i - θs i) (td_dir θ xy).

  Lemma dot_td_mean_pair `{ua : Univalence} (θs θ : Fin n -> R)
    : dot (fun i => θ i - θs i) (td_mean d t r γ φ θ) = pmf_expect td_pair (td_inner θs θ).
  Proof.
    unfold td_inner, dot. rewrite pmf_expect_sum_fin. apply sum_fin_ext. intro j.
    rewrite td_mean_pair. exact (pmf_expect_scal _ _ _)^.
  Qed.

  (** * 2. The drift *)

  (** At a TD fixed point [θs], [(θ - θs) · td_mean θ ≤ -(1 - γ) c |θ - θs|²]. *)
  Theorem td_drift `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (c : R) (hc : forall u, c * dot u u ≤ wnorm2 d (Φ u))
    (θs : Fin n -> R) (hfix : is_td_fixed d t r γ φ θs) (θ : Fin n -> R)
    : dot (fun i => θ i - θs i) (td_mean d t r γ φ θ)
      ≤ - ((1 - γ) * c * dot (fun i => θ i - θs i) (fun i => θ i - θs i)).
  Proof.
    pose proof (td_mean_strongly_monotone d t r γ φ hst hγ hγ1 c hc θ θs) as h.
    assert (e : dot (fun i => θ i - θs i) (fun j => td_mean d t r γ φ θ j - td_mean d t r γ φ θs j)
                = dot (fun i => θ i - θs i) (td_mean d t r γ φ θ)).
    { unfold dot. apply sum_fin_ext. intro j. rewrite (hfix j). cring_paths. }
    rewrite e in h. exact h.
  Qed.

  (** * 3. The bound on the sampled update *)

  Definition feat_bound `{ua : Univalence} : R := fsum (fun x => dot (φ x) (φ x)).

  Definition error_bound `{ua : Univalence}
      (θs : Fin n -> R) : R := fsum (fun xy => td_error θs xy * td_error θs xy).

  Lemma feat_bound_ge `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : dot (φ x) (φ x) ≤ feat_bound.
  Proof. exact (fsum_term_le (fun x => dot (φ x) (φ x)) (fun x => dot_self_nonneg (φ x)) x). Qed.

  Lemma feat_bound_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} : 0 ≤ feat_bound.
  Proof.
    unfold feat_bound. apply fsum_nonneg. intro x. exact (dot_self_nonneg _).
  Qed.

  Lemma error_bound_ge `{lem : ExcludedMiddle} `{ua : Univalence} (θs : Fin n -> R) (xy : X * X)
    : td_error θs xy * td_error θs xy ≤ error_bound θs.
  Proof. exact (fsum_term_le (fun xy => td_error θs xy * td_error θs xy) (fun _ => Rle_0_sqr _) xy). Qed.

  Definition td_K0 `{ua : Univalence} (θs : Fin n -> R) : R := 2 * feat_bound * error_bound θs.

  Definition td_K1 `{ua : Univalence} : R := 4 * (γ * γ + 1) * feat_bound * feat_bound.

  (** [|G|² ≤ K₀ + K₁ |θ - θs|²], by Cauchy-Schwarz for [(Φw)(s)]. *)
  Theorem td_dir_bound `{lem : ExcludedMiddle} `{ua : Univalence} (θs θ : Fin n -> R) (xy : X * X)
    : dot (td_dir θ xy) (td_dir θ xy)
      ≤ td_K0 θs + td_K1 * dot (fun i => θ i - θs i) (fun i => θ i - θs i).
  Proof.
    set (w := fun i => θ i - θs i). destruct xy as [x y].
    pose proof (feat_bound_ge x) as bx. pose proof (feat_bound_ge y) as bY.
    pose proof (error_bound_ge θs (x, y)) as be. pose proof feat_bound_nonneg as fb0.
    pose proof (sum_fin_cauchy_schwarz n (φ x) w) as cx.
    change (Φ w x * Φ w x ≤ dot (φ x) (φ x) * dot w w) in cx.
    pose proof (sum_fin_cauchy_schwarz n (φ y) w) as cy.
    change (Φ w y * Φ w y ≤ dot (φ y) (φ y) * dot w w) in cy.
    assert (e1 : dot (td_dir θ (x, y)) (td_dir θ (x, y))
                 = td_error θ (x, y) * td_error θ (x, y) * dot (φ x) (φ x)).
    { unfold dot, td_dir. cbn. rewrite sum_fin_mult_l. apply sum_fin_ext. intro j. cring_paths. }
    assert (e2 : td_error θ (x, y) = td_error θs (x, y) + (γ * Φ w y - Φ w x)).
    { unfold td_error. cbn. rewrite <- (feat_minus φ θ θs y), <- (feat_minus φ θ θs x). cring_paths. }
    rewrite e1, e2. clear e1 e2. unfold td_K0, td_K1.
    pose proof (dot_self_nonneg (φ x)) as nx0. pose proof (dot_self_nonneg w) as v0.
    set (es := td_error θs (x, y)) in *. set (a := Φ w y) in *. set (b := Φ w x) in *.
    set (Nx := dot (φ x) (φ x)) in *. set (Ny := dot (φ y) (φ y)) in *. set (V := dot w w) in *.
    set (Fb := feat_bound) in *. set (Eb := error_bound θs) in *. set (g := γ) in *.
    assert (q1 : (es + (g * a - b)) * (es + (g * a - b))
                 ≤ 2 * (es * es) + 4 * (g * g * (a * a)) + 4 * (b * b)).
    { assert (id : 2 * (es * es) + 4 * (g * g * (a * a)) + 4 * (b * b)
                   - (es + (g * a - b)) * (es + (g * a - b))
                   = (es - (g * a - b)) * (es - (g * a - b)) + 2 * ((g * a + b) * (g * a + b)))
        by cring_paths.
      assert (h : 0 ≤ (es - (g * a - b)) * (es - (g * a - b)) + 2 * ((g * a + b) * (g * a + b))).
      { pose proof (Rle_0_sqr (es - (g * a - b))). pose proof (Rle_0_sqr (g * a + b)). linarith. }
      rewrite <- id in h. linarith. }
    assert (q2 : a * a ≤ Fb * V) by (pose proof (Rmult_le_compat_r _ _ _ v0 bY); linarith).
    assert (q3 : b * b ≤ Fb * V) by (pose proof (Rmult_le_compat_r _ _ _ v0 bx); linarith).
    pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr g) q2) as q4.
    assert (qM : (es + (g * a - b)) * (es + (g * a - b))
                 ≤ 2 * Eb + 4 * (g * g * (Fb * V)) + 4 * (Fb * V)) by linarith.
    assert (m0 : 0 ≤ 2 * Eb + 4 * (g * g * (Fb * V)) + 4 * (Fb * V))
      by (pose proof (Rle_0_sqr (es + (g * a - b))); linarith).
    pose proof (Rmult_le_compat_r _ _ _ nx0 qM) as h1. pose proof (Rmult_le_compat_l _ _ _ m0 bx) as h2.
    assert (e : (2 * Eb + 4 * (g * g * (Fb * V)) + 4 * (Fb * V)) * Fb
                = 2 * Fb * Eb + 4 * (g * g + 1) * Fb * Fb * V) by cring_paths.
    rewrite <- e. linarith.
  Qed.

  Lemma td_K1_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} : 0 ≤ td_K1.
  Proof.
    unfold td_K1. pose proof feat_bound_nonneg as f0. pose proof (Rle_0_sqr γ).
    assert (h : 0 ≤ 4 * (γ * γ + 1)) by linarith.
    exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ h f0) f0).
  Qed.

  Lemma td_K0_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (θs : Fin n -> R) : 0 ≤ td_K0 θs.
  Proof.
    unfold td_K0. pose proof feat_bound_nonneg as f0.
    assert (e0 : 0 ≤ error_bound θs).
    { unfold error_bound. apply fsum_nonneg. intro xy.
      exact (Rle_0_sqr _). }
    assert (h : 0 ≤ 2 * feat_bound) by linarith.
    exact (Rmult_le_pos _ _ h e0).
  Qed.

  (** [|(θ - θs) · G| ≤ K₀ + (1 + K₁) |θ - θs|²]. *)
  Corollary td_inner_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (θs θ : Fin n -> R) (xy : X * X)
    : Rabs (td_inner θs θ xy)
      ≤ td_K0 θs + (1 + td_K1) * dot (fun i => θ i - θs i) (fun i => θ i - θs i).
  Proof.
    pose proof (dot_abs_le (fun i => θ i - θs i) (td_dir θ xy)) as h.
    pose proof (td_dir_bound θs θ xy). unfold td_inner.
    assert (e : (1 + td_K1) * dot (fun i => θ i - θs i) (fun i => θ i - θs i)
                = dot (fun i => θ i - θs i) (fun i => θ i - θs i)
                  + td_K1 * dot (fun i => θ i - θs i) (fun i => θ i - θs i)) by cring_paths.
    rewrite e. linarith.
  Qed.

End Sample.

(** * 4. Examples *)

(** One constant feature: the error is [r s + γ θ - θ], the update the
    error itself. *)
Example td_error_one {X : Type} (r : X -> R) (γ : R) (θ : Fin 1 -> R) (x y : X)
  : td_error r γ (fun _ _ => 1) θ (x, y) = r x + γ * (0 + 1 * θ (inr tt)) - (0 + 1 * θ (inr tt))
  := idpath.

Example td_dir_one {X : Type} (r : X -> R) (γ : R) (θ : Fin 1 -> R) (x y : X) (j : Fin 1)
  : td_dir r γ (fun _ _ => 1) θ (x, y) j = td_error r γ (fun _ _ => 1) θ (x, y) * 1
  := idpath.

Example td_inner_unfold {X : Type} (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R)
  (θs θ : Fin n -> R) (xy : X * X)
  : td_inner r γ φ θs θ xy = dot (fun i => θ i - θs i) (td_dir r γ φ θ xy)
  := idpath.

(** From a point mass and a deterministic chain the transition is [(x, y)]. *)
Example td_pair_dirac `{ua : Univalence} {X : Type} (x y : X) (f : X * X -> R)
  : pmf_expect (td_pair (pmf_ret x) (fun _ => pmf_ret y)) f = f (x, y).
Proof.
  unfold td_pair. rewrite pmf_expect_bind, pmf_expect_ret, pmf_expect_map, pmf_expect_ret.
  reflexivity.
Qed.

Example td_K1_unfold `{ua : Univalence}
    {X : Type} `{Finite X} (γ : R) {n : nat} (φ : X -> Fin n -> R)
  : td_K1 γ φ = 4 * (γ * γ + 1) * fsum (fun x => dot (φ x) (φ x)) * fsum (fun x => dot (φ x) (φ x))
  := idpath.

Example td_K0_unfold `{ua : Univalence}
    {X : Type} `{Finite X} (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R)
  (θs : Fin n -> R)
  : td_K0 r γ φ θs = 2 * feat_bound φ * fsum (fun xy => td_error r γ φ θs xy * td_error r γ φ θs xy)
  := idpath.
