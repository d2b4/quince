(** The expected update of linear TD under a stationary distribution.
    States carry features [φ s : Fin n -> R], a parameter [θ] values a
    state at [(Φθ) s = Σ_j φ s j θ j], and the expected update, drawing
    the state from a stationary distribution [d] of the chain [t] and
    the next state from [t s], is
    [g θ = E_d [(r s + γ (P Φθ) s - (Φθ) s) φ s]]. By
    [MDP/StationaryNorm], [g] is strongly monotone:
    [(θ - θ')ᵀ (g θ - g θ') ≤ -(1 - γ) ‖Φ(θ - θ')‖²_d], and
    [≤ -(1 - γ) c ‖θ - θ'‖²] when [c ‖u‖² ≤ ‖Φu‖²_d] for every [u], which
    independent features under a distribution charging every state
    give. The TD fixed point, [g θ = 0], says that the Bellman residual
    of [Φθ] is [d]-orthogonal to every feature, the projected Bellman
    equation; it is unique.

    Original, following Tsitsiklis and Van Roy, *An analysis of
    temporal-difference learning with function approximation* (IEEE
    Transactions on Automatic Control 42(5), 1997), at λ = 0: the
    expected update is lemma 8's [E₀[s(r, X)] = Φ'D(T(Φr) - Φr)]
    (printed p. 682); the monotonicity bound is the last inequality of
    the proof of lemma 9 (p. 683), there between a parameter and the
    fixed point, here between any two parameters; uniqueness of the
    TD fixed point is the uniqueness in theorem 1, part 3 (p. 679), in
    the form [Φ'D(T(Φr⋆) - Φr⋆) = 0] of section VI (p. 684), [r⋆]
    the paper's starred [r], for
    features with [c ‖u‖² ≤ ‖Φu‖²_d], [0 < c]. Existence of the fixed
    point, and theorem 1's error bound, are not proved here; nothing
    copied.

    Contents:
    1. Features, the expected update, the TD fixed point
    2. The difference of two updates
    3. Monotonicity; uniqueness of the fixed point
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Notations OrderedSquares CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import VectorBounds.
From Quince.MDP Require Import Pmf PmfExpectation StationaryNorm.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Features, the expected update, the TD fixed point *)

(** [(Φθ) s]. *)
Definition feat {X : Type} {n : nat} (φ : X -> Fin n -> R) (θ : Fin n -> R) (s : X) : R
  := sum_fin n (fun j => φ s j * θ j).

Definition td_mean {X : Type} (d : Pmf X) (t : X -> Pmf X) (r : X -> R) (γ : R) {n : nat}
  (φ : X -> Fin n -> R) (θ : Fin n -> R) (j : Fin n) : R
  := pmf_expect d (fun s => (r s + γ * chain_expect t (feat φ θ) s - feat φ θ s) * φ s j).

(** The projected Bellman equation. *)
Definition is_td_fixed {X : Type} (d : Pmf X) (t : X -> Pmf X) (r : X -> R) (γ : R) {n : nat}
  (φ : X -> Fin n -> R) (θ : Fin n -> R) : Type
  := forall j, td_mean d t r γ φ θ j = 0.

Section TDMean.

  Context {X : Type} (d : Pmf X) (t : X -> Pmf X) (r : X -> R) (γ : R) {n : nat}
    (φ : X -> Fin n -> R).

  Local Notation g := (td_mean d t r γ φ).
  Local Notation Φ := (feat φ).

  (** * 2. The difference of two updates *)

  Lemma feat_minus (θ θ' : Fin n -> R) (s : X)
    : Φ θ s - Φ θ' s = Φ (fun j => θ j - θ' j) s.
  Proof.
    unfold feat. rewrite sum_fin_minus. apply sum_fin_ext. intro j. cring_paths.
  Qed.

  Lemma td_mean_minus (θ θ' : Fin n -> R) (j : Fin n)
    : g θ j - g θ' j
      = pmf_expect d (fun s => (γ * chain_expect t (Φ (fun i => θ i - θ' i)) s
                                - Φ (fun i => θ i - θ' i) s) * φ s j).
  Proof.
    unfold td_mean. rewrite <- pmf_expect_minus. apply pmf_expect_ext. intro s.
    rewrite <- (feat_minus θ θ' s).
    assert (e : chain_expect t (Φ (fun i => θ i - θ' i)) s
                = chain_expect t (Φ θ) s - chain_expect t (Φ θ') s).
    { rewrite <- chain_expect_minus. apply pmf_expect_ext. intro x. exact (feat_minus θ θ' x)^. }
    rewrite e. cring_paths.
  Qed.

  Lemma dot_td_mean (θ θ' : Fin n -> R)
    : dot (fun i => θ i - θ' i) (fun j => g θ j - g θ' j)
      = γ * pmf_expect d (fun s => Φ (fun i => θ i - θ' i) s
                                   * chain_expect t (Φ (fun i => θ i - θ' i)) s)
        - wnorm2 d (Φ (fun i => θ i - θ' i)).
  Proof.
    set (u := fun i => θ i - θ' i).
    set (G := fun s => γ * chain_expect t (Φ u) s - Φ u s).
    unfold dot. rewrite (sum_fin_ext n _ (fun j => pmf_expect d (fun s => u j * (G s * φ s j)))).
    2:{ intro j. rewrite td_mean_minus. exact (pmf_expect_scal d (u j) _)^. }
    rewrite <- pmf_expect_sum_fin. unfold wnorm2.
    rewrite <- pmf_expect_scal, <- pmf_expect_minus. apply pmf_expect_ext. intro s.
    rewrite (sum_fin_ext n _ (fun j => G s * (φ s j * u j))).
    2:{ intro j. cring_paths. }
    rewrite <- sum_fin_mult_l. unfold G. change (sum_fin n (fun k => φ s k * u k)) with (Φ u s). cring_paths.
  Qed.

  (** * 3. Monotonicity; uniqueness of the fixed point *)

  Theorem td_mean_monotone (hst : is_stationary d t) (hγ : 0 ≤ γ) (θ θ' : Fin n -> R)
    : dot (fun i => θ i - θ' i) (fun j => g θ j - g θ' j)
      ≤ - ((1 - γ) * wnorm2 d (Φ (fun i => θ i - θ' i))).
  Proof.
    rewrite dot_td_mean.
    pose proof (Rmult_le_compat_l _ _ _ hγ (wdot_chain_le d t hst (Φ (fun i => θ i - θ' i)))) as h.
    assert (e : - ((1 - γ) * wnorm2 d (Φ (fun i => θ i - θ' i)))
                = γ * wnorm2 d (Φ (fun i => θ i - θ' i)) - wnorm2 d (Φ (fun i => θ i - θ' i)))
      by cring_paths.
    rewrite e. linarith.
  Qed.

  (** With [c ‖u‖² ≤ ‖Φu‖²_d] for every [u]. *)
  Theorem td_mean_strongly_monotone (hst : is_stationary d t) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (c : R) (hc : forall u, c * dot u u ≤ wnorm2 d (Φ u)) (θ θ' : Fin n -> R)
    : dot (fun i => θ i - θ' i) (fun j => g θ j - g θ' j)
      ≤ - ((1 - γ) * c * dot (fun i => θ i - θ' i) (fun i => θ i - θ' i)).
  Proof.
    pose proof (td_mean_monotone hst hγ θ θ') as h.
    assert (h1 : 0 ≤ 1 - γ) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ h1 (hc (fun i => θ i - θ' i))) as h2.
    assert (e : (1 - γ) * c * dot (fun i => θ i - θ' i) (fun i => θ i - θ' i)
                = (1 - γ) * (c * dot (fun i => θ i - θ' i) (fun i => θ i - θ' i)))
      by cring_paths.
    rewrite e. linarith.
  Qed.

  Context `{Funext}.

  Theorem td_fixed_unique (hst : is_stationary d t) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (c : R) (hc0 : 0 < c) (hc : forall u, c * dot u u ≤ wnorm2 d (Φ u))
    (θ θ' : Fin n -> R) (h : is_td_fixed d t r γ φ θ) (h' : is_td_fixed d t r γ φ θ')
    : θ = θ'.
  Proof.
    set (u := fun i => θ i - θ' i).
    pose proof (td_mean_strongly_monotone hst hγ (Rlt_le_incl _ _ hγ1) c hc θ θ') as m.
    assert (z : dot u (fun j => g θ j - g θ' j) = 0).
    { unfold dot. rewrite (sum_fin_ext n _ (fun _ => 0)).
      - exact (sum_fin_zero n).
      - intro j. rewrite (h j), (h' j). cring_paths. }
    fold u in m. rewrite z in m.
    assert (hp : 0 < (1 - γ) * c) by (apply Rmult_lt_0_compat; linarith).
    assert (hs : dot u u ≤ 0).
    { assert (e : - ((1 - γ) * c * dot u u) = ((1 - γ) * c) * (- dot u u)) by cring_paths.
      rewrite e in m. pose proof (nonneg_of_mult_pos_l _ _ hp m). linarith. }
    apply path_forall. intro j.
    pose proof (coord_sq_le u j) as hj. change (u j * u j ≤ dot u u) in hj.
    assert (e : u j = 0).
    { apply square_zero. exact (Rle_antisym _ _ (Rle_trans _ _ _ hj hs) (Rle_0_sqr _)). }
    unfold u in e.
    refine ((_ : θ j = (θ j - θ' j) + θ' j) @ ap (fun x => x + θ' j) e @ _); cring_paths.
  Qed.

End TDMean.

(** * 4. Examples *)

(** One feature, the constant 1: [Φθ] is constant at [θ], and the update is
    [E_d r + γ θ - θ]. *)
Example feat_one {X : Type} (θ : Fin 1 -> R) (s : X)
  : feat (fun _ _ => 1) θ s = 0 + 1 * θ (inr tt)
  := idpath.

Example dot_one (u v : Fin 1 -> R) : dot u v = 0 + u (inr tt) * v (inr tt)
  := idpath.

Example td_mean_unfold {X : Type} (d : Pmf X) (t : X -> Pmf X) (r : X -> R) (γ : R)
  (θ : Fin 1 -> R) (j : Fin 1)
  : td_mean d t r γ (fun _ _ => 1) θ j
    = pmf_expect d (fun s => (r s + γ * pmf_expect (t s) (fun _ => 0 + 1 * θ (inr tt))
                              - (0 + 1 * θ (inr tt))) * 1)
  := idpath.

End Classical.
