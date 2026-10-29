(** Bounds on the perturbation of linear TD along a chain. The Poisson
    solution of the Markov noise is affine in the parameter,
    [Ĝ(θ, x) = Ĝ(θs, x) + Â(x) (θ - θs)] ([LinearTDPoisson]), so with
    [KG = Σ_x |Ĝ(θs, x)|²] and [KA = Σ_x ‖Â(x)‖²] (the squared Frobenius
    norms) [|Ĝ(θ, x)|² ≤ 3 KG + 3 KA V] for [V = |θ - θs|²], and
    [|H(θ, x)| ≤ KH (1 + V)] for [H(θ, x) = (θ - θs)ᵀ Ĝ(θ, x)] and
    [KH = 1 + 3 KA + 3 KG]. After a step [θ' = θ + α d] with [0 ≤ α ≤ 1],
    [H(θ', y) - H(θ, y) = α dᵀ Ĝ(θ, y) + α (θ' - θs)ᵀ Â(y) d], and
    [|d|² ≤ K₀ + K₁ V] ([LinearTDSample]) gives
    [|H(θ', y) - H(θ, y)| ≤ α KR (1 + V)]. So the remainder of
    [LinearTDChainStep] is small: for [0 ≤ α' ≤ α ≤ 1],
    [|α' H(θ', y) - α H(θ, y)| ≤ (α' α KR + (α - α') KH) (1 + V)].

    Original, following J. N. Tsitsiklis and B. Van Roy (1997), section
    VI, and A. Benveniste, M. Métivier and P. Priouret, *Adaptive
    Algorithms and Stochastic Approximations*, part II, chapter 2;
    nothing copied.

    Contents:
    1. The size of the perturbation
    2. The remainder
    3. Examples

    Layer: MDP.
    Dependencies: LinearTDChainStep, LinearTDPoisson,
    ChainPoissonFinite, LinearTDSample, LinearTDMean, FiniteSelect,
    ChainMixing, StationaryNorm, Pmf; LinearAlgebra DotProduct,
    EuclideanNorm; Analysis VectorBounds; Probability FiniteSpace;
    Combinatorics ListSum, FiniteSum, FiniteSumRing, FiniteTypes;
    Numbers Linarith; Reals Axioms, Derived, Ring, Order, Inequalities,
    Abs, AbsTriangle; Hierarchy Operations, Notations, Orders, Ring,
    OrderedRing, FinInduction, FinNat, FinSeq, FinSets; HoTT Basics,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat FinInduction FinSeq
  Operations Notations Orders Ring OrderedRing.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum
  FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import VectorBounds.
From Quince.Probability Require Import FiniteSpace.
From Quince.MDP Require Import Pmf StationaryNorm ChainMixing ChainPoissonFinite LinearTDMean
  FiniteSelect LinearTDSample LinearTDPoisson LinearTDChainStep.

Local Open Scope hierarchy_scope.

Section Bounds.

  Context `{Funext} {X : Type} `{Finite X} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X}
    (hd : doeblin t m δ ν) (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
    (hst : is_stationary d t) (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R)
    (θs : Fin n -> R).

  Local Notation G := (td_poisson t hd hm hδ hδ1 d hst r γ φ).
  Local Notation HH := (td_H t hd hm hδ hδ1 d hst r γ φ θs).
  Local Notation dir := (td_dir r γ φ).
  Local Notation err θ := (fun i => θ i - θs i).
  Local Notation V θ := (dot (err θ) (err θ)).

  (** * 1. The size of the perturbation *)

  (** [Â(x)], the linear part of [Ĝ(·, x)]. *)
  Definition td_Amat (x : X) : Fin n -> Fin n -> R
    := fun j i => poisson_centred t hd hm hδ hδ1 d hst (td_coef_A t γ φ j i) x.

  Definition td_KG : R := fsum (fun x => dot (G θs x) (G θs x)).

  Definition td_KA : R := fsum (fun x => matrix_bound (td_Amat x)).

  Definition td_KH : R := 1 + 3 * td_KA + 3 * td_KG.

  Lemma td_KG_ge (x : X) : dot (G θs x) (G θs x) ≤ td_KG.
  Proof. exact (fsum_term_le (fun y => dot (G θs y) (G θs y)) (fun y => dot_self_nonneg _) x). Qed.

  Lemma td_KA_ge (x : X) : matrix_bound (td_Amat x) ≤ td_KA.
  Proof. exact (fsum_term_le (fun y => matrix_bound (td_Amat y)) (fun y => matrix_bound_nonneg _) x). Qed.

  Lemma td_KG_nonneg : 0 ≤ td_KG.
  Proof. exact (fsum_nonneg _ (fun y => dot_self_nonneg _)). Qed.

  Lemma td_KA_nonneg : 0 ≤ td_KA.
  Proof. exact (fsum_nonneg _ (fun y => matrix_bound_nonneg _)). Qed.

  (** [Ĝ(θ, x) = Ĝ(θs, x) + Â(x) (θ - θs)]. *)
  Lemma td_G_split (θ : Fin n -> R) (x : X)
    : G θ x = fun j => G θs x j + sum_fin n (fun i => td_Amat x j i * (θ i - θs i)).
  Proof.
    apply path_forall. intro j.
    pose proof (td_poisson_minus t hd hm hδ hδ1 d hst r γ φ θ θs x j) as e.
    transitivity ((G θ x j - G θs x j) + G θs x j); [ring_paths |].
    rewrite e. unfold td_Amat. ring_paths.
  Qed.

  Theorem td_G_bound (θ : Fin n -> R) (x : X)
    : dot (G θ x) (G θ x) ≤ 3 * td_KG + 3 * (td_KA * V θ).
  Proof.
    rewrite (td_G_split θ x).
    refine (Rle_trans _ _ _ (dot_plus_sq_le _ _) _).
    pose proof (matrix_apply_bound (td_Amat x) (err θ)) as h1.
    change (dot (fun j => sum_fin n (fun i => td_Amat x j i * err θ i))
              (fun j => sum_fin n (fun i => td_Amat x j i * err θ i))
            ≤ matrix_bound (td_Amat x) * dot (err θ) (err θ)) in h1.
    pose proof (Rmult_le_compat_r _ _ _ (dot_self_nonneg (err θ)) (td_KA_ge x)) as h2.
    pose proof (td_KG_ge x). cbv beta in h1. linarith.
  Qed.

  Theorem td_H_bound (θ : Fin n -> R) (x : X) : Rabs (HH θ x) ≤ td_KH * (1 + V θ).
  Proof.
    unfold td_H. refine (Rle_trans _ _ _ (dot_abs_le _ _) _).
    pose proof (td_G_bound θ x) as h1. pose proof (dot_self_nonneg (err θ)) as v0.
    pose proof td_KA_nonneg as a0. pose proof td_KG_nonneg as g0.
    pose proof (Rmult_le_pos _ _ g0 v0) as p0.
    assert (e : td_KH * (1 + V θ) = V θ + 3 * td_KG + 3 * (td_KA * V θ)
                                    + (1 + 3 * td_KA + 3 * (td_KG * V θ)))
      by (unfold td_KH; ring_paths).
    rewrite e. linarith.
  Qed.

  (** * 2. The remainder *)

  Local Notation K0 := (td_K0 r γ φ θs).
  Local Notation K1 := (td_K1 γ φ).

  Definition td_KR : R := K0 + K1 + 3 * td_KG + 3 * td_KA + 3 + (3 + td_KA) * (K0 + K1).

  (** [H(θ', y) - H(θ, y) = α dᵀ Ĝ(θ, y) + α (θ' - θs)ᵀ Â(y) d]. *)
  Lemma td_H_step (α : R) (θ : Fin n -> R) (x y : X)
    : HH (td_next r γ φ α θ x y) y - HH θ y
      = α * dot (dir θ (x, y)) (G θ y)
        + α * dot (err (td_next r γ φ α θ x y))
                   (fun j => sum_fin n (fun i => td_Amat y j i * dir θ (x, y) i)).
  Proof.
    set (θ' := td_next r γ φ α θ x y).
    assert (eG : forall j, G θ' y j
                           = G θ y j + α * sum_fin n (fun i => td_Amat y j i * dir θ (x, y) i)).
    { intro j. pose proof (td_poisson_minus t hd hm hδ hδ1 d hst r γ φ θ' θ y j) as e.
      rewrite sum_fin_mult_l.
      transitivity (G θ y j + (G θ' y j - G θ y j)); [ring_paths |].
      rewrite e. apply ap. apply sum_fin_ext. intro i. unfold θ', td_next, td_Amat. ring_paths. }
    unfold td_H, dot. rewrite !sum_fin_mult_l, sum_fin_minus, <- sum_fin_plus.
    apply sum_fin_ext. intro j. rewrite eG. unfold θ', td_next. ring_paths.
  Qed.

  Theorem td_H_step_bound (α : R) (θ : Fin n -> R) (x y : X) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    : Rabs (HH (td_next r γ φ α θ x y) y - HH θ y) ≤ α * (td_KR * (1 + V θ)).
  Proof.
    rewrite td_H_step.
    set (dd := dir θ (x, y)).
    set (Ad := fun j => sum_fin n (fun i => td_Amat y j i * dd i)).
    set (e' := err (td_next r γ φ α θ x y)).
    pose proof (td_dir_bound r γ φ θs θ (x, y)) as hD. change (dot dd dd ≤ K0 + K1 * V θ) in hD.
    pose proof (td_G_bound θ y) as hG.
    pose proof (dot_abs_le dd (G θ y)) as h1.
    pose proof (dot_abs_le e' Ad) as h2.
    pose proof (matrix_apply_bound (td_Amat y) dd) as h3.
    change (dot Ad Ad ≤ matrix_bound (td_Amat y) * dot dd dd) in h3.
    pose proof (Rmult_le_compat_r _ _ _ (dot_self_nonneg dd) (td_KA_ge y)) as h4.
    pose proof (dot_self_nonneg dd) as d0. pose proof (dot_self_nonneg (err θ)) as v0.
    (* [|θ' - θs|² ≤ 3 V + 3 |d|²] *)
    assert (h5 : dot e' e' ≤ 3 * V θ + 3 * dot dd dd).
    { assert (ee : e' = fun i => err θ i + α * dd i)
        by (apply path_forall; intro i; unfold e', dd, td_next; ring_paths).
      rewrite ee, dot_step.
      pose proof (dot_abs_le (err θ) dd) as h6. pose proof (Rle_abs (dot (err θ) dd)) as h7.
      pose proof (Rabs_pos (dot (err θ) dd)) as h8.
      assert (aa : 0 ≤ α + α) by linarith.
      pose proof (Rmult_le_compat_l _ _ _ aa h7) as h9.
      assert (a2 : α + α ≤ 2) by linarith.
      pose proof (Rmult_le_compat_r _ _ _ h8 a2) as h10.
      assert (a3 : α * α ≤ 1).
      { pose proof (Rmult_le_compat_l _ _ _ hα0 hα1) as q.
        assert (e1 : α * 1 = α) by ring_paths. rewrite e1 in q. linarith. }
      pose proof (Rmult_le_compat_r _ _ _ d0 a3) as h11.
      assert (e12 : 1 * dot dd dd = dot dd dd) by ring_paths. rewrite e12 in h11.
      linarith. }
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
    rewrite !Rabs_mult, (Rabs_pos_eq α hα0).
    pose proof (td_K0_nonneg r γ φ θs) as k0. pose proof (td_K1_nonneg γ φ) as k1.
    pose proof td_KA_nonneg as ka. pose proof td_KG_nonneg as kg.
    pose proof (Rmult_le_compat_l _ _ _ ka hD) as h6.
    assert (e6 : td_KA * (K0 + K1 * V θ) = td_KA * K0 + td_KA * K1 * V θ) by ring_paths.
    rewrite e6 in h6.
    assert (hS : Rabs (dot dd (G θ y)) + Rabs (dot e' Ad)
                 ≤ 4 * K0 + 4 * (K1 * V θ) + 3 * td_KG + 3 * (td_KA * V θ) + 3 * V θ
                   + td_KA * K0 + td_KA * K1 * V θ) by linarith.
    assert (e : td_KR * (1 + V θ)
                = (4 * K0 + 4 * (K1 * V θ) + 3 * td_KG + 3 * (td_KA * V θ) + 3 * V θ
                   + td_KA * K0 + td_KA * K1 * V θ)
                  + ((4 * K0 + 3 * td_KG + td_KA * K0) * V θ
                     + (4 * K1 + 3 * td_KA + 3 + td_KA * K1))) by (unfold td_KR; ring_paths).
    assert (p1 : 0 ≤ (4 * K0 + 3 * td_KG + td_KA * K0) * V θ).
    { apply Rmult_le_pos; [| exact v0]. pose proof (Rmult_le_pos _ _ ka k0). linarith. }
    assert (p2 : 0 ≤ 4 * K1 + 3 * td_KA + 3 + td_KA * K1)
      by (pose proof (Rmult_le_pos _ _ ka k1); linarith).
    assert (hT : Rabs (dot dd (G θ y)) + Rabs (dot e' Ad) ≤ td_KR * (1 + V θ))
      by (rewrite e; linarith).
    transitivity (α * (Rabs (dot dd (G θ y)) + Rabs (dot e' Ad))); [right; ring_paths |].
    exact (Rmult_le_compat_l _ _ _ hα0 hT).
  Qed.

  (** The remainder of [LinearTDChainStep], for [0 ≤ α' ≤ α ≤ 1]. *)
  Theorem td_remainder_bound (α α' : R) (θ : Fin n -> R) (x y : X) (h0 : 0 ≤ α') (h1 : α' ≤ α)
    (h2 : α ≤ 1)
    : Rabs (α' * HH (td_next r γ φ α θ x y) y - α * HH θ y)
      ≤ (α' * α * td_KR + (α - α') * td_KH) * (1 + V θ).
  Proof.
    set (H' := HH (td_next r γ φ α θ x y) y). set (H0' := HH θ y).
    assert (e : α' * H' - α * H0' = α' * (H' - H0') + (α' - α) * H0') by ring_paths.
    rewrite e. refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
    rewrite !Rabs_mult, (Rabs_pos_eq α' h0), (Rabs_minus_sym α' α), (Rabs_pos_eq (α - α'))
      by linarith.
    pose proof (Rmult_le_compat_l _ _ _ h0 (td_H_step_bound α θ x y ltac:(linarith) h2)) as q1.
    assert (hd' : 0 ≤ α - α') by linarith.
    pose proof (Rmult_le_compat_l _ _ _ hd' (td_H_bound θ y)) as q2.
    assert (e2 : (α' * α * td_KR + (α - α') * td_KH) * (1 + V θ)
                 = α' * (α * (td_KR * (1 + V θ))) + (α - α') * (td_KH * (1 + V θ)))
      by ring_paths.
    rewrite e2. unfold H', H0'. linarith.
  Qed.

End Bounds.

(** * 3. Examples *)

(** At [θ = θs] the perturbation [H] vanishes. *)
Example td_H_at_fixed `{Funext} {X : Type} `{Finite X} (t : X -> Pmf X) {m : nat} {δ : R}
  {ν : Pmf X} (hd : doeblin t m δ ν) (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
  (hst : is_stationary d t) (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R)
  (θs : Fin n -> R) (x : X)
  : td_H t hd hm hδ hδ1 d hst r γ φ θs θs x = 0.
Proof.
  unfold td_H, dot. transitivity (sum_fin n (fun _ : Fin n => 0)); [| exact (sum_fin_zero n)].
  apply sum_fin_ext. intro j. ring_paths.
Qed.

(** The constant [KH] is at least one. *)
Example td_KH_ge_1 `{Funext} {X : Type} `{Finite X} (t : X -> Pmf X) {m : nat} {δ : R}
  {ν : Pmf X} (hd : doeblin t m δ ν) (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X)
  (hst : is_stationary d t) (r : X -> R) (γ : R) {n : nat} (φ : X -> Fin n -> R)
  (θs : Fin n -> R)
  : 1 ≤ td_KH t hd hm hδ hδ1 d hst r γ φ θs.
Proof.
  unfold td_KH. pose proof (td_KA_nonneg t hd hm hδ hδ1 d hst γ φ) as a.
  pose proof (td_KG_nonneg t hd hm hδ hδ1 d hst r γ φ θs) as b.
  linarith.
Qed.
