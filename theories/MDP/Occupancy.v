(** Discounted state occupancies and the distribution mismatch
    coefficient. For a deterministic rule [σ] and start weights [ρ],
    [d^σ_ρ(x) = (1 - γ) Σ_s ρ(s) Σ_n γⁿ P_σⁿ(s, x)] is the discounted
    occupancy of [x] ([occupancy]): a discounted expectation from [ρ] is
    the sum of the function against [d^σ_ρ], over [1 - γ]
    ([occupancy_expect]); [d^σ_ρ ≥ 0] for [ρ ≥ 0] ([occupancy_nonneg]);
    and [d^σ_ρ] sums to [Σ ρ] ([occupancy_sum]), so it is a distribution
    when [ρ] is. The mismatch coefficient [‖d / d'‖_∞] of two such
    functions is the largest ratio [d(x) / d'(x)] ([mismatch_coeff]).
    Examples: from the start weights 0 the occupancy is 0, and the
    mismatch coefficient of 0 against any [d'] is 0.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, the discounted state distribution (page 2, (3)) and the
    distribution mismatch coefficient (page 28, before (268)); nothing
    copied.

    Contents:
    1. Occupancies and the mismatch coefficient
    2. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import FiniteMax.
From Quince.MDP Require Import Pmf Mdp BellmanResidual SoftmaxPartial SoftmaxGradient.
Local Open Scope hierarchy_scope.

(** * 1. Occupancies and the mismatch coefficient *)

Section Occupancy.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  (** The discounted occupancy [d^σ_ρ(x)] of [x] under [σ] from [ρ]. *)
  Definition occupancy `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule (A := A)) (ρ : X -> R) (x : X) : R
    := fsum (fun s => ρ s * occ_expect t γ hγ0 hγ1 σ s (fun y => if dec_paths x y then 1 else 0)).

  (** The mismatch coefficient [‖d / d'‖_∞]; the ratios here are never
      negative, and [fmax] is at least 0. *)
  Definition mismatch_coeff `{lem : ExcludedMiddle} `{ua : Univalence}
      (d d' : X -> R) : R := fmax (fun x => d x / d' x).

  Context (σ : DecRule (A := A)) (ρ : X -> R).

  Local Notation D := (disc_expect t γ hγ0 hγ1 σ).

  Lemma occupancy_expect `{lem : ExcludedMiddle} `{ua : Univalence} (f : X -> R)
    : fsum (fun s => ρ s * D s f) = / (1 - γ) * fsum (fun x => f x * occupancy σ ρ x).
  Proof.
    pose proof (Rlt_minus_pos _ _ hγ1) as hg.
    transitivity (fsum (fun s => fsum (fun x => ρ s * (f x
                    * D s (fun y => if dec_paths x y then 1 else 0))))).
    { apply fsum_ext. intros s. rewrite disc_expect_visits. exact (fsum_mult_l (ρ s) _). }
    rewrite fsum_swap, fsum_mult_l. apply fsum_ext. intros x.
    unfold occupancy, occ_expect. rewrite !fsum_mult_l. apply fsum_ext. intros s.
    cfield_paths. repeat split; positivity.
  Qed.

  Lemma occupancy_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s, 0 ≤ ρ s) (x : X) : 0 ≤ occupancy σ ρ x.
  Proof.
    pose proof (Rlt_minus_pos _ _ hγ1) as hg.
    apply fsum_nonneg. intros s. apply Rmult_le_pos; [exact (hρ s) |].
    unfold occ_expect. apply Rmult_le_pos; [exact (Rlt_le_incl _ _ hg) |].
    refine (Rle_trans _ _ _ _ (disc_expect_ge_start t γ hγ0 hγ1 σ s _ _)).
    - destruct (dec_paths x s); linarith.
    - intros y. destruct (dec_paths x y); linarith.
  Qed.

  Lemma occupancy_sum `{lem : ExcludedMiddle} `{ua : Univalence} : fsum (occupancy σ ρ) = fsum ρ.
  Proof.
    pose proof (Rlt_minus_pos _ _ hγ1) as hg.
    pose proof (occupancy_expect (fun _ => 1)) as e. cbv beta in e.
    assert (e1 : fsum (fun s => ρ s * D s (fun _ => 1)) = / (1 - γ) * fsum ρ).
    { rewrite fsum_mult_l. apply fsum_ext. intros s. rewrite disc_expect_const. cring_paths. }
    rewrite e1 in e.
    assert (e2 : fsum (fun x => 1 * occupancy σ ρ x) = fsum (occupancy σ ρ))
      by (apply fsum_ext; intros; cring_paths).
    rewrite e2 in e.
    transitivity ((1 - γ) * (/ (1 - γ) * fsum (occupancy σ ρ))).
    - cfield_paths. repeat split; positivity.
    - rewrite <- e. cfield_paths. repeat split; positivity.
  Qed.

End Occupancy.

(** * 2. Examples *)

Section Examples.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : DecRule (A := A)).

  (** From the start weights 0 nothing is occupied. *)
  Example occupancy_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : occupancy t γ hγ0 hγ1 σ (fun _ => 0) x = 0.
  Proof.
    unfold occupancy. refine (fsum_ext _ (fun _ => 0) (fun s => _) @ fsum_zero). cring_paths.
  Qed.

  (** Against any [d'], the mismatch coefficient of [0] is 0. *)
  Example mismatch_coeff_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (d' : X -> R) : mismatch_coeff (fun _ => 0) d' = 0.
  Proof.
    unfold mismatch_coeff. refine (fmax_ext _ (fun _ => 0) (fun x => _) @ fmax_zero).
    cring_paths.
  Qed.

End Examples.
