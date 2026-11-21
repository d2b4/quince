(** Two facts about the discounted expectation [D] of a decision rule,
    for any finite state space and discount [0 ≤ γ < 1]. Telescoping:
    [D(W - γ P W) = W] for every [W : X -> R], the Bellman residual of
    [W] for the zero reward. Square roots: the occupancy expectation
    [(1 - γ) D] satisfies Jensen's inequality for the square, so
    [D √f ≤ √(D f / (1 - γ))] for non-negative [f]. The discount [γ²]
    satisfies the same bounds as [γ], so both facts hold at it.

    Original, for the total-variance lemma (MDP/TotalVariance), on
    MDP/BellmanResidual's discounted and occupancy expectations; the
    route is docs/hints/15-mdp.md's, not taken from a source.

    Contents:
    1. The squared discount
    2. Telescoping
    3. Square roots

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanPolicy BellmanResidual.

Local Open Scope hierarchy_scope.

(** * 1. The squared discount *)

Lemma disc_sq_lt_1 `{lem : ExcludedMiddle} `{ua : Univalence}
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : γ * γ < 1.
Proof.
  pose proof (Rmult_le_compat_l γ γ 1 hγ0 (Rlt_le_incl _ _ hγ1)). linarith.
Qed.

Section Discounted.

  Context {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : DecRule (A := A)).

  Local Notation D := (disc_expect t γ hγ0 hγ1 σ).
  Local Notation occ := (occ_expect t γ hγ0 hγ1 σ).

  Lemma disc_expect_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) (f : X -> R) (hf : forall x, 0 ≤ f x) : 0 ≤ D s f.
  Proof.
    refine (transport (fun y => y ≤ _) _ (disc_expect_le _ _ _ _ _ s (fun _ => 0) f hf)).
    rewrite disc_expect_const. cring_paths.
  Qed.

  (** * 2. Telescoping *)

  (** [W - γ P W] discounts to [W]: the Bellman residual of [W] for the
      zero reward. *)
  Lemma disc_expect_telescope `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) (W : X -> R)
    : D s (fun x => W x - γ * pmf_expect (t x (σ x)) W) = W s.
  Proof.
    pose proof (bellman_residual t (fun _ _ _ => 0) γ hγ0 hγ1 σ s W) as e.
    pose proof (ltv_disc_expect t (fun _ _ _ => 0) γ hγ0 hγ1 σ s) as e0.
    assert (z : forall x, step_reward t (fun _ _ _ => 0) σ x = 0).
    { intros x. unfold step_reward. exact (pmf_expect_const _ 0). }
    rewrite (disc_expect_ext _ _ _ _ _ _ _ _ z), disc_expect_const in e0.
    assert (e1 : D s (fun x => bellman_op t (fun _ _ _ => 0) γ σ W x - W x)
                 = - D s (fun x => W x - γ * pmf_expect (t x (σ x)) W)).
    { refine (disc_expect_ext _ _ _ _ _ s _
                (fun x => (-1) * (W x - γ * pmf_expect (t x (σ x)) W)) _
              @ disc_expect_scal _ _ _ _ _ s (-1) _ @ _).
      - intros x. unfold bellman_op. rewrite z. cring_paths.
      - cring_paths. }
    rewrite e1, e0 in e. linarith.
  Qed.

  (** * 3. Square roots *)

  (** Jensen's inequality for the square under the occupancy measure. *)
  Lemma occ_expect_sq `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) (g : X -> R)
    : occ s g * occ s g ≤ occ s (fun x => g x * g x).
  Proof.
    set (m := occ s g).
    assert (hp : 0 < 1 - γ) by linarith.
    assert (h0 : 0 ≤ occ s (fun x => (g x - m) * (g x - m))).
    { rewrite <- (occ_expect_const t γ hγ0 hγ1 σ s 0). unfold occ_expect.
      apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ hp) |].
      apply disc_expect_le. intros x. exact (Rle_0_sqr _). }
    assert (e : occ s (fun x => (g x - m) * (g x - m))
                = occ s (fun x => g x * g x) - m * m).
    { unfold occ_expect.
      rewrite (disc_expect_ext _ _ _ _ _ s _
                 (fun x => (g x * g x - (2 * m) * g x) + m * m)) by (intros x; cring_paths).
      rewrite disc_expect_plus, disc_expect_minus, disc_expect_scal, disc_expect_const.
      unfold m, occ_expect. cfield_paths. repeat split; positivity. }
    rewrite e in h0. linarith.
  Qed.

  Lemma disc_expect_sqrt `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) (f : X -> R) (hf : forall x, 0 ≤ f x)
    : D s (fun x => sqrt (f x)) ≤ sqrt (D s f * / (1 - γ)).
  Proof.
    assert (hp : 0 < 1 - γ) by linarith.
    pose proof (occ_expect_sq s (fun x => sqrt (f x))) as h.
    unfold occ_expect in h. cbn beta in h.
    rewrite (disc_expect_ext _ _ _ _ _ s (fun x => sqrt (f x) * sqrt (f x)) f
               (fun x => sqrt_sqrt _ (hf x))) in h.
    refine (Rle_trans _ _ _ (Rle_abs _) (abs_le_sqrt _ _ _)).
    pose proof (Rinv_pos _ hp) as hi.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hi hi)) h) as h'.
    refine (transport (fun y => y ≤ _) _ (transport (fun y => _ ≤ y) _ h')).
    - cfield_paths. repeat split; positivity.
    - cfield_paths. repeat split; positivity.
  Qed.

End Discounted.
