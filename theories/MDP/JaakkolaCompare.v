(** The clipped recursion of Jaakkola, Jordan and Singh's lemma 3 against
    the averaging recursion of [Analysis/AveragingLimit], pointwise. The
    run is [xₜ₊₁ = clip_{C₀} ((1 - αₜ) xₜ + γ ‖xₜ‖ βₜ)] with
    [0 ≤ βₜ ≤ αₜ ≤ 1] coordinatewise. If [‖xₘ₊ₖ‖ ≤ c] for every [m],
    then [|xₘ₊ₖ,ᵢ| ≤ fₘ,ᵢ] for the recursion [f₀ = c],
    [fₘ₊₁ = (1 - αₘ₊ₖ) fₘ + αₘ₊ₖ γ c], since clipping only shrinks
    each coordinate. When each [Σₜ αₜ,ᵢ] diverges, [fₘ,ᵢ] tends to
    [γ c], so for any [c' > γ c] the run's tail from some point on lies
    below [c'].
    This is the bound [|Xₙ₊₁(x)| ≤ (1 - αₙ(x)) |Xₙ(x)| + γ βₙ(x) C₁] and
    its limit in the proof of the lemma (Neural Computation 6(6), 1994;
    p. 15 of the authors' copy).

    Re-proved from FormalML (QLearn/jaakkola_vector,
    [lemma3_helper_vector_forall], [vecrvclip_le],
    [lemma3_vector_forall_eventually_almost] and the comparison inside
    [lemma3_vector_forall_eventually_alt_almost], lines 773-810 and
    1176-1432 read; the module names no author; IBM's FormalML project).
    Changes: pointwise, for one outcome, with the probability left to
    [MDP/JaakkolaTailProb]; coordinates [Fin n]; the limit of the
    bounding recursion read off [Analysis/AveragingLimit]'s
    [averaging_cv] rather than from its closed form; the eventual bound
    a tail from some [K] on rather than a bound on probabilities.

    Contents:
    1. Clipping shrinks each coordinate
    2. The bounding recursion
    3. The comparison and the eventual tail bound

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/jaakkola_vector
    (`lemma3_helper_vector_forall`, `vecrvclip_le`,
    `lemma3_vector_forall_eventually_almost`, the comparison inside
    `lemma3_vector_forall_eventually_alt_almost`, lines 773-810 and 1176-1432
    read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 7583 upstream
    lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs
  AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra ProductDivergent
  AveragingLimit HarmonicSeries.
From Quince.MDP Require Import TsitsiklisNorm TsitsiklisTheorem3Any JaakkolaClip.

Local Open Scope hierarchy_scope.

(** * 1. Clipping shrinks each coordinate *)

Lemma clip_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (C : R) (v : Fin n -> R) (i : Fin n) : Rabs (clip n C v i) ≤ Rabs (v i).
Proof.
  unfold clip. rewrite Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ (clip_factor_pos n C v))).
  pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos (v i)) (clip_factor_le_one n C v)).
  rewrite Rmult_1_l in X. exact X.
Qed.

(** * 2. The bounding recursion *)

Section Compare.

  (** [f₀ = c], [fₘ₊₁ = (1 - αₘ₊ₖ) fₘ + αₘ₊ₖ γ c]. *)
  Fixpoint avg_bound
      (n : nat) (g : R) (alpha : nat -> Fin n -> R) (k : nat) (c : R) (m : nat) : Fin n -> R
    := match m with
       | 0%nat => fun _ => c
       | S m => fun i => (1 - alpha (m + k)%nat i) * (avg_bound n g alpha) k c m i + alpha (m + k)%nat i * (g * c)
       end.

  Lemma avg_bound_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (g : R) (alpha : nat -> Fin n -> R) (ha0 : forall t i, 0 ≤ alpha t i)
      (ha1 : forall t i, alpha t i ≤ 1)
      (k : nat) (c : R) (hd : forall i, cv_infty (sum_range (fun t => alpha t i))) (i : Fin n)
    : Un_cv (fun m => (avg_bound n g alpha) k c m i) (g * c).
  Proof.
    refine (averaging_cv (fun m => alpha (m + k)%nat i) (fun m => (avg_bound n g alpha) k c m i) (g * c) (fun m => idpath)
              (fun m => ha0 _ i) (fun m => ha1 _ i) _).
    exact (cv_infty_shift_r (fun t => alpha t i) k (hd i)).
  Qed.

  (** * 3. The comparison and the eventual tail bound *)

  Lemma avg_bound_compare `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (C0 g : R) (hg : 0 ≤ g) (alpha beta x : nat -> Fin n -> R)
      (ha0 : forall t i, 0 ≤ alpha t i) (ha1 : forall t i, alpha t i ≤ 1)
      (hb0 : forall t i, 0 ≤ beta t i) (hba : forall t i, beta t i ≤ alpha t i)
      (hrec : forall t i, x (S t) i = clip n C0 (fun j => (1 - alpha t j) * x t j + g * vmax_abs n (x t) * beta t j) i)
      (k : nat) (c : R) (hb : forall m, vmax_abs n (x (m + k)%nat) ≤ c) (m : nat) (i : Fin n)
    : Rabs (x (m + k)%nat i) ≤ (avg_bound n g alpha) k c m i.
  Proof.
    revert i. induction m as [| m IH]; intros i; [exact (Rle_trans _ _ _ (vmax_abs_ge n _ i) (hb 0%nat)) |].
    change (Rabs (x (S (m + k)) i) ≤ (1 - alpha (m + k)%nat i) * (avg_bound n g alpha) k c m i + alpha (m + k)%nat i * (g * c)).
    rewrite hrec. refine (Rle_trans _ _ _ (clip_abs_le _ _ _ i) _).
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
    pose proof (ha0 (m + k)%nat i) as h0. pose proof (ha1 (m + k)%nat i) as h1.
    pose proof (hb0 (m + k)%nat i) as h2. pose proof (vmax_abs_nonneg n (x (m + k)%nat)) as h3.
    rewrite Rabs_mult, (Rabs_pos_eq (1 - alpha (m + k)%nat i) (ltac:(linarith) : 0 ≤ 1 - alpha (m + k)%nat i)).
    rewrite (Rabs_pos_eq (g * _ * _) (Rmult_le_pos _ _ (Rmult_le_pos _ _ hg h3) h2)).
    pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ 1 - alpha (m + k)%nat i) (IH i)) as e1.
    pose proof (Rmult_le_compat_l _ _ _ hg (hb m)) as e2.
    pose proof (Rmult_le_compat_r _ _ _ h2 e2) as e3.
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hg (Rle_trans _ _ _ (vmax_abs_nonneg n _) (hb 0%nat)))
                  (hba (m + k)%nat i)) as e4.
    rewrite (Rmult_comm (alpha _ i)). linarith.
  Qed.

  Theorem tail_bound_eventually `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (C0 g : R) (hg : 0 ≤ g) (alpha beta x : nat -> Fin n -> R)
      (ha0 : forall t i, 0 ≤ alpha t i) (ha1 : forall t i, alpha t i ≤ 1)
      (hb0 : forall t i, 0 ≤ beta t i) (hba : forall t i, beta t i ≤ alpha t i)
      (hrec : forall t i, x (S t) i = clip n C0 (fun j => (1 - alpha t j) * x t j + g * vmax_abs n (x t) * beta t j) i)
      (k : nat) (c c' : R) (hc : g * c < c')
    (hb : forall m, vmax_abs n (x (m + k)%nat) ≤ c) (hd : forall i, cv_infty (sum_range (fun t => alpha t i)))
    : merely {K : nat & forall m, vmax_abs n (x (m + K)%nat) ≤ c'}.
  Proof.
    pose proof (vmax_abs_cv n (fun m i => (avg_bound n g alpha) k c m i - g * c)
                  (fun i => transport (Un_cv _) (Rplus_opp_r (g * c))
                              (CV_minus _ _ _ _ (avg_bound_cv n g alpha ha0 ha1 k c hd i) (Un_cv_const _)))) as h.
    refine (Trunc_functor _ _ (h (c' - g * c) (ltac:(linarith)))). intros [N hN].
    exists (N + k)%nat. intros m.
    pose proof (hN (m + N)%nat (leq_add_l _ _)) as d. unfold Rdist in d.
    pose proof (Rle_abs (vmax_abs n (fun i => (avg_bound n g alpha) k c (m + N)%nat i - g * c) - 0)).
    rewrite nat_add_assoc. refine (vmax_abs_le n _ c' _ _).
    { pose proof (Rmult_le_pos _ _ hg (Rle_trans _ _ _ (vmax_abs_nonneg n _) (hb 0%nat))). linarith. }
    intros i. refine (Rle_trans _ _ _ (avg_bound_compare n C0 g hg alpha beta x ha0 ha1 hb0 hba hrec k c hb _ i) _).
    pose proof (vmax_abs_ge n (fun i => (avg_bound n g alpha) k c (m + N)%nat i - g * c) i) as e. cbv beta in e.
    pose proof (Rle_abs (avg_bound n g alpha k c (m + N)%nat i - g * c)). linarith.
  Qed.
End Compare.

(** With every step size 1 the bounding recursion jumps to [γ c] at once. *)
Example avg_bound_one `{ua : Univalence}
    (g c : R) (k : nat) (i : Fin 1) : avg_bound 1 g (fun _ _ => 1) k c 1 i = g * c.
Proof. simpl. cring_paths. Qed.
