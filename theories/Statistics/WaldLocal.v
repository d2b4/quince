(** Wald's local step: near a wrong parameter, the log-likelihood ratio
    has negative mean even after taking its supremum over a small ball.

    A model is a family of positive densities [p θ] over a measure [μ],
    each of integral [1], with a true parameter [θ₀]; [llr θ x =
    ln p(x, θ) - ln p(x, θ₀)] is the log-likelihood ratio ([llr]).
    [IsLocalSup θ ρ s] says that [s x] is the least upper bound of
    [llr θ' x] over [d(θ, θ') < ρ]; Wellner's condition (d), that these
    suprema are measurable, becomes the hypothesis that measurable
    [ψ n] with [IsLocalSup θ (1/(n+1)) (ψ n)] are given.

    When [p(x, ·)] is upper semicontinuous at [θ], the local suprema
    decrease to [llr θ x] as the balls shrink ([local_sup_cv]). If
    [llr θ' ≤ F] with [F] integrable under [p θ₀], dominated convergence
    carries the truncated means [∫ max(ln c, ψ n) p θ₀ dμ] to
    [∫ max(ln c, llr θ) p θ₀ dμ], which Statistics/Affinity makes
    negative for a suitable [c] when [θ ≠ θ₀] and the model is
    identifiable. The bound [|max(ln c, ψ n) p θ₀| ≤ |F p θ₀| +
    |ln c| p θ₀] makes each truncated supremum integrable
    ([truncated_sup_integrable]). So some ball around [θ] has a
    truncated local supremum of negative mean ([local_sup_negative]):
    Wald's local step, which the compact cover of
    Statistics/WaldConsistency makes uniform.

    Original, following Wellner, Statistics 581 handout "Revision of
    Section 4.4: Consistency of Maximum Likelihood Estimates"
    (2001-11-30): the proof of Theorem 2 (pp. 2–3), where
    [∫ ψ(x, θ, ρ) dP ↓ g(θ)] as [ρ ↓ 0], and Theorem 3 (p. 5), whose
    conditions (b)–(e) are this file's hypotheses. Wellner's [g(θ)] may
    be [-∞]; the truncation at [ln c] keeps every mean finite, and
    dominated convergence replaces his monotone convergence. Wellner's
    densities may vanish, where [log p] is [-∞]; here they are
    positive, so every log-likelihood ratio is real. His (d) is for
    sufficiently small [ρ] and for [sup p(x, θ')]; here it is for every
    radius [1/(n+1)] and for the supremum of [llr].

    Contents:
    1. Upper semicontinuity through [ln]
    2. Local suprema
    3. The local step
    4. Examples

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist
  MinMax Archimedean.
From Quince.Analysis Require Import Ln LnDerivative Continuity FunctionLimits Sequences
  LimitAlgebra.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integral Integrable IntegralLinear AlmostEverywhere DominatedConvergence.
From Quince.Statistics Require Import Affinity.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Upper semicontinuity through [ln] *)

(** Continuity of [ln] at [y > 0], one-sided: [ln (y + η) < ln y + ε]
    for some [η > 0]. *)
Lemma ln_shift_lt `{lem : ExcludedMiddle} `{ua : Univalence} (y eps : R) (hy : 0 < y) (he : 0 < eps)
  : merely {eta : R & prod (0 < eta) (ln (y + eta) < ln y + eps)}.
Proof.
  pose proof (continuity_ln y hy eps he) as k. unfold near in k. strip_truncations.
  destruct k as [d [dp hd]]. apply tr. exists (d / 2).
  assert (d2 : 0 < d / 2) by linarith. split; [exact d2 |].
  assert (nz : y + d / 2 <> y) by (intro e; linarith).
  assert (dd : Rdist (y + d / 2) y < d) by (apply Rdist_lt_of_bounds; linarith).
  exact (snd (Rdist_lt_bounds _ _ _ (hd _ nz dd))).
Qed.

Section WaldLocal.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) {Th : Type}
    (dTh : Th -> Th -> R) (p : Th -> X -> R) (th0 : Th) (hpos : forall th x, 0 < p th x).

  (** * 2. Local suprema *)

  (** The log-likelihood ratio [ln p(x, θ) - ln p(x, θ₀)]. *)
  Definition llr `{lem : ExcludedMiddle} `{ua : Univalence}
      (th : Th) (x : X) : R := ln (p th x) - ln (p th0 x).

  (** [s x] is the least upper bound of [llr θ' x] over [d(θ, θ') < ρ]. *)
  Definition IsLocalSup `{lem : ExcludedMiddle} `{ua : Univalence}
      (th : Th) (rho : R) (s : X -> R) : Type
    := prod (forall x th', dTh th th' < rho -> llr th' x ≤ s x)
            (forall x b, (forall th', dTh th th' < rho -> llr th' x ≤ b) -> s x ≤ b).

  Context (th : Th) (hself : dTh th th = 0)
    (husc : forall x eps, 0 < eps -> merely {delta : R & prod (0 < delta)
               (forall th', dTh th th' < delta -> p th' x < p th x + eps)})
    (psi : nat -> X -> R).

  (** As the balls shrink, the local suprema converge to [llr θ]. *)
  Lemma local_sup_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (hsup : forall n, IsLocalSup th (/ INR (S n)) (psi n))
      (x : X) : Un_cv (fun n => psi n x) (llr th x).
  Proof.
    intros eps he. assert (e2 : 0 < eps / 2) by linarith.
    pose proof (ln_shift_lt (p th x) (eps / 2) (hpos th x) e2) as k.
    strip_truncations. destruct k as [eta [ep hl]].
    pose proof (husc x eta ep) as k. strip_truncations. destruct k as [delta [dp hd]].
    pose proof (Rinv_INR_lt delta dp) as k. strip_truncations. destruct k as [N hN].
    apply tr. exists N. intros n hn. destruct (hsup n) as [ub lub].
    assert (lo : llr th x ≤ psi n x).
    { apply ub. rewrite hself. exact (Rinv_pos _ (INR_S_pos n)). }
    assert (up : psi n x ≤ llr th x + eps / 2).
    { apply lub. intros th' h'. pose proof (hd th' (Rlt_trans _ _ _ h' (hN n hn))) as w.
      pose proof (ln_le _ _ (hpos th' x) (Rlt_le_incl _ _ w)). unfold llr. linarith. }
    apply Rdist_lt_of_bounds; linarith.
  Qed.

  (** [|max(ln c, ψ n) p θ₀| ≤ |F p θ₀| + |ln c| p θ₀], as [ψ n ≤ F]. *)
  Lemma truncated_sup_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (hsup : forall n, IsLocalSup th (/ INR (S n)) (psi n))
      (c : R) (F : X -> R) (hF : forall x th', llr th' x ≤ F x)
    : forall n x, Rabs (Rmax (ln c) (psi n x) * p th0 x)
                  ≤ Rabs (F x * p th0 x) + Rabs (ln c) * p th0 x.
  Proof.
    intros n x. pose proof (hpos th0 x) as b.
    assert (pf : psi n x ≤ F x) by (apply (snd (hsup n)); intros th' _; apply hF).
    rewrite !Rabs_mult, (Rabs_pos_eq (p th0 x) (Rlt_le_incl _ _ b)).
    assert (m : Rabs (Rmax (ln c) (psi n x)) ≤ Rabs (F x) + Rabs (ln c)).
    { pose proof (Rle_abs (F x)). pose proof (Rle_abs (- ln c)) as z.
      rewrite Rabs_Ropp in z. pose proof (Rmax_l (ln c) (psi n x)).
      pose proof (Rabs_pos (F x)). pose proof (Rabs_pos (ln c)). pose proof (Rle_abs (ln c)).
      apply Rabs_le; [linarith | apply Rmax_lub; linarith]. }
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ b) m) as k.
    assert (e : (Rabs (F x) + Rabs (ln c)) * p th0 x
                = Rabs (F x) * p th0 x + Rabs (ln c) * p th0 x) by cring_paths.
    rewrite e in k. exact k.
  Qed.

  Lemma truncated_sup_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{hint : forall th, IsIntegrable mu (p th)}
      (hsup : forall n, IsLocalSup th (/ INR (S n)) (psi n))
      (c : R) (F : X -> R) (hF : forall x th', llr th' x ≤ F x)
    `{!IsIntegrable mu (fun x => F x * p th0 x)} `{hpsi : forall n, IsMeasurableMap (psi n)}
    (n : nat) : IsIntegrable mu (fun x => Rmax (ln c) (psi n x) * p th0 x).
  Proof.
    pose proof (@integrable_measurable _ _ _ _ mu (p th0) _) as m0.
    exact (integrable_dominated_seq mu (fun n x => Rmax (ln c) (psi n x) * p th0 x) _
             (fun x => Rabs (F x * p th0 x) + Rabs (ln c) * p th0 x)
             (truncated_sup_bound hsup c F hF) n).
  Qed.

  (** * 3. The local step *)

  Theorem local_sup_negative `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{hint : forall th, IsIntegrable mu (p th)}
      (htot : forall th, integral mu (p th) = 1)
      (hsup : forall n, IsLocalSup th (/ INR (S n)) (psi n))
    (hid : forall th', ae mu (fun x => p th' x = p th0 x) -> th' = th0) (hne : th <> th0)
    (F : X -> R) (hF : forall x th', llr th' x ≤ F x)
    `{!IsIntegrable mu (fun x => F x * p th0 x)}
    `{hpsi : forall n, IsMeasurableMap (psi n)}
    : merely {n : nat & {c : R & prod (0 < c)
        (integral mu (fun x => Rmax (ln c) (psi n x) * p th0 x) < 0)}}.
  Proof.
    destruct (truncated_gibbs_gap mu (p th) (p th0) (hpos th) (hpos th0) (htot th) (htot th0)
                (fun a => hne (hid th a))) as [c [cp neg]].
    pose proof (@integrable_measurable _ _ _ _ mu (p th0) _) as m0.
    assert (cv : forall x, Un_cv (fun n => Rmax (ln c) (psi n x) * p th0 x)
                                 (Rmax (ln c) (llr th x) * p th0 x)).
    { intro x. refine (CV_mult _ _ _ _ _ (Un_cv_const _)).
      intros eps he. pose proof (local_sup_cv hsup x eps he) as k. strip_truncations.
      destruct k as [N hN]. apply tr. exists N. intros n hn.
      exact (Rle_lt_trans _ _ _ (Rmax_dist _ _ _) (hN n hn)). }
    pose proof (truncated_sup_bound hsup c F hF) as dom.
    pose proof (dominated_convergence mu (fun n x => Rmax (ln c) (psi n x) * p th0 x) _
                  (fun x => Rmax (ln c) (llr th x) * p th0 x) cv
                  (fun x => Rabs (F x * p th0 x) + Rabs (ln c) * p th0 x) dom) as k.
    cbn beta in k. unfold llr in k.
    assert (ne : 0 < - integral mu (fun x => Rmax (ln c) (ln (p th x) - ln (p th0 x)) * p th0 x))
      by linarith.
    pose proof (k _ ne) as w. strip_truncations. destruct w as [N hN].
    apply tr. exists N, c. split; [exact cp |].
    pose proof (Rdist_lt_bounds _ _ _ (hN N (Nat.Core.leq_refl N))) as [_ u]. linarith.
  Qed.

End WaldLocal.

(** * 4. Examples *)

(** The log-likelihood ratio vanishes at the true parameter. *)
Example llr_self `{lem : ExcludedMiddle} `{ua : Univalence}
    {X Th : Type} (p : Th -> X -> R) (th0 : Th) (x : X) : llr p th0 th0 x = 0.
Proof. unfold llr. cring_paths. Qed.

(** In a model that does not depend on [θ], [0] is every local supremum. *)
Example local_sup_const `{lem : ExcludedMiddle} `{ua : Univalence}
    {X Th : Type} (dTh : Th -> Th -> R) (q : X -> R) (th0 th : Th)
  (rho : R) (hr : 0 < rho) (hself : dTh th th = 0)
  : IsLocalSup dTh (fun _ => q) th0 th rho (fun _ => 0).
Proof.
  assert (z : forall th' x, llr (fun _ => q) th0 th' x = 0) by (intros; unfold llr; cring_paths).
  split.
  - intros x th' _. rewrite z. exact (Rle_refl 0).
  - intros x b hb. rewrite <- (z th x). apply hb. rewrite hself. exact hr.
Qed.
