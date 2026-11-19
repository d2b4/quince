(** Simple functions are dense in [L∞]. SimpleDense's approximants
    [approx (of_real y) N] converge to [y] from below, but its
    dominated-convergence argument gives no rate. On a bounded range the
    convergence is uniform: with [δ = 1/(n₀+1)], the fractions [jδ] for
    [j < K] are grid points ([grid_point_index]), so past the largest of
    their indices the approximant of any [0 ≤ y < Kδ] is at least the
    largest [jδ ≤ y] ([approx_uniform]); the same holds for the signed
    [approx_real] with [|y| < Kδ] ([approx_real_uniform]). For [f] in
    [L∞], [|f| ≤ ‖f‖∞] almost everywhere, so taking [Kδ > ‖f‖∞] and
    [δ < ε] puts a difference of two simple functions within [ε] of [f]
    in [‖·‖∞] ([simple_dense_linf]).

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026), Exercise
    7A.17 (p. 200), at [p = ∞], read on the rendered page. Differences:
    [f] is real, not [F]-valued, and the approximant is a difference of
    two non-negative simple functions, as in SimpleDense; the bound is
    stated for every proof that the difference is in [L∞], which is a
    proposition.

    Contents:
    1. Uniform approximation on a bounded range
    2. Density in [L∞]

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import NatRound.
From Quince.Measure Require Import SigmaAlgebra Borel ExtendedReal ExtendedSeries Measure
  MeasurableExtended SimpleFunction RealGrid RealDense SimpleDense AlmostEverywhere
  EssentialSup LinfIntegrable.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Uniform approximation on a bounded range *)

Section Uniform.


  Lemma approx_mono (a : ennreal) (n m : nat) (q : (n <= m)%nat) : approx a n ≤ approx a m.
  Proof.
    induction q as [| m q IH].
    - exact (Rle_refl _).
    - exact (Rle_trans _ _ _ IH (approx_succ a m)).
  Qed.

  Lemma grid_bound (n0 K : nat)
    : {N : nat & forall j, (j < K)%nat -> (grid_index j 0 n0 <= N)%nat}.
  Proof.
    induction K as [| K [N hN]].
    - exists 0%nat. intros j q. elim (not_lt_zero_r _ q).
    - exists (N + grid_index K 0 n0)%nat. intros j q.
      destruct (leq_dichotomy (S j) K) as [r | r].
      + exact (leq_trans (hN j r) (leq_add_r _ _)).
      + assert (e : j = K) by exact (leq_antisym (leq_pred' q) (leq_pred' r)).
        destruct e. exact (leq_add_l _ _).
  Qed.

  Lemma approx_uniform (n0 K : nat)
    : {N : nat & forall y, 0 ≤ y -> y < INR K * / INR (S n0)
                 -> y - / INR (S n0) ≤ approx (of_real y) N}.
  Proof.
    destruct (grid_bound n0 K) as [N hN]. exists N. intros y hy hyK.
    pose (c := INR (S n0)).
    assert (hc : 0 < c) by exact (INR_S_pos n0).
    assert (hyc : 0 ≤ y * c) by exact (Rmult_le_pos _ _ hy (Rlt_le_incl _ _ hc)).
    pose (j := floor_nat (y * c)).
    pose proof (floor_nat_le (y * c) hyc) as hj1. change (INR j ≤ y * c) in hj1.
    assert (hj2 : y * c < 1 + INR j).
    { pose proof (floor_nat_lt (y * c)) as q. change (y * c < INR j + 1) in q. linarith. } change (y - / c ≤ approx (of_real y) N).
    change (y < INR K / c) in hyK.
    assert (hcc : c / c = 1) by exact (Rinv_INR_S_mult n0).
    assert (hci : 0 < / c) by exact (Rinv_pos _ hc).
    assert (hjK : (j < K)%nat).
    { apply INR_lt_inv. refine (Rle_lt_trans _ _ _ hj1 _).
      pose proof (Rmult_lt_compat_r _ _ _ hc hyK) as q.
      assert (e : INR K / c * c = INR K * (c / c)) by cring_paths. rewrite e, hcc in q.
      assert (e' : INR K * 1 = INR K) by cring_paths. rewrite e' in q. exact q. }
    pose (i := grid_index j 0 n0).
    assert (hl : grid_level i = INR j / c).
    { unfold grid_level, i. rewrite grid_point_index. unfold grid_point3.
      change ((MinMax.Rmax 0 ((INR j - 0) / c)) = INR j / c).
      assert (e : (INR j - 0) / c = INR j / c) by cring_paths.
      rewrite e. apply MinMax.Rmax_right.
      exact (Rmult_le_pos _ _ (INR_nonneg j) (Rlt_le_incl _ _ hci)). }
    assert (hjy : INR j / c ≤ y).
    { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hci) hj1) as q.
      assert (e : y * c * / c = y * (c / c)) by cring_paths. rewrite e, hcc in q.
      assert (e' : y * 1 = y) by cring_paths. rewrite e' in q. exact q. }
    assert (hyj : y - / c ≤ INR j / c).
    { pose proof (Rmult_lt_compat_r _ _ _ hci hj2) as q.
      assert (e : y * c * / c = y * (c / c)) by cring_paths. rewrite e, hcc in q.
      apply Rlt_le_incl. assert (e' : (1 + INR j) * / c = / c + INR j / c) by cring_paths.
      rewrite e' in q. linarith. }
    refine (Rle_trans _ _ _ hyj (Rle_trans _ _ _ _ (approx_mono _ _ _ (hN j hjK)))).
    rewrite <- hl. refine (Rle_trans _ _ _ _ (step_le_approx _ i)).
    rewrite (step_ge _ _ (of_real_le _ _ (transport (fun z => z ≤ y) hl^ hjy))).
    exact (Rle_refl _).
  Qed.

  Lemma approx_real_uniform (n0 K : nat)
    : {N : nat & forall y, Rabs y < INR K / INR (S n0)
                 -> Rabs (y - approx_real y N) ≤ / INR (S n0)}.
  Proof.
    destruct (approx_uniform n0 K) as [N hN]. exists N. intros y hy.
    destruct (Rle_lt_dec 0 y) as [p | p].
    - rewrite (approx_real_pos y p N). pose proof (approx_real_le y p N) as h0.
      rewrite (Rabs_pos_eq (y - approx (of_real y) N)) by linarith.
      pose proof (hN y p (transport (fun z => z < _) (Rabs_pos_eq y p) hy)). linarith.
    - pose proof (Rlt_le_incl _ _ p) as p'.
      assert (q : 0 ≤ - y) by linarith.
      rewrite (approx_real_neg y p' N).
      pose proof (hN (- y) q (transport (fun z => z < _) (Rabs_left1 y p') hy)) as h1.
      pose proof (approx_real_le (- y) q N) as h2.
      rewrite (Rabs_left1 (y - - approx (of_real (- y)) N)) by linarith. linarith.
  Qed.

End Uniform.

(** * 2. Density in [L∞] *)

Section DenseLinf.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}.

  (** Axler's Exercise 7A.17 at [p = ∞], for real [f]: a difference of
      two simple functions in [L∞] lies within [ε] of [f]. *)
  Theorem simple_dense_linf (f : X -> R) `{!IsLinf mu f} (eps : R) (he : 0 < eps)
    : merely {s : X -> R & {t : X -> R & (IsSimple s * IsSimple t * IsLinf mu s * IsLinf mu t
                * (forall h : IsLinf mu (fun x => f x - (s x - t x)),
                     linf_norm mu (fun x => f x - (s x - t x)) < eps))%type}}.
  Proof.
    pose (M := linf_norm mu f). pose proof (linf_ae mu f) as a.
    pose proof (linf_norm_nonneg mu f) as hM.
    pose proof (archimedes_inv eps he) as e1. strip_truncations. destruct e1 as [n0 hn0].
    pose (c := INR (S n0)). assert (hc : 0 < c) by exact (INR_S_pos n0).
    pose proof (archimedes (M * c)) as e2. strip_truncations. destruct e2 as [K hK].
    assert (hMK : M < INR K / c).
    { pose proof (Rmult_lt_compat_r _ _ _ (Rinv_pos _ hc) hK) as q.
      assert (e : M * c * / c = M * (c / c)) by cring_paths.
      rewrite e, (Rinv_INR_S_mult n0) in q.
      assert (e' : M * 1 = M) by cring_paths. rewrite e' in q. exact q. }
    destruct (approx_real_uniform n0 K) as [N hN].
    apply tr. exists (fun x => approx (of_real (f x)) N), (fun x => approx (of_real (- f x)) N).
    refine (_, _, _, _, _).
    - exact (islinf_of_bound mu _ M hM
        (ae_mono mu _ _ (fun x hx => Rle_trans _ _ _ (approx_of_real_abs (f x) N) hx) a)).
    - refine (islinf_of_bound mu _ M hM (ae_mono mu _ _ (fun x hx => _) a)).
      refine (Rle_trans _ _ _ (approx_of_real_abs (- f x) N) _). rewrite Rabs_Ropp. exact hx.
    - intro h.
      refine (Rle_lt_trans _ _ _ (linf_norm_le_of_ae mu _ (/ c) (Rlt_le_incl _ _ (Rinv_pos _ hc))
                (ae_mono mu _ _ (fun x hx => hN (f x) (Rle_lt_trans _ _ _ hx hMK)) a)) hn0).
  Qed.

End DenseLinf.

End Classical.
