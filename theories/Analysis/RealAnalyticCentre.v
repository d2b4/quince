(** Diamonds about any centre, and expansions scaled. The diamond
    [Σ_i |y_i - p_i| < ρ] holds every segment between its points
    ([sum_fin_abs_segment_le]); an expansion times a constant is an expansion
    ([expansion_at_scal]); and the sum of a family bounded at [r] and centred at [c] is
    real analytic at each point of its diamond ([real_analytic_at_of_sum]), by
    [expansion_at_recentre] after translating [c] to [0].

    Original, for the local solutions of the Cauchy–Kowalevski theorem
    (docs/hints/28-pde.md, sub-node (h2c3a)); no numbered result is followed.

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Truncations.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import RealAnalytic.
Local Open Scope hierarchy_scope.

(** Along the segment from [y] to [z], the distance [Σ_i |· - p_i|] is at most the larger
    of its values at the ends. *)
Lemma sum_fin_abs_segment_le `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (p y z : Fin n -> R) (t : R) (h0 : 0 ≤ t) (h1 : t ≤ 1)
  : sum_fin n (fun i => Rabs ((y i + t * (z i - y i)) - p i))
    ≤ Rmax (sum_fin n (fun i => Rabs (y i - p i))) (sum_fin n (fun i => Rabs (z i - p i))).
Proof.
  pose proof (sum_fin_abs_plus_le n (fun i => (1 - t) * (y i - p i)) (fun i => t * (z i - p i)))
    as e1.
  pose proof (sum_fin_abs_scal_le n (1 - t) (fun i => y i - p i)) as e2.
  pose proof (sum_fin_abs_scal_le n t (fun i => z i - p i)) as e3.
  cbn beta in e1, e2, e3.
  assert (e : (fun i => Rabs ((1 - t) * (y i - p i) + t * (z i - p i)))
              = (fun i => Rabs ((y i + t * (z i - y i)) - p i)))
    by (apply path_forall; intro i; apply ap; cring_paths).
  rewrite e in e1. clear e.
  rewrite (Rabs_right (1 - t) ltac:(linarith)) in e2. rewrite (Rabs_right t h0) in e3.
  set (A := sum_fin n (fun i => Rabs (y i - p i))) in *.
  set (B := sum_fin n (fun i => Rabs (z i - p i))) in *.
  pose proof (Rmax_l A B) as mA. pose proof (Rmax_r A B) as mB.
  pose proof (Rmult_le_compat_l (1 - t) _ _ ltac:(linarith) mA) as fA.
  pose proof (Rmult_le_compat_l t _ _ h0 mB) as fB.
  assert (em : (1 - t) * Rmax A B + t * Rmax A B = Rmax A B) by cring_paths.
  linarith.
Qed.

(** An expansion scaled by [c]. *)
Lemma expansion_at_scal `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (f : (Fin n -> R) -> R) (p : Fin n -> R) (a : (Fin n -> nat) -> R) (r c : R)
  (e : expansion_at f p a r)
  : expansion_at (fun x => c * f x) p (fun α => c * a α) r.
Proof.
  destruct e as [[hr hb] he].
  refine (hr, _, fun h hh => mps_sum_scal c a h _ (he h hh)).
  strip_truncations. destruct hb as [M hM]. apply tr. exists (Rabs c * M). intro α.
  rewrite Rabs_mult, <- Rmult_assoc.
  exact (Rmult_le_compat_l _ _ _ (Rabs_pos c) (hM α)).
Qed.

(** The sum of a family bounded at [r], centred at [c], is real analytic at each point of
    its diamond. *)
Lemma real_analytic_at_of_sum `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (a : (Fin n -> nat) -> R) (r M : R) (hr : 0 < r)
  (hM : forall α, Rabs (a α) * pow r (mdeg α) ≤ M) (F : (Fin n -> R) -> R) (c : Fin n -> R)
  (hF : forall y, sum_fin n (fun i => Rabs (y i - c i)) < r -> mps_sum a (fun i => y i - c i) (F y))
  (q : Fin n -> R) (hq : sum_fin n (fun i => Rabs (q i - c i)) < r)
  : real_analytic_at F q.
Proof.
  assert (hg : forall z, sum_fin n (fun i => Rabs (z i)) < r
                         -> mps_sum a z (F (fun i => z i + c i))).
  { intros z hz.
    assert (e : (fun i => (z i + c i) - c i) = z) by (apply path_forall; intro i; cring_paths).
    assert (e' : (fun i => Rabs ((z i + c i) - c i)) = (fun i => Rabs (z i)))
      by (apply path_forall; intro i; apply ap; cring_paths).
    pose proof (hF (fun i => z i + c i)) as h. cbn beta in h. rewrite e', e in h.
    exact (h hz). }
  destruct (expansion_at_recentre a r M hr hM _ hg (fun i => q i - c i) hq) as [b [s [[hs hb] he]]].
  apply tr. exists b, s. refine (hs, hb, fun h hh => _).
  assert (e : (fun i => (q i - c i + h i) + c i) = (fun i => q i + h i))
    by (apply path_forall; intro i; cring_paths).
  pose proof (he h hh) as h1. cbn beta in h1. rewrite e in h1. exact h1.
Qed.
