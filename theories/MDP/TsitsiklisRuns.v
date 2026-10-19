(** The restarted runs of the noise in Tsitsiklis's theorem 1. Over
    [Fin n], the maximum norm [vmax_abs] is a maximum of absolute
    values by recursion on [n], measurable when its entries are; the
    inverse of a measurable map at least 1 is measurable, since
    [y ↦ 1/max(y, 1)] is continuous. The noise divided by an adapted
    scale [Gₜ ≥ 1], [ts_ww], keeps conditional expectation zero and has
    conditional second moment at most [K] when [b/Gₜ² ≤ K] for a bound
    [b] on that of the noise ([MDP/TsitsiklisNoise]); so, by lemma 1
    ([MDP/TsitsiklisLemma1]), its averaging run [ts_runs] from 0 tends
    to 0 almost surely, in every coordinate at once.

    Re-proved from FormalML QLearn/Tsitsiklis (the scaled noise [ww],
    the runs [WW] and their convergence inside [Tsitsiklis1]; lines
    3560-4000 read; the module names no author; IBM's FormalML project).
    Changes: coordinates [Fin n] in place of vectors of length [n + 1];
    the norm by recursion in place of [Rvector_max_abs]; [1/Gₜ]
    measurable through continuity rather than [rvinv]; the scale any
    adapted map at least 1, the bound [b] any map with [b/Gₜ² ≤ K].

    Contents:
    1. The maximum norm over [Fin n]
    2. The inverse of a map at least 1
    3. The restarted runs of the scaled noise
    4. The restarted runs from 0 converge almost surely

    Layer: MDP.
    Dependencies: TsitsiklisLemma1, TsitsiklisNoise, TsitsiklisConstants,
    TsitsiklisScale, DvoretzkyL2; Probability Filtration,
    LebesgueExpectation, ProbabilityMeasure; Measure CondExpVector,
    CondExpTower, CondExpPosFactor, CondExpPos, CondExpL2, L2Hilbert,
    LpSpace, LpIntegrable, Integrable, MeasurableExtended,
    AlmostEverywhere, MeasurableReal, Measure, ExtendedSeries,
    ExtendedReal, Borel, MeasurableMap, SigmaAlgebra; Topology Space,
    RealMetric; Analysis Sequences, Continuity, Pi, ProductDivergent;
    Numbers Linarith; Reals Axioms, Ring, Order, Inequalities,
    Archimedean, Abs, Dist, MinMax; Hierarchy Operations, Notations,
    Orders, OrderedRing, RangeSum; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Projective, Quotient, Spaces.Nat, Spaces.Finite.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Projective Colimits.Quotient
  Spaces.Nat.Core Spaces.Finite.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Archimedean Abs Dist MinMax.
From Quince.Topology Require Import Space RealMetric.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity Pi ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries Measure
  MeasurableReal AlmostEverywhere LpIntegrable LpSpace L2Hilbert CondExpL2 CondExpPos CondExpPosFactor
  CondExpTower CondExpVector MeasurableExtended Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 TsitsiklisScale TsitsiklisConstants TsitsiklisNoise
  TsitsiklisLemma1.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance open_R.

(** * 1. The maximum norm over [Fin n] *)

Fixpoint vmax_abs (n : nat) : (Fin n -> R) -> R
  := match n with
     | 0%nat => fun _ => 0
     | S n => fun v => Rmax (vmax_abs n (fun i => v (inl i))) (Rabs (v (inr tt)))
     end.

Lemma vmax_abs_nonneg (n : nat) (v : Fin n -> R) : 0 ≤ vmax_abs n v.
Proof.
  destruct n as [| n]; [exact (Rle_refl 0) |].
  exact (Rle_trans _ _ _ (Rabs_pos _) (Rmax_r _ _)).
Qed.

Lemma vmax_abs_ge (n : nat) (v : Fin n -> R) (i : Fin n) : Rabs (v i) ≤ vmax_abs n v.
Proof.
  induction n as [| n IH]; [destruct i |].
  destruct i as [i | []].
  - exact (Rle_trans _ _ _ (IH (fun j => v (inl j)) i) (Rmax_l _ _)).
  - exact (Rmax_r _ _).
Qed.

Lemma vmax_abs_le (n : nat) (v : Fin n -> R) (c : R) (hc : 0 ≤ c) (h : forall i, Rabs (v i) ≤ c)
  : vmax_abs n v ≤ c.
Proof.
  induction n as [| n IH]; [exact hc |].
  exact (Rmax_lub _ _ _ (IH (fun j => v (inl j)) (fun j => h (inl j))) (h (inr tt))).
Qed.

Example vmax_abs_two : vmax_abs 2 (fun i => match i with inl _ => 1 | inr _ => - (1 + 1) end) = 1 + 1.
Proof.
  change (Rmax (Rmax 0 (Rabs 1)) (Rabs (- (1 + 1))) = 1 + 1).
  rewrite Rabs_Ropp, (Rabs_pos_eq 1 (Rlt_le_incl _ _ Rlt_0_1)),
    (Rabs_pos_eq (1 + 1) (ltac:(linarith) : 0 ≤ 1 + 1)), (Rmax_right 0 1 (Rlt_le_incl _ _ Rlt_0_1)).
  exact (Rmax_right _ _ (ltac:(linarith) : 1 ≤ 1 + 1)).
Qed.

Section Measurable.
  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}.

  Lemma measurable_vmax_abs (n : nat) (v : Fin n -> X -> R) (hv : forall i, IsMeasurableMap (v i))
    : IsMeasurableMap (fun z => vmax_abs n (fun i => v i z)).
  Proof.
    induction n as [| n IH]; [exact (measurable_real_const 0) |].
    pose proof (IH (fun i => v (inl i)) (fun i => hv (inl i))).
    pose proof (hv (inr tt)).
    exact (measurable_real_max _ _ (IsMeasurableMap1 := measurable_real_abs _)).
  Qed.

  (** * 2. The inverse of a map at least 1 *)

  Lemma Rmax_one_dist (a b : R) : Rdist (Rmax a 1) (Rmax b 1) ≤ Rdist a b.
  Proof.
    unfold Rdist. pose proof (Rle_abs (a - b)) as p1. pose proof (Rle_abs (- (a - b))) as p2.
    rewrite Rabs_Ropp in p2.
    destruct (Rle_lt_dec a 1) as [ha | ha], (Rle_lt_dec b 1) as [hb | hb].
    all: try rewrite (Rmax_right _ _ ha); try rewrite (Rmax_left _ _ (Rlt_le_incl _ _ ha)).
    all: try rewrite (Rmax_right _ _ hb); try rewrite (Rmax_left _ _ (Rlt_le_incl _ _ hb)).
    all: apply Rabs_le; linarith.
  Qed.

  Lemma continuous_inv_max_one : IsContinuous (fun y => / Rmax y 1).
  Proof.
    apply iscontinuous_of_pt. intros x0. apply continuity_pt_of_full. intros eps heps.
    refine (tr (eps; (heps, fun x hx => _))).
    refine (Rle_lt_trans _ _ _ (inv_dist_le _ _ (Rmax_r _ _) (Rmax_r _ _)) _).
    exact (Rle_lt_trans _ _ _ (Rmax_one_dist _ _) hx).
  Qed.

  Lemma measurable_inv_ge_one (g : X -> R) `{!IsMeasurableMap g} (h : forall z, 1 ≤ g z)
    : IsMeasurableMap (fun z => / g z).
  Proof.
    refine (transport IsMeasurableMap (path_forall _ _ (fun z => ap (fun t => / t) (Rmax_left _ _ (h z)))) _).
    exact (measurable_real_continuous g _ (IsContinuous0 := continuous_inv_max_one)).
  Qed.
End Measurable.

(** * 3. The restarted runs of the scaled noise *)

Section Runs.
  Context {X : Type} {n : nat} (alpha w : nat -> Fin n -> X -> R) (G : nat -> X -> R).

  (** The noise divided by the scale. *)
  Definition ts_ww (t : nat) (i : Fin n) (z : X) : R := / G t z * w t i z.

  (** The averaging recursion of [ts_ww] restarted at [t₀]: [W i t t₀]. *)
  Fixpoint ts_runs (i : Fin n) (t t0 : nat) : X -> R
    := match t with
       | 0%nat => fun _ => 0
       | S t => fun z => (1 - alpha (t + t0)%nat i z) * ts_runs i t t0 z
                         + alpha (t + t0)%nat i z * ts_ww (t + t0)%nat i z
       end.
End Runs.

Example ts_runs_one {X : Type} (w : nat -> Fin 1 -> X -> R) (z : X)
  : ts_runs (fun _ _ _ => 1) w (fun _ _ => 1) (inr tt) 1 0 z = w 0%nat (inr tt) z.
Proof. change ((1 - 1) * 0 + 1 * (/ 1 * w 0%nat (inr tt) z) = w 0%nat (inr tt) z). field_paths.
  exact (Rlt_Req_neq' _ Rlt_0_1).
Qed.

(** * 4. The restarted runs from 0 converge almost surely *)

Section Converge.
  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context {n : nat} (alpha w : nat -> Fin n -> X -> R) (G : nat -> X -> R)
    `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
    (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
    (ma : forall i, IsAdapted F (fun t => alpha t i))
    (mG : IsAdapted F G) (hG1 : forall t z, 1 ≤ G t z)
    (ha0 : forall t i z, 0 ≤ alpha t i z) (ha1 : forall t i z, alpha t i z ≤ 1)
    (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
    (b : nat -> X -> R)
    (hv : forall t i, {g : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) g)
                           (ae (pmeasure P) (fun z => g z ≤ of_real (b t z)))})
    (K : nonneg_real) (hK : forall t z, / G t z * / G t z * b t z ≤ K.1)
    (ha : forall i, ae (pmeasure P) (fun z => cv_infty (sum_range (fun t => alpha t i z))))
    (C : R)
    (hC : forall i, ae (pmeasure P) (fun z => forall N, sum_range (fun t => alpha t i z * alpha t i z) N ≤ C)).

  Local Lemma inv_G_measurable (t : nat) : @IsMeasurableMap X R (F t) _ (fun z => / G t z).
  Proof. exact (measurable_inv_ge_one (H1 := F t) (G t) (IsMeasurableMap0 := mG t) (hG1 t)). Qed.

  Local Lemma inv_G_bound (t : nat) (z : X) : Rabs (/ G t z) ≤ 1.
  Proof.
    pose proof (Rlt_le_trans _ _ _ Rlt_0_1 (hG1 t z)) as p.
    rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rinv_pos _ p))).
    refine (Rle_rewrite_r _ (Rinv_le_contravar _ _ Rlt_0_1 (hG1 t z))). field_paths.
    exact (Rlt_Req_neq' _ Rlt_0_1).
  Qed.

  #[local] Instance islp_ww (t : nat) (i : Fin n) : IsLp (pmeasure P) 2 (ts_ww w G t i)
    := islp_factor (pmeasure P) (F t) (filtration_sub t) (fun z => / G t z) (inv_G_measurable t) 1
         (inv_G_bound t) (w t i).

  (** For each [i], the run from 0 tends to 0, by lemma 1. *)
  Theorem ts_runs_cv : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => ts_runs alpha w G i t 0 z) 0).
  Proof.
    refine (ae_forall_fin (pmeasure P) n _ _). intros i.
    refine (tsitsiklis_lemma1_averaging P F (fun t => ts_runs alpha w G i t 0) (fun t => ts_ww w G t i)
              (fun t => alpha t i) (measurable_real_const (H1 := F 0%nat) 0) _ (ma i)
              (fun t => ae_of_all _ _ (fun z => ha0 t i z)) (fun t => ae_of_all _ _ (fun z => ha1 t i z))
              _ K _ (ha i) C (hC i) _).
    - intros t. pose proof (inv_G_measurable t) as m.
      pose proof (measurable_filtration_le F t (S t) (leq_succ_r (leq_refl t)) _ m).
      exact (measurable_real_mult (H1 := F (S t)) _ _ (IsMeasurableMap1 := mw t i)).
    - intros t. exact (cond_exp_factor_zero (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (fun z => / G t z) (inv_G_measurable t) 1 (inv_G_bound t) (w t i) (hce t i)).
    - intros t. destruct (hv t i) as [g [hg hb]].
      assert (mw' : IsMeasurableMap (w t i)) by exact (fun V mV => filtration_sub (S t) _ (mw t i V mV)).
      exists (fun z => of_real (/ G t z * / G t z) * g z). split.
      + exact (cond_exp_pos_factor_sq (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                 (fun z => / G t z) (inv_G_measurable t) (w t i) g hg (IsMeasurableMap0 := mw')).
      + exact (cond_exp_pos_factor_sq_le (pmeasure P) (fun z => / G t z) g (b t) hb K (hK t)).
    - intros t z. change (ts_runs alpha w G i (S t) 0 z) with
        ((1 - alpha (t + 0)%nat i z) * ts_runs alpha w G i t 0 z + alpha (t + 0)%nat i z * ts_ww w G (t + 0)%nat i z).
      rewrite nat_add_zero_r. ring_paths.
  Qed.
End Converge.
