(** The Glivenko–Cantelli theorem: for pairwise independent identically
    distributed random variables [f k] with distribution function [F],
    off a null event the empirical distribution function [Fₙ]
    (Statistics/EmpiricalCDF) converges to [F] uniformly
    ([glivenko_cantelli]).

    For [0 < u < 1] the infimum [s] of [{y : u ≤ F(y)}] has
    [F(s-) ≤ u ≤ F(s)] (Probability/DistributionQuantile's
    [quantile_exists]). Take these points [s_j] at
    the levels [j/(m+1)], [1 ≤ j ≤ m]. If [|Fₙ - F|] and
    [|Fₙ(·-) - F(·-)|] are at most [D] at every [s_j], then
    [|Fₙ(t) - F(t)| ≤ 1/(m+1) + D] at every [t] ([grid_sandwich]): an
    induction over [j] compares [t] with [s_j], using only that [F] and
    [Fₙ] are nondecreasing, lie in [[0, 1]], and are below their left
    limits at any larger point. The strong law at the countably many
    [s_j], from both sides, gives the null event.

    Original, following Gentle, *Theory of Statistics* (the author's
    PDF ©2000–2025), Theorem 1.71 and its proof (printed pp. 136-138),
    whose points [x_{m,k} = φ(k/m)] include [k = m], where [φ(1)] is not
    defined when [F < 1] everywhere; here the levels stop below [1], and
    [Fₙ ≤ 1] covers the last interval.

    Contents:
    1. The sandwich between grid points
    2. A common index for finitely many limits
    3. The theorem

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel AlmostEverywhere.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence
  DistributionFunction DistributionQuantile NullEvents LebesgueExpectation.
From Quince.Statistics Require Import EmpiricalCDF.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The sandwich between grid points *)

Section Sandwich.

  (** [F], [L] a distribution function and its left limits, [G], [K]
      the same for the sample; [s j] the grid at the levels
      [j/(m+1)], [1 ≤ j ≤ m]; [D] the error at the grid. *)
  Context (F L G K : R -> R) (m : nat) (s : nat -> R) (D : R) (hF : forall a b, a ≤ b -> F a ≤ F b)
    (hFL : forall a b, a < b -> F a ≤ L b) (hF0 : forall a, 0 ≤ F a) (hF1 : forall a, F a ≤ 1)
    (hG : forall a b, a ≤ b -> G a ≤ G b) (hGK : forall a b, a < b -> G a ≤ K b)
    (hG0 : forall a, 0 ≤ G a) (hG1 : forall a, G a ≤ 1) (hD0 : 0 ≤ D).

  Local Notation e := (/ INR (S m)).

  Local Lemma level_succ `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) : INR (S k) * e = INR k * e + e.
  Proof. change ((1 + INR k) * e = INR k * e + e). cring_paths. Qed.

  Local Lemma level_top `{lem : ExcludedMiddle} `{ua : Univalence} : INR m * e + e = 1.
  Proof.
    pose proof (INR_S_pos m) as p. change (INR m * / (1 + INR m) + / (1 + INR m) = 1) .
    change (0 < 1 + INR m) in p. cfield_paths. exact (Rlt_neq _ p).
  Qed.

  (** Either [G t ≤ F t + e + D], or [F t] has reached the level [k]. *)
  Local Lemma sandwich_upper `{lem : ExcludedMiddle} `{ua : Univalence}
      (hs : forall j, (0 < j)%nat -> (j <= m)%nat
          -> prod (L (s j) ≤ INR j * / INR (S m)) (INR j * / INR (S m) ≤ F (s j)))
      (hD : forall j, (0 < j)%nat -> (j <= m)%nat
          -> prod (Rabs (G (s j) - F (s j)) ≤ D) (Rabs (K (s j) - L (s j)) ≤ D))
      (t : R) (k : nat) (hk : (k <= m)%nat)
    : (G t ≤ F t + e + D) + (INR k * e ≤ F t).
  Proof.
    induction k as [|k IH].
    - right. pose proof (hF0 t). assert (z : INR 0 * e = 0) by (change (0 * e = 0); cring_paths). rewrite z. assumption.
    - destruct (IH (leq_succ_l hk)) as [l | r]; [left; exact l |].
      destruct (hs (S k) (leq_succ (leq_zero_l _)) hk) as [sL sF].
      destruct (hD (S k) (leq_succ (leq_zero_l _)) hk) as [_ dK].
      pose proof (Rle_abs (K (s (S k)) - L (s (S k)))) as aK.
      rewrite level_succ in sL, sF.
      destruct (Rle_lt_dec (s (S k)) t) as [le | lt].
      + right. rewrite level_succ. exact (Rle_trans _ _ _ sF (hF _ _ le)).
      + left. pose proof (hGK _ _ lt). linarith.
  Qed.

  (** Either [F t ≤ G t + e + D], or [G t + D] has reached the level [k]. *)
  Local Lemma sandwich_lower `{lem : ExcludedMiddle} `{ua : Univalence}
      (hs : forall j, (0 < j)%nat -> (j <= m)%nat
          -> prod (L (s j) ≤ INR j * / INR (S m)) (INR j * / INR (S m) ≤ F (s j)))
      (hD : forall j, (0 < j)%nat -> (j <= m)%nat
          -> prod (Rabs (G (s j) - F (s j)) ≤ D) (Rabs (K (s j) - L (s j)) ≤ D))
      (t : R) (k : nat) (hk : (k <= m)%nat)
    : (F t ≤ G t + e + D) + (INR k * e ≤ G t + D).
  Proof.
    induction k as [|k IH].
    - right. pose proof (hG0 t). assert (z : INR 0 * e = 0) by (change (0 * e = 0); cring_paths). rewrite z. linarith.
    - destruct (IH (leq_succ_l hk)) as [l | r]; [left; exact l |].
      destruct (hs (S k) (leq_succ (leq_zero_l _)) hk) as [sL sF].
      destruct (hD (S k) (leq_succ (leq_zero_l _)) hk) as [dG _].
      pose proof (Rle_abs (- (G (s (S k)) - F (s (S k))))) as aG. rewrite Rabs_Ropp in aG.
      rewrite level_succ in sL, sF.
      destruct (Rle_lt_dec (s (S k)) t) as [le | lt].
      + right. rewrite level_succ. pose proof (hG _ _ le). linarith.
      + left. pose proof (hFL _ _ lt). linarith.
  Qed.

  (** [|G t - F t| ≤ 1/(m+1) + D] at every [t]. *)
  Theorem grid_sandwich `{lem : ExcludedMiddle} `{ua : Univalence}
      (hs : forall j, (0 < j)%nat -> (j <= m)%nat
          -> prod (L (s j) ≤ INR j * / INR (S m)) (INR j * / INR (S m) ≤ F (s j)))
      (hD : forall j, (0 < j)%nat -> (j <= m)%nat
          -> prod (Rabs (G (s j) - F (s j)) ≤ D) (Rabs (K (s j) - L (s j)) ≤ D))
      (t : R) : Rabs (G t - F t) ≤ e + D.
  Proof.
    pose proof level_top as top.
    pose proof (hF1 t). pose proof (hG1 t).
    apply Rabs_le.
    - destruct (sandwich_lower hs hD t m (leq_refl _)) as [l | r]; linarith.
    - destruct (sandwich_upper hs hD t m (leq_refl _)) as [l | r]; linarith.
  Qed.

End Sandwich.

(** * 2. A common index for finitely many limits *)

Lemma cv_common_index `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> nat -> R) (l : nat -> R) (K : nat)
  (h : forall j, (j < K)%nat -> Un_cv (a j) (l j)) (eps : R) (he : 0 < eps)
  : merely {M : nat & forall n, (M <= n)%nat -> forall j, (j < K)%nat -> Rabs (a j n - l j) < eps}.
Proof.
  induction K as [|K IH].
  - apply tr. exists 0%nat. intros n _ j hj. destruct (not_lt_zero_r _ hj).
  - pose proof (IH (fun j hj => h j (leq_succ_r hj))) as c1.
    pose proof (h K (leq_refl _) eps he) as c2. strip_truncations.
    destruct c1 as [M1 c1], c2 as [M2 c2].
    apply tr. exists (M1 + M2)%nat. intros n hn j hj.
    destruct (equiv_leq_lt_or_eq (leq_pred' hj)) as [lt | p].
    + exact (c1 n (leq_trans (leq_add_r M1 M2) hn) j lt).
    + destruct p^. exact (c2 n (leq_trans (leq_add_l M2 M1) hn)).
Qed.

(** * 3. The theorem *)

Section GlivenkoCantelli.

  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) (f : nat -> X -> R)
    (hlaw : forall k, law P (f k) = law P (f 0%nat)).

  Local Notation F := (distribution_function (law P (f 0%nat))).

  (** Off a null event, [sup_t |Fₙ(t) - F(t)| → 0]. *)
  Theorem glivenko_cantelli `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
    : ae (pmeasure P) (fun x => forall eps, 0 < eps
         -> merely {M : nat & forall n, (M <= n)%nat
              -> forall t, Rabs (ecdf f n t x - F t) ≤ eps}).
  Proof.
    pose proof (hm 0%nat) as m0.
    pose (Q := law P (f 0%nat)).
    (* The grid [q m j] at the levels [j/(m+1)], and its null events. *)
    pose (q := fun m j => (quantile_total Q (INR j * / INR (S m))).1).
    pose (cA := fun m j => ecdf_point P f hm hind hlaw (q m j)).
    pose (cB := fun m j => ecdf_left_point P f hm hind hlaw (q m j)).
    pose (U := fun m j => join (ae_null (cA m j)) (ae_null (cB m j))).
    assert (mU : forall m j, is_measurable (U m j)).
    { intros m j. exact (measurable_join _ _ (ae_measurable (cA m j)) (ae_measurable (cB m j))). }
    assert (mU' : forall m, is_measurable (sup (U m))).
    { intro m. exact (measurable_sup _ (mU m)). }
    refine (ae_pmeasure_intro P _ (sup (fun m => sup (U m))) (measurable_sup _ mU') _ _).
    { refine (null_sup P _ mU' _). intro m. refine (null_sup P _ (mU m) _). intro j.
      exact (null_join P _ _ (ae_measurable (cA m j)) (ae_measurable (cB m j))
               (ae_pmeasure_null P _ (cA m j)) (ae_pmeasure_null P _ (cB m j))). }
    intros x nx eps he.
    assert (he2 : 0 < eps / 2) by (apply Rmult_lt_0_compat; [exact he | exact (Rinv_pos _ Rlt_0_2)]).
    assert (h2 : eps / 2 + eps / 2 = eps) by (cfield_paths; exact (Rlt_neq _ Rlt_0_2)).
    pose proof (archimedes_inv _ he2) as am. strip_truncations. destruct am as [m am].
    assert (nA : forall j, ~ ae_null (cA m j) x) by (intros j a; exact (nx (tr (m; tr (j; tr (inl a)))))).
    assert (nB : forall j, ~ ae_null (cB m j) x) by (intros j b; exact (nx (tr (m; tr (j; tr (inr b)))))).
    pose proof (cv_common_index (fun j n => ecdf f n (q m j) x) (fun j => F (q m j)) (S m)
                  (fun j _ => ae_holds (cA m j) x (nA j)) _ he2) as c1.
    pose proof (cv_common_index (fun j n => ecdf_left f n (q m j) x)
                  (fun j => left_distribution Q (q m j)) (S m)
                  (fun j _ => ae_holds (cB m j) x (nB j)) _ he2) as c2.
    strip_truncations. destruct c1 as [M1 c1], c2 as [M2 c2].
    apply tr. exists (M1 + M2)%nat. intros n hn t.
    pose proof (leq_trans (leq_add_r M1 M2) hn) as n1.
    pose proof (leq_trans (leq_add_l M2 M1) hn) as n2.
    assert (hs : forall j, (0 < j)%nat -> (j <= m)%nat
                 -> prod (left_distribution Q (q m j) ≤ INR j * / INR (S m))
                         (INR j * / INR (S m) ≤ F (q m j))).
    { intros j h0 hj. apply ((quantile_total Q (INR j * / INR (S m))).2).
      - exact (Rmult_lt_0_compat _ _ (INR_pos j h0) (Rinv_pos _ (INR_S_pos m))).
      - pose proof (INR_le _ _ hj) as l. pose proof (INR_S_pos m) as p.
        assert (e : INR (S m) * / INR (S m) = 1) by (cfield_paths; exact (Rlt_neq _ p)).
        rewrite <- e. apply Rmult_lt_compat_r; [exact (Rinv_pos _ p) |].
        change (INR j < 1 + INR m). linarith. }
    assert (hD : forall j, (0 < j)%nat -> (j <= m)%nat
                 -> prod (Rabs (ecdf f n (q m j) x - F (q m j)) ≤ eps / 2)
                         (Rabs (ecdf_left f n (q m j) x - left_distribution Q (q m j)) ≤ eps / 2)).
    { intros j _ hj. exact (Rlt_le_incl _ _ (c1 n n1 j (leq_succ hj)),
                            Rlt_le_incl _ _ (c2 n n2 j (leq_succ hj))). }
    pose proof (grid_sandwich F (left_distribution Q) (fun t => ecdf f n t x)
                  (fun t => ecdf_left f n t x) m (q m) (eps / 2)
                  (distribution_mono Q) (distribution_le_left Q) (distribution_nonneg Q)
                  (distribution_le_one Q) (ecdf_mono f n x) (ecdf_le_left f n x)
                  (fun a => sample_freq_nonneg f n x _) (fun a => sample_freq_le_one f n x _)
                  (Rlt_le_incl _ _ he2) hs hD t) as g.
    cbn beta in g. linarith.
  Qed.

End GlivenkoCantelli.
