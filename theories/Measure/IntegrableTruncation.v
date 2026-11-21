(** Bounded truncations of an integrable function. For an integrable
    [f], its truncation [fₙ = f 1_{|f| ≤ n}] at level [n] is measurable
    and bounded by [n] and by [|f|]. When every set has finite measure
    it is in [L²], and [fₙ] converges to [f] in [L¹] by dominated
    convergence, since at each point it equals [f] from some level on;
    so the truncations are Cauchy in [L¹].

    Re-proved from FormalML ProbTheory/ConditionalExpectation
    ([IsLp_min_const_nat] and the truncations behind
    [NonNegCondexp]; the module names no author; IBM's FormalML
    project).
    Changes: the truncation [f 1_{|f| ≤ n}] of a real-valued integrable
    function rather than [min f n] of a non-negative one, converging in
    [L¹] by dominated rather than monotone convergence.

    Contents:
    1. The truncations
    2. Convergence in [L¹]

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/ConditionalExpectation
    (`IsLp_min_const_nat`, lines 4607-4626 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 9121 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist
  Archimedean.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear LpIntegrable L2Inner IndicatorReal DominatedConvergence
  IntegrableSets CondExpSets.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Truncation.

  (** * 1. The truncations *)

  Definition trunc_set `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (f : X -> R)
      (n : nat) : X -> HProp := preimage (fun x => Rabs (f x)) (ray_le (INR n)).

  Example trunc_set_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (f : X -> R)
      (n : nat) (x : X) : trunc_set f n x = Build_HProp (Rabs (f x) ≤ INR n) := idpath.

  Lemma measurable_trunc_set `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (f : X -> R) `{IsIntegrable0 : !IsIntegrable mu f}
      (n : nat) : is_measurable (trunc_set f n).
  Proof.
    exact (measurable_real_le (fun x => Rabs (f x)) (INR n)).
  Qed.

  Definition trunc `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (f : X -> R) (n : nat) (x : X) : R := f x * rind (trunc_set f n) x.

  Example trunc_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (f : X -> R)
      (n : nat) (x : X) : trunc f n x = f x * rind (trunc_set f n) x := idpath.

  Global Instance measurable_trunc `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (f : X -> R) `{IsIntegrable0 : !IsIntegrable mu f}
      (n : nat) : IsMeasurableMap (trunc f n).
  Proof.
    pose proof (measurable_rind _ (measurable_trunc_set mu f n)). unfold trunc. exact _.
  Qed.

  Lemma trunc_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (f : X -> R) (n : nat) (x : X) : Rabs (trunc f n x) ≤ INR n.
  Proof.
    unfold trunc. rewrite Rabs_mult, (Rabs_pos_eq _ (rind_nonneg _ x)).
    destruct (LEM (trunc_set f n x) _) as [a | b].
    - rewrite (rind_in _ x a). assert (e : Rabs (f x) * 1 = Rabs (f x)) by cring_paths. rewrite e. exact a.
    - rewrite (rind_out _ x b). assert (e : Rabs (f x) * 0 = 0) by cring_paths. rewrite e.
      exact (INR_nonneg n).
  Qed.

  Lemma trunc_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (f : X -> R) (n : nat) (x : X) : Rabs (trunc f n x) ≤ Rabs (f x).
  Proof. exact (abs_mult_rind_le (f x) _ x). Qed.

  Global Instance integrable_trunc `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (f : X -> R) `{IsIntegrable0 : !IsIntegrable mu f}
      (n : nat) : IsIntegrable mu (trunc f n).
  Proof.
    exact (integrable_mult_rind mu f _ (measurable_trunc_set mu f n)).
  Qed.

  Lemma islp_trunc `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (f : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu f}
      (hfin : forall U, mu U <> infty) (n : nat) : IsLp mu 2 (trunc f n).
  Proof.
    pose proof (measurable_rind _ (measurable_trunc_set mu f n)).
    pose proof (integrable_square_l2 mu (fun _ : X => INR n) (IsLp0 := islp_const mu hfin (INR n))).
    apply islp_two_of_square; [exact _ |].
    refine (integrable_dominated mu _ (fun _ => INR n * INR n) _). intros x.
    rewrite (Rabs_pos_eq (INR n * INR n) (Rmult_le_pos _ _ (INR_nonneg n) (INR_nonneg n))), Rabs_mult.
    exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rabs_pos _) (trunc_bound f n x))
             (Rmult_le_compat_r _ _ _ (INR_nonneg n) (trunc_bound f n x))).
  Qed.

  (** * 2. Convergence in [L¹] *)

  Theorem trunc_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (f : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu f}
      : Un_cv (fun n => integral mu (fun x => Rabs (trunc f n x - f x))) 0.
  Proof.
    assert (ev : forall x n, Rabs (f x) ≤ INR n -> (trunc f) n x = f x).
    { intros x n l. unfold trunc. rewrite (rind_in _ x l). cring_paths. }
    assert (cv : forall x, Un_cv (fun n => Rabs (trunc f n x - f x)) 0).
    { intros x eps he. pose proof (archimedes (Rabs (f x))) as a. strip_truncations.
      destruct a as [N hN]. refine (tr (N; fun n hn => _)).
      rewrite (ev x n (Rle_trans _ _ _ (Rlt_le_incl _ _ hN) (INR_le _ _ hn))), Rplus_opp_r, Rabs_R0.
      unfold Rdist. rewrite Rplus_opp_r, Rabs_R0. exact he. }
    assert (hb : forall n x, Rabs (Rabs (trunc f n x - f x)) ≤ Rabs (f x)).
    { intros n x. rewrite Rabs_Rabsolu. unfold trunc.
      assert (e : f x * rind (trunc_set f n) x - f x = - (f x * (1 - rind (trunc_set f n) x))) by cring_paths.
      rewrite e, Rabs_Ropp, Rabs_mult. destruct (LEM (trunc_set f n x) _) as [a | b].
      - rewrite (rind_in _ x a), Rplus_opp_r, Rabs_R0.
        assert (e1 : Rabs (f x) * 0 = 0) by cring_paths. rewrite e1. exact (Rabs_pos _).
      - rewrite (rind_out _ x b). assert (e1 : (1 : R) - 0 = 1) by cring_paths. rewrite e1, Rabs_R1.
        assert (e2 : Rabs (f x) * 1 = Rabs (f x)) by cring_paths. rewrite e2. exact (Rle_refl _). }
    pose proof (integrable_abs mu f).
    assert (mu1 : forall n, IsMeasurableMap (fun x => Rabs (trunc f n x - f x))) by (intros n; exact _).
    pose proof (dominated_convergence mu (fun n x => Rabs (trunc f n x - f x)) mu1 (fun _ => 0) cv
                  (fun x => Rabs (f x)) hb) as d.
    rewrite (integral_zero mu) in d. exact d.
  Qed.

  Theorem trunc_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (f : X -> R)
      `{IsIntegrable0 : !IsIntegrable mu f} (eps : R) (he : 0 < eps)
    : merely {N : nat & forall m n, (N <= m)%nat -> (N <= n)%nat
                        -> integral mu (fun x => Rabs (trunc f m x - (trunc f) n x)) < eps}.
  Proof.
    assert (h2 : 0 < eps / 2) by (apply Rhalf_pos; exact he).
    pose proof (trunc_cv mu f _ h2) as t. strip_truncations. destruct t as [N hN].
    refine (tr (N; fun m n hm hn => _)).
    pose proof (hN m hm) as a. pose proof (hN n hn) as b. unfold Rdist in a, b.
    assert (le : integral mu (fun x => Rabs (trunc f m x - (trunc f) n x))
                 ≤ integral mu (fun x => Rabs (trunc f m x - f x) + Rabs (trunc f n x - f x))).
    { apply integral_mono; [exact _ | exact _ | exact _ |]. intros x.
      rewrite (Rabs_minus_sym (trunc f n x)).
      assert (e : trunc f m x - (trunc f) n x = (trunc f m x - f x) + (f x - (trunc f) n x)) by cring_paths.
      rewrite e. exact (Rabs_triang _ _). }
    rewrite (integral_plus mu) in le; [| exact _ | exact _].
    pose proof (Rle_abs (integral mu (fun x => Rabs (trunc f m x - f x)) - 0)).
    pose proof (Rle_abs (integral mu (fun x => Rabs (trunc f n x - f x)) - 0)). linarith.
  Qed.

End Truncation.
