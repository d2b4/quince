(** [H¹₀(0, 1)] is the closure of the smooth test functions in [H¹]. A
    smooth test function [φ] gives the point [(φ(0), [φ'])] of [H¹]
    ([h1_of_stest]), whose function is [φ] on [[0, 1]]
    ([h1_fun_of_stest]) and which lies in PDE/SobolevH10's [h1_zero]
    ([h1_zero_stest]). A class [g] with [⟨g, 1⟩ = 0] is within any
    [ε] of the derivative of a smooth test function
    ([h10_approx]): for [γ] near [g] and [η] of mean above [1/2]
    (PDE/WeakDerivativeSmooth), [γ − (⟨γ, 1⟩ / ⟨η, 1⟩) η] is such a
    derivative, and [|⟨γ, 1⟩| = |⟨γ − g, 1⟩| ≤ ‖γ − g‖]. As [h1_zero]
    is closed, a point is in [h1_zero] exactly when smooth test
    functions come within every [ε] of it ([h10_closure]). Example:
    the zero test function gives the point [0].

    Written here, following J. K. Hunter and B. Nachtergaele, *Applied
    Analysis*, chapter 10, Definition 10.23, p. 265 (page rendered and
    read): [H^k_0((0, 1))] is the closure of [C_c^∞((0, 1))] in
    [H^k((0, 1))]. The theorem is their definition for [k = 1], shown
    equal to PDE/SobolevH10's [H¹₀], the points whose function vanishes
    at [0] and [1], which the paragraph after the definition says
    follows from the Sobolev embedding theorem. The proof is not
    theirs.

    Contents:
    1. Smooth test functions in [H¹]
    2. Approximation of mean-zero classes
    3. The closure
    4. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import PositivityFunctions.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import InnerNorm.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.PDE Require Import IndefiniteIntegral.
From Quince.PDE Require Import SobolevH1.
From Quince.PDE Require Import SobolevH1Complete.
From Quince.PDE Require Import SobolevH10.
From Quince.PDE Require Import WeakDerivative.
From Quince.PDE Require Import SmoothTest.
From Quince.PDE Require Import WeakDerivativeSmooth.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section SobolevH10Closure.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).
  Local Notation N := (inner_norm (l2_qinner mu)).

  (** * 1. Smooth test functions in [H¹] *)

  (** [φ ↦ (φ(0), [φ'])]. *)
  Definition h1_of_stest `{lem : ExcludedMiddle} `{ua : Univalence}
      {phi dphi : R -> R} (t : IsSmoothTest phi dphi) : H1
    := (phi 0, stest_der_class t).

  Lemma h1_fun_of_stest `{lem : ExcludedMiddle} `{ua : Univalence}
      {phi dphi : R -> R} (t : IsSmoothTest phi dphi) (x : R) (l : 0 ≤ x) (u : x ≤ 1)
    : h1_fun (h1_of_stest t) x = phi x.
  Proof.
    unfold h1_fun, h1_of_stest, stest_der_class. cbn [fst snd].
    rewrite (lint_test _ x l u), (test_zero (istestfun_stest t)). cring_paths.
  Qed.

  Lemma h1_zero_stest `{lem : ExcludedMiddle} `{ua : Univalence}
      {phi dphi : R -> R} (t : IsSmoothTest phi dphi)
    : h1_zero (h1_of_stest t).
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    apply (snd (h1_zero_iff _ _)). refine (test_zero (istestfun_stest t), _).
    refine (inner_sym (l2_qinner mu) _ _ @ _). exact (inner_one_test _).
  Qed.

  (** * 2. Approximation of mean-zero classes *)

  (** A class of mean [0] is within any [ε] of the derivative of a
      smooth test function. *)
  Theorem h10_approx `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : Lp mu 2) (hg : l2_qinner mu g l2i_one = 0) (eps : R) (he : 0 < eps)
    : merely {phi : R -> R & {dphi : R -> R & {t : IsSmoothTest phi dphi
        & N (g - stest_der_class t) < eps}}}.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    pose proof smooth_test_mean_pos as e. strip_truncations.
    destruct e as [eta [deta [s hk]]].
    set (k := l2_qinner mu (stest_class s) l2i_one) in *.
    assert (kn : k <> 0) by (apply Rlt_neq; linarith).
    pose proof (inner_norm_nonneg (l2_qinner mu) (stest_class s)) as n0.
    set (M := N (stest_class s)) in *.
    assert (hr : 0 < eps / (1 + 2 * M)) by positivity.
    pose proof (smooth_test_dense g _ hr) as d. strip_truncations.
    destruct d as [gam [dgam [t dn]]].
    destruct (stest_mean_zero t s kn) as [phi [dphi [T eT]]].
    refine (tr (phi; (dphi; (T; _)))). rewrite eT.
    set (a := l2_qinner mu (stest_class t) l2i_one).
    set (rho := N (g - stest_class t)) in *.
    (* [|a| ≤ ρ], since [a = ⟨γ − g, 1⟩]. *)
    assert (ha : Rabs a ≤ rho).
    { pose proof (inner_abs_le_norm (l2_qinner mu) (stest_class t - g) l2i_one) as b.
      rewrite inner_norm_l2i_one, Rmult_1_r, (inner_plus_l (l2_qinner mu)),
        (inner_neg_l (l2_qinner mu)), hg in b.
      rewrite <- (minus_sym (l2_qinner mu)), (inner_norm_neg (l2_qinner mu)) in b.
      assert (z : a - 0 = a) by cring_paths. rewrite z in b. exact b. }
    pose proof (isleftmodule_l2 mu).
    set (c := a / k).
    (* [‖g − (γ − c η)‖ ≤ ‖g − γ‖ + |c| ‖η‖]. *)
    assert (e1 : stest_class t - (stest_class t - scalar c (stest_class s))
                 = scalar c (stest_class s)).
    { rewrite (group_inv_op (op := plus)), (group_inv_inv (op := plus)).
      exact (abgroup_op_inv_cancel _ _). }
    pose proof (inner_norm_triangle (l2_qinner mu) (g - stest_class t)
                  (stest_class t - (stest_class t - scalar c (stest_class s)))) as tr3.
    rewrite (minus_split (l2_qinner mu)), e1, (inner_norm_scalar (l2_qinner mu)) in tr3.
    change (N (g - (stest_class t - scalar c (stest_class s))) < eps).
    (* [|c| ≤ 2 ρ], since [k > 1/2]. *)
    assert (hk0 : 0 < k) by linarith.
    assert (ca : Rabs c * k = Rabs a).
    { refine (ap (fun z => Rabs c * z) (Rabs_right k (Rlt_le_incl _ _ hk0))^
                @ (Rabs_mult c k)^ @ ap Rabs _).
      unfold c. cfield_paths. exact kn. }
    assert (hc : Rabs c ≤ 2 * rho).
    { pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos c) (Rlt_le_incl _ _ hk)) as q. linarith. }
    pose proof (Rmult_le_compat_r _ _ _ n0 hc) as q.
    assert (W : 0 < 1 + 2 * M) by linarith.
    pose proof (Rmult_lt_compat_r _ _ _ W dn) as q2.
    assert (e3 : eps / (1 + 2 * M) * (1 + 2 * M) = eps) by (cfield_paths; apply Rlt_neq; exact W).
    assert (e4 : rho * (1 + 2 * M) = rho + 2 * rho * M) by cring_paths.
    change (N (g - (stest_class t - scalar c (stest_class s))) ≤ rho + Rabs c * M) in tr3.
    linarith.
  Qed.

  (** * 3. The closure *)

  (** Hunter and Nachtergaele's Definition 10.23 for [k = 1]: [p] is in
      [H¹₀] if and only if smooth test functions come within every [ε]
      of it. *)
  Theorem h10_closure `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1)
    : h1_zero p
      <-> (forall eps, 0 < eps -> merely {phi : R -> R & {dphi : R -> R
             & {t : IsSmoothTest phi dphi & inner_norm h1_inner (p - h1_of_stest t) < eps}}}).
  Proof.
    split.
    - destruct p as [c g]. intros z eps he.
      destruct (fst (h1_zero_iff c g) z) as [c0 hg].
      assert (he2 : 0 < eps / 2) by positivity.
      pose proof (h10_approx g hg _ he2) as d. strip_truncations.
      destruct d as [phi [dphi [t dn]]]. refine (tr (phi; (dphi; (t; _)))).
      assert (e : ((c, g) : H1) - h1_of_stest t = (0, g - stest_der_class t)).
      { change ((c + - phi 0, g - stest_der_class t) = (0, g - stest_der_class t)).
        rewrite c0, (test_zero (istestfun_stest t)). apply path_prod'; [cring_paths | reflexivity]. }
      rewrite e.
      pose proof (h1_norm_le (0, g - stest_der_class t)) as b. cbn [fst snd] in b.
      rewrite Rabs_R0 in b.
      assert (e2 : 2 * (eps / 2) = eps) by (cfield_paths; apply Rlt_neq; linarith).
      linarith.
    - intros a. destruct (LEM (h1_zero p) _) as [k | nk]; [exact k |].
      pose proof (fst (open_metric_iff (inner_dist h1_inner) (complement h1_zero))
                    closed_h1_zero p nk) as b.
      strip_truncations. destruct b as [r [hr b]].
      pose proof (a r hr) as d. strip_truncations. destruct d as [phi [dphi [t dn]]].
      destruct (b _ dn (h1_zero_stest t)).
  Qed.

End SobolevH10Closure.

(** * 4. Examples *)

Example h1_of_stest_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
  : fst (h1_of_stest issmoothtest_zero) = 0
  := idpath.
