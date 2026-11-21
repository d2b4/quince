(** A non-symmetric Dirichlet problem on [(0, 1)]:
    [−(a u')' + (b u)' + c u = f], [u(0) = u(1) = 0], for [a], [b], [c]
    continuous on [[0, 1]] and [f ∈ L²(0, 1)]. Its form on [H¹₀] is
    [B(u, v) = ⟨a u', v'⟩ − ⟨b u, v'⟩ + ⟨c u, v⟩] ([elliptic_form]). It is
    bilinear ([isbilinear_elliptic_form]); bounded for the Dirichlet
    inner product [⟨u', v'⟩], with constant [A + B + C] when [|a| ≤ A],
    [|b| ≤ B], [|c| ≤ C] ([isboundedform_elliptic]); and coercive with
    constant [θ − B] when [a ≥ θ], [|b| ≤ B < θ] and [c ≥ 0]
    ([iscoercive_elliptic]), since [|⟨b u, u'⟩| ≤ B ‖u‖ ‖u'‖ ≤ B ‖u'‖²]
    by the Poincaré inequality. So for every [f] there is a [u ∈ H¹₀] with
    [B(u, v) = ⟨f, v⟩] for every [v ∈ H¹₀], by the Lax–Milgram theorem
    ([elliptic_weak_solution]), and only one ([elliptic_weak_unique]).
    Example: the form unfolds to its three terms.

    Written here, following J. K. Hunter, *Notes on Partial Differential
    Equations* (UC Davis, revised 2014-06-18), (4.19)–(4.20) and
    Definition 4.19, p. 102, and Theorems 4.20–4.22, pp. 103 and 105, in
    one dimension with [n = 1], [μ = 0] and [f ∈ L²]. Hunter's
    coefficients are in [L^∞(Ω)]; here they are continuous on [[0, 1]].
    His Theorem 4.21 gives [C₁ ‖u‖² ≤ B(u, u) + γ ‖u‖²_{L²}] and Theorem
    4.22 solves [Lu + μu = f] for [μ ≥ γ]; here the hypothesis [B < θ]
    and the Poincaré inequality [‖u‖ ≤ ‖u'‖] give coercivity with
    [γ = 0], so [μ = 0] is allowed. Pages rendered and read.

    Contents:
    1. The form
    2. Bounded and coercive
    3. Weak solutions
    4. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import ExtremeValue.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import Bilinear.
From Quince.Algebra Require Import Submodule.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import BilinearForm.
From Quince.Topology Require Import LaxMilgram.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.PDE Require Import SobolevH1.
From Quince.PDE Require Import SobolevH10.
From Quince.PDE Require Import Poincare.
From Quince.PDE Require Import DirichletWeak.
From Quince.PDE Require Import MultiplicationL2.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section DirichletElliptic.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).
  Local Notation N := (inner_norm (l2_qinner mu)).

  (** * 1. The form *)

  (** Hunter's (4.20) on [(0, 1)]: [∫ (a u' v' − b u v' + c u v)]. *)
  Definition elliptic_form `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b c : R -> R) (ha : continuous_on a 0 1) (hb : continuous_on b 0 1)
      (hc : continuous_on c 0 1) (u v : H10) : R
    := l2_qinner mu (mult_l2 a ha (h1_der u.1)) (h1_der v.1)
       - l2_qinner mu (mult_l2 b hb (h1_class u.1)) (h1_der v.1)
       + l2_qinner mu (mult_l2 c hc (h1_class u.1)) (h1_class v.1).

  Global Instance isbilinear_elliptic_form `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b c : R -> R) (ha : continuous_on a 0 1) (hb : continuous_on b 0 1)
      (hc : continuous_on c 0 1)
    : IsBilinear (R := R) (elliptic_form a b c ha hb hc).
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    split.
    - intros u v w. unfold elliptic_form.
      change (h1_der (u + v).1) with (h1_der u.1 + h1_der v.1).
      change (h1_class (u + v).1) with (h1_class (u.1 + v.1)).
      rewrite h1_class_plus, !mult_l2_plus, !(inner_plus_l (l2_qinner mu)). cring_paths.
    - intros r u w. unfold elliptic_form.
      change (h1_der (scalar r u).1) with (scalar r (h1_der u.1)).
      change (h1_class (scalar r u).1) with (h1_class (scalar r u.1)).
      rewrite h1_class_scalar, !mult_l2_scalar, !(inner_scalar_l (l2_qinner mu)).
      change (scalar r ?x) with (r * x). cring_paths.
    - intros u v w. unfold elliptic_form.
      change (h1_der (v + w).1) with (h1_der v.1 + h1_der w.1).
      change (h1_class (v + w).1) with (h1_class (v.1 + w.1)).
      rewrite h1_class_plus, !(inner_plus_r (l2_qinner mu)). cring_paths.
    - intros r u w. unfold elliptic_form.
      change (h1_der (scalar r w).1) with (scalar r (h1_der w.1)).
      change (h1_class (scalar r w).1) with (h1_class (scalar r w.1)).
      rewrite h1_class_scalar, !(inner_scalar_r (l2_qinner mu)).
      change (scalar r ?x) with (r * x). cring_paths.
  Qed.

  (** * 2. Bounded and coercive *)

  (** Hunter's (4.24), with [C₂ = A + B + C]. *)
  Theorem isboundedform_elliptic `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b c : R -> R) (ha : continuous_on a 0 1) (hb : continuous_on b 0 1)
      (hc : continuous_on c 0 1) (A B C : R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
      (ba : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (a x) ≤ A)
      (bb : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (b x) ≤ B)
      (bc : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (c x) ≤ C)
    : IsBoundedForm h10_dirichlet (elliptic_form a b c ha hb hc) (A + B + C).
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    split; [linarith |]. intros [p [z0 z1]] [q [w0 w1]].
    change (inner_norm h10_dirichlet (p; (z0, z1))) with (N (h1_der p)).
    change (inner_norm h10_dirichlet (q; (w0, w1))) with (N (h1_der q)).
    unfold elliptic_form. cbn [pr1].
    pose proof (poincare_interval p z0) as pp. pose proof (poincare_interval q w0) as pq.
    pose proof (inner_norm_nonneg (l2_qinner mu) (h1_class p)) as n1.
    pose proof (inner_norm_nonneg (l2_qinner mu) (h1_der p)) as n2.
    pose proof (inner_norm_nonneg (l2_qinner mu) (h1_class q)) as n3.
    pose proof (inner_norm_nonneg (l2_qinner mu) (h1_der q)) as n4.
    pose proof (mult_l2_inner_bound a ha A hA ba (h1_der p) (h1_der q)) as t1.
    pose proof (mult_l2_inner_bound b hb B hB bb (h1_class p) (h1_der q)) as t2.
    pose proof (mult_l2_inner_bound c hc C hC bc (h1_class p) (h1_class q)) as t3.
    assert (s2 : B * N (h1_class p) * N (h1_der q) ≤ B * N (h1_der p) * N (h1_der q))
      by exact (Rmult_le_compat_r _ _ _ n4 (Rmult_le_compat_l _ _ _ hB pp)).
    assert (s3 : C * N (h1_class p) * N (h1_class q) ≤ C * N (h1_der p) * N (h1_der q)).
    { refine (Rle_trans _ (C * N (h1_der p) * N (h1_class q)) _
                (Rmult_le_compat_r _ _ _ n3 (Rmult_le_compat_l _ _ _ hC pp)) _).
      exact (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hC n2) pq). }
    set (x1 := l2_qinner mu (mult_l2 a ha (h1_der p)) (h1_der q)) in *.
    set (x2 := l2_qinner mu (mult_l2 b hb (h1_class p)) (h1_der q)) in *.
    set (x3 := l2_qinner mu (mult_l2 c hc (h1_class p)) (h1_class q)) in *.
    refine (Rle_trans _ _ _ (Rabs_triang (x1 - x2) x3) _).
    pose proof (Rabs_triang x1 (- x2)) as t. rewrite Rabs_Ropp in t.
    linarith.
  Qed.

  (** Coercivity with constant [θ − B]: Hunter's (4.23) with [γ = 0]. *)
  Theorem iscoercive_elliptic `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b c : R -> R) (ha : continuous_on a 0 1) (hb : continuous_on b 0 1)
      (hc : continuous_on c 0 1) (th B : R) (hB : 0 ≤ B) (lt : B < th)
      (ga : forall x, 0 ≤ x -> x ≤ 1 -> th ≤ a x)
      (bb : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (b x) ≤ B)
      (gc : forall x, 0 ≤ x -> x ≤ 1 -> 0 ≤ c x)
    : IsCoercive h10_dirichlet (elliptic_form a b c ha hb hc) (th - B).
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    split; [linarith |]. intros [p [z0 z1]].
    change (h10_dirichlet (p; (z0, z1)) (p; (z0, z1))) with (l2_qinner mu (h1_der p) (h1_der p)).
    unfold elliptic_form. cbn [pr1].
    pose proof (poincare_interval p z0) as pp.
    pose proof (inner_norm_nonneg (l2_qinner mu) (h1_der p)) as n2.
    pose proof (mult_l2_ge a ha th ga (h1_der p)) as t1.
    pose proof (mult_l2_nonneg c hc gc (h1_class p)) as t3.
    pose proof (mult_l2_inner_bound b hb B hB bb (h1_class p) (h1_der p)) as t2.
    assert (s2 : B * N (h1_class p) * N (h1_der p) ≤ B * l2_qinner mu (h1_der p) (h1_der p)).
    { rewrite <- (inner_norm_square (l2_qinner mu)).
      assert (e : B * (N (h1_der p) * N (h1_der p)) = B * N (h1_der p) * N (h1_der p))
        by cring_paths.
      rewrite e. exact (Rmult_le_compat_r _ _ _ n2 (Rmult_le_compat_l _ _ _ hB pp)). }
    pose proof (Rle_abs (l2_qinner mu (mult_l2 b hb (h1_class p)) (h1_der p))) as r.
    linarith.
  Qed.

  (** * 3. Weak solutions *)

  Theorem elliptic_weak_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b c : R -> R) (ha : continuous_on a 0 1) (hb : continuous_on b 0 1)
      (hc : continuous_on c 0 1) (th B : R) (hB : 0 ≤ B) (lt : B < th)
      (ga : forall x, 0 ≤ x -> x ≤ 1 -> th ≤ a x)
      (bb : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (b x) ≤ B)
      (gc : forall x, 0 ≤ x -> x ≤ 1 -> 0 ≤ c x) (f : Lp mu 2) (u u' : H10)
      (h : forall v, elliptic_form a b c ha hb hc u v = dirichlet_functional f v)
      (h' : forall v, elliptic_form a b c ha hb hc u' v = dirichlet_functional f v)
    : u = u'.
  Proof.
    pose proof isinnerproduct_h10_dirichlet as hi.
    exact (lax_milgram_unique h10_dirichlet (elliptic_form a b c ha hb hc) (th - B)
             (iscoercive_elliptic a b c ha hb hc th B hB lt ga bb gc)
             (dirichlet_functional f) u u' h h').
  Qed.

  (** Hunter's Theorem 4.22 on [(0, 1)] with [μ = 0]. *)
  Theorem elliptic_weak_solution `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b c : R -> R) (ha : continuous_on a 0 1) (hb : continuous_on b 0 1)
      (hc : continuous_on c 0 1) (th B : R) (hB : 0 ≤ B) (lt : B < th)
      (ga : forall x, 0 ≤ x -> x ≤ 1 -> th ≤ a x)
      (bb : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (b x) ≤ B)
      (gc : forall x, 0 ≤ x -> x ≤ 1 -> 0 ≤ c x) (f : Lp mu 2)
    : {u : H10 & forall v, elliptic_form a b c ha hb hc u v = dirichlet_functional f v}.
  Proof.
    pose proof ishilbert_h10_dirichlet as hh.
    pose proof isinnerproduct_h10_dirichlet as hi.
    pose proof (Rlt_le_incl _ _ Rlt_0_1) as h01.
    assert (hp : IsHProp {u : H10 & forall v, elliptic_form a b c ha hb hc u v
                                            = dirichlet_functional f v}).
    { apply hprop_allpath. intros [u h] [u' h']. apply path_sigma_hprop.
      exact (elliptic_weak_unique a b c ha hb hc th B hB lt ga bb gc f u u' h h'). }
    refine (Trunc_rec _ (continuous_on_Rabs_bound a 0 1 h01 ha)). intros [A hA].
    refine (Trunc_rec _ (continuous_on_Rabs_bound c 0 1 h01 hc)). intros [C hC].
    pose proof (Rle_trans _ _ _ (Rabs_pos _) (hA 0 (Rle_refl _) h01)) as A0.
    pose proof (Rle_trans _ _ _ (Rabs_pos _) (hC 0 (Rle_refl _) h01)) as C0.
    exact (lax_milgram h10_dirichlet (elliptic_form a b c ha hb hc) (A + B + C)
             (isboundedform_elliptic a b c ha hb hc A B C A0 hB C0 hA bb hC) (th - B)
             (iscoercive_elliptic a b c ha hb hc th B hB lt ga bb gc)
             (dirichlet_functional f) (isbounded_dirichlet_functional f)).
  Qed.

End DirichletElliptic.

(** * 4. Examples *)

Example elliptic_form_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (a b c : R -> R) (ha : continuous_on a 0 1) (hb : continuous_on b 0 1)
    (hc : continuous_on c 0 1) (u v : H10)
  : elliptic_form a b c ha hb hc u v
    = l2_qinner (interval_measure 0 1) (mult_l2 a ha (h1_der u.1)) (h1_der v.1)
      - l2_qinner (interval_measure 0 1) (mult_l2 b hb (h1_class u.1)) (h1_der v.1)
      + l2_qinner (interval_measure 0 1) (mult_l2 c hc (h1_class u.1)) (h1_class v.1)
  := idpath.
