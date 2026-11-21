(** Uniqueness of weak derivatives in [L²(0, 1)], and the equivalence of
    the two descriptions of [H¹(0, 1)]. Test functions are dense: a class
    orthogonal to every test function is zero ([test_dense]), by the
    Weierstrass theorem, a polynomial corrected to vanish at [0] and [1]
    being a test function. Hence a class has at most one weak derivative
    ([weak_deriv_unique]); [u] has weak derivative [v] exactly when
    [u = h1_class (c, v)] for some [c] ([weak_deriv_iff]); and the maps
    [h1_class] and [PDE/SobolevH1Embedding]'s [h1_cmap] are injective
    ([h1_class_injective], [h1_cmap_injective]).

    Written here, following J. K. Hunter, Notes on Partial Differential
    Equations (UC Davis, revised 2014-06-18), Theorem 3.63, p. 80: for
    [f ∈ L¹_loc(a, b)], [f] is absolutely continuous on [[a, b]] if and
    only if [f] is weakly differentiable in [(a, b)] with [f' ∈ L¹(a, b)].
    [weak_deriv_iff] is the [L²] form of it on [(0, 1)], with
    "[f] agrees almost everywhere with [c + ∫₀ˣ g]" in place of absolute
    continuity: as a statement about functions Theorem 3.63 fails for
    the indicator of a point, which has weak derivative [0]. Test
    functions are those of [PDE/WeakDerivative].

    Contents:
    1. A bound by the supremum
    2. Test functions are dense
    3. Uniqueness of weak derivatives
    4. Injectivity of [h1_class] and [h1_cmap]
    5. Examples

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
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import Integral.
From Quince.Analysis Require Import IntegralLinear.
From Quince.Analysis Require Import Primitive.
From Quince.Analysis Require Import Sqrt.
From Quince.Analysis Require Import PolyFun.
From Quince.Analysis Require Import PolyFunDeriv.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.LinearAlgebra Require Import InnerProductNorm.
From Quince.Topology Require Import ContinuousMap.
From Quince.Topology Require Import CompactInterval.
From Quince.Topology Require Import InnerNorm.
From Quince.Functional Require Import ContinuousMaps.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import AlmostEverywhere.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Inner.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.Probability Require Import Weierstrass.
From Quince.PDE Require Import IndefiniteIntegral.
From Quince.PDE Require Import IndefiniteIntegralRiemann.
From Quince.PDE Require Import SobolevH1.
From Quince.PDE Require Import SobolevH1Embedding.
From Quince.PDE Require Import IntegrationByParts.
From Quince.PDE Require Import WeakDerivative.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section WeakDerivativeUnique.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).

  (** * 1. A bound by the supremum *)

  (** [‖[f]‖ ≤ K] when [|f| ≤ K] on [[0, 1]]. *)
  Lemma l2i_class_norm_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (hf : forall x, continuity_pt f x) (K : R) (hK : 0 ≤ K)
    (b : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ K)
    : inner_norm (l2_qinner mu) (l2i_class f hf) ≤ K.
  Proof.
    pose proof (Rlt_le_incl _ _ Rlt_0_1) as h01.
    unfold inner_norm, ip_norm. rewrite <- (sqrt_square K hK).
    refine (sqrt_le_mono _ _ (inner_self_nonneg (l2_qinner mu) _) _).
    assert (hff : forall x, continuity_pt (fun t => f t * f t) x)
      by (intros x; exact (continuity_pt_mult _ _ x (hf x) (hf x))).
    change (l2_inner mu f f ≤ K * K).
    rewrite (l2_interval_riemann 0 1 f f hf hf (cont_integrable _ hff 0 1 h01)).
    refine (Rle_trans _ _ _ (RiemannInt_le _ (fun _ => K * K) 0 1 _
              (cont_integrable _ (continuity_pt_const (K * K)) 0 1 h01)
              (fun y l u => sq_le_of_abs_le _ _ (b y l u))) _).
    rewrite RiemannInt_const. assert (e : K * K * (1 - 0) = K * K) by cring_paths.
    rewrite e. exact (Rle_refl _).
  Qed.

  (** * 2. Test functions are dense *)

  (** A continuous [f] vanishing at [0] and [1] is uniformly within [3 r]
      of a test function on [[0, 1]]: a polynomial within [r] of [f]
      (Weierstrass), minus the line through its values at [0] and [1]. *)
  Lemma test_approx `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (hf : forall x, continuity_pt f x) (f0 : f 0 = 0) (f1 : f 1 = 0)
    (r : R) (hr : 0 < r)
    : merely {phi : R -> R & {dphi : R -> R & (IsTestFun phi dphi
        * forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x - phi x) ≤ 3 * r)%type}}.
  Proof.
    pose proof (Rlt_le_incl _ _ Rlt_0_1) as h01.
    pose proof (weierstrass 0 1 Rlt_0_1 f (fun x _ _ => hf x) r hr) as ap.
    strip_truncations. destruct ap as [p [hp pb]].
    pose (phi := fun x => p x - p 0 * (1 - x) - p 1 * x).
    assert (hphi : IsPolyFun phi).
    { refine (polyfun_plus _ _ (polyfun_plus _ _ hp (polyfun_opp _ (polyfun_mult _ _
                (polyfun_const _) (polyfun_plus _ _ (polyfun_const 1) (polyfun_opp _ polyfun_id)))))
                (polyfun_opp _ (polyfun_mult _ _ (polyfun_const _) polyfun_id))). }
    assert (z0 : phi 0 = 0) by (unfold phi; cring_paths).
    assert (z1 : phi 1 = 0) by (unfold phi; cring_paths).
    refine (tr (phi; (polyfun_der hphi; (Build_IsTestFun (derivable_polyfun hphi)
              (continuity_pt_polyfun_der hphi) z0 z1, fun x l u => _)))).
    pose proof (pb 0 (Rle_refl _) h01) as q0. pose proof (pb 1 h01 (Rle_refl _)) as q1.
    assert (e0 : p 0 - f 0 = p 0) by (rewrite f0; cring_paths).
    assert (e1 : p 1 - f 1 = p 1) by (rewrite f1; cring_paths).
    rewrite e0 in q0. rewrite e1 in q1.
    assert (ex : f x - phi x = - (p x - f x) + (p 0 * (1 - x) + p 1 * x))
      by (unfold phi; cring_paths).
    rewrite ex. refine (Rle_trans _ _ _ (Rabs_triang _ _) _). rewrite Rabs_Ropp.
    pose proof (Rabs_triang (p 0 * (1 - x)) (p 1 * x)) as t2.
    assert (l' : 0 ≤ 1 - x) by linarith.
    rewrite !Rabs_mult, (Rabs_right (1 - x) l'), (Rabs_right x l) in t2.
    pose proof (pb x l u) as px.
    assert (a0 : Rabs (p 0) * (1 - x) ≤ Rabs (p 0) * 1)
      by (apply Rmult_le_compat_l; [exact (Rabs_pos _) | linarith]).
    assert (a1 : Rabs (p 1) * x ≤ Rabs (p 1) * 1)
      by (apply Rmult_le_compat_l; [exact (Rabs_pos _) | exact u]).
    rewrite Rmult_1_r in a0, a1. linarith.
  Qed.

  (** A class orthogonal to every test function is zero. *)
  Theorem test_dense `{lem : ExcludedMiddle} `{ua : Univalence} (w : Lp mu 2)
    (h0 : forall (phi dphi : R -> R) (t : IsTestFun phi dphi),
        l2_qinner mu w (test_class t) = 0)
    : w = 0.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    pose proof (inner_norm_nonneg (l2_qinner mu) w) as nw.
    set (N := inner_norm (l2_qinner mu) w) in *.
    (* [⟨w, ·⟩] vanishes on continuous functions zero off [(0, 1)], within any [eps]. *)
    assert (zc : forall u, l2_qinner mu w u = 0).
    { refine (l2i_dense_zero (l2_qinner mu w) _ nw (fun u v => _) (fun f hf fz => _)).
      { rewrite <- (inner_neg_r (l2_qinner mu)), <- (inner_plus_r (l2_qinner mu)).
        exact (inner_abs_le_norm _ _ _). }
      apply Rabs_eq_0. apply Rle_antisym; [ | exact (Rabs_pos _)].
      apply Rle_of_le_plus. intros eps he.
      assert (W1 : 0 < N + 1) by linarith.
      pose (r := eps / 3 / (N + 1)).
      assert (er : 3 * (N * r + r) = eps).
      { unfold r. cfield_paths. split; apply Rlt_neq; linarith. }
      assert (hr : 0 < r).
      { unfold r. refine (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ he (Rinv_pos _ _))
                            (Rinv_pos _ W1)).
        linarith. }
      pose proof (test_approx f hf (fz 0 (inl (Rle_refl _))) (fz 1 (inr (Rle_refl _))) r hr) as ap.
      strip_truncations. destruct ap as [phi [dphi [t bd]]].
      assert (hd : forall x, continuity_pt (fun t => f t - phi t) x)
        by (intros x; exact (continuity_pt_minus _ _ x (hf x) (continuity_pt_test t x))).
      assert (ed : l2i_class f hf - test_class t = l2i_class (fun t => f t - phi t) hd).
      { apply lp_class_eq. exact (ae_of_all mu _ (fun x => idpath)). }
      assert (ew : l2_qinner mu w (l2i_class f hf)
                   = l2_qinner mu w (l2i_class (fun t => f t - phi t) hd)).
      { rewrite <- ed, (inner_plus_r (l2_qinner mu)), (inner_neg_r (l2_qinner mu)), (h0 _ _ t).
        cring_paths. }
      rewrite ew. refine (Rle_trans _ _ _ (inner_abs_le_norm _ _ _) _).
      assert (r3 : 0 ≤ 3 * r) by linarith.
      pose proof (Rmult_le_compat_l _ _ _ nw (l2i_class_norm_le _ hd (3 * r) r3 bd)) as m.
      change (N * inner_norm (l2_qinner mu) (l2i_class (fun t => f t - phi t) hd) ≤ 0 + eps).
      linarith. }
    apply (inner_self_zero (l2_qinner mu)). exact (zc w).
  Qed.

  (** * 3. Uniqueness of weak derivatives *)

  Theorem weak_deriv_unique `{lem : ExcludedMiddle} `{ua : Univalence} (u v v' : Lp mu 2)
    (d : IsWeakDeriv u v) (d' : IsWeakDeriv u v')
    : v = v'.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    apply (group_eq_of_op_inv (op := plus)). apply test_dense. intros phi dphi t.
    rewrite (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)).
    pose proof (d phi dphi t) as a. pose proof (d' phi dphi t) as b.
    refine (_ @ ap (fun s => s - l2_qinner mu v' (test_class t)) (ap neg (a^ @ b)) @ _);
      cring_paths.
  Qed.

  (** [u] has weak derivative [v] exactly when [u = h1_class (c, v)] for
      some [c]: the two descriptions of [H¹(0, 1)] agree. *)
  Theorem weak_deriv_iff `{lem : ExcludedMiddle} `{ua : Univalence} (u v : Lp mu 2)
    : IsWeakDeriv u v <-> {c : R & u = h1_class (c, v)}.
  Proof.
    split.
    - intros d. exact (_; h1_of_weak_deriv u v d).
    - intros [c e]. exact (transport (fun u' => IsWeakDeriv u' v) e^ (weak_deriv_h1 c v)).
  Qed.

  (** * 4. Injectivity of [h1_class] and [h1_cmap] *)

  (** The constant of [(c, g)] is [⟨h1_class (c, g) − ∫₀ˣ g, 1⟩]. *)
  Lemma h1_const_inner `{lem : ExcludedMiddle} `{ua : Univalence} (p : H1)
    : fst p = l2_qinner mu (h1_class p - lint_l2 (snd p)) l2i_one.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip. pose proof (isleftmodule_l2 mu).
    unfold h1_class.
    rewrite (group_op_inv_cancel_r (op := plus)), (inner_scalar_l (l2_qinner mu)), l2i_one_inner.
    cring_paths.
  Qed.

  Theorem h1_class_injective `{lem : ExcludedMiddle} `{ua : Univalence} (p q : H1)
    (e : h1_class p = h1_class q)
    : p = q.
  Proof.
    destruct p as [c g], q as [c' g'].
    assert (eg : g = g').
    { refine (weak_deriv_unique (h1_class (c, g)) g g' (weak_deriv_h1 c g) _).
      exact (transport (fun u => IsWeakDeriv u g') e^ (weak_deriv_h1 c' g')). }
    refine (path_prod' _ eg).
    refine (h1_const_inner (c, g) @ _ @ (h1_const_inner (c', g'))^). cbn [snd].
    rewrite e, eg. reflexivity.
  Qed.

  Theorem h1_cmap_injective `{lem : ExcludedMiddle} `{ua : Univalence} (p q : H1)
    (e : h1_cmap p = h1_cmap q)
    : p = q.
  Proof.
    apply h1_class_injective. rewrite !h1_class_fun. apply l2i_class_agree.
    intros x l u. exact (ap (fun F => cmap F (x; (l, u))) e).
  Qed.

End WeakDerivativeUnique.

(** * 5. Examples *)

(** A weak derivative of a constant is zero. *)
Example weak_deriv_const_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (c : R) (v : Lp (interval_measure 0 1) 2) (d : IsWeakDeriv (h1_class (c, 0)) v)
  : v = 0.
Proof. exact (weak_deriv_unique _ _ _ d (weak_deriv_h1 c 0)). Qed.

(** The constant of [(c, g)] is read off its class. *)
Example h1_const_inner_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (c : R) (g : Lp (interval_measure 0 1) 2)
  : c = l2_qinner (interval_measure 0 1) (h1_class (c, g) - lint_l2 g) l2i_one.
Proof. exact (h1_const_inner (c, g)). Qed.
