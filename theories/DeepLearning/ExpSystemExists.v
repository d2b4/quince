(** Existence for the exponential system of Lemma 17. For points [xₙ],
    weights [βₙ > 0] and [ŵ = Σ αₙ xₙ] with [αₙ > 0], some [w̃] in the
    [span] of the points solves

      [Σₙ βₙ exp(-⟨xₙ, w̃⟩) xₙ = ŵ]                     (eq. 103)

    and, with [ExpSystem.exp_comb_unique], exactly one does
    ([lemma17]).

    The solution minimises ExpPotential's [F(w) = Σₙ βₙ e^(-zₙ) + αₙ zₙ],
    [zₙ = ⟨xₙ, w⟩], over the span. Its gradient [ŵ - Σ βₙ e^(-zₙ) xₙ]
    lies in the span, so at a minimum over the span the derivative
    along it is [0] (Rolle's [deriv_local_min] on the line through the
    minimum, [pot_min_grad]), and the gradient vanishes. The minimum
    exists ([pot_min_exists]) because [F] grows on the span:
    [Σ ⟨xₙ, w⟩²] is at least [c ⟨w, w⟩] there for some [c > 0]
    ([span_quad_lower]), being positive on the span's unit sphere, a
    compact set (CompactMin's [compact_pos_lower]); with
    ExpPotential's [exp_term_lower], every [|zₙ|], and with them
    [⟨w, w⟩], is bounded where [F(w) ≤ F(0)]
    ([pot_sublevel_bounded]). On the span within that ball, a compact
    set ([compact_span_ball]), [F] attains its minimum (CompactMin's
    [compact_attains_min]), and outside it [F] exceeds [F(0)]. The
    paper changes coordinates to an orthonormal basis of the span and
    finds the minimum of the convex function [E(s₂, …, s_K)] it
    defines; the compactness argument here needs no basis. The paper
    has [ŵ = Σ αₙ xₙ] from the definition of [S₁] (p. 40), and its
    proof uses [⟨xₙ, ŵ⟩ = 1] on [S₁] (after eq. 107); this proof does
    not. The minimum comes from compactness, so the file assumes
    [ExcludedMiddle].

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.4, Lemma 17 and its proof,
    eqs. 103-111 (pp. 39-40).

    Contents:
    1. The quadratic form on the span
    2. Sublevel sets are bounded
    3. The minimum and Lemma 17

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Subgroup Module Submodule FreeModule FreeModuleRec.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm VectorSpace
  OrthogonalProjection.
From Quince.Analysis Require Import Gradient LineDerivative Rolle.
From Quince.Topology Require Import Space Metric RealMetric Compact InnerNorm
  EuclideanCompact CompactMin MetricClosed.
From Quince.DeepLearning Require Import ExpSystem ExpPotential.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. The quadratic form on the span *)

Section Existence.

  #[local] Instance open_E `{lem : ExcludedMiddle} `{ua : Univalence}
      {d : nat} : Open (fvec (R := R) d) := open_metric (inner_dist dot).
  #[local] Existing Instance open_R.

  Lemma continuous_dot_r `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat}
      (z : fvec (R := R) d) : IsContinuous (fun w : fvec (R := R) d => dot w z).
  Proof.
    apply (continuous_of_gradient _ (fun _ => z)). intro w.
    assert (e : (fun y : fvec (R := R) d => dot z y) = (fun y => dot y z))
      by (apply path_forall; intro y; apply dot_comm).
    rewrite <- e. exact (grad_dot z w).
  Qed.

  Lemma continuous_dot_self `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} : IsContinuous (fun w : fvec (R := R) d => dot w w).
  Proof. exact (continuous_of_gradient _ _ (fun w => grad_sq w)). Qed.

  #[local] Existing Instance R_decpaths.

  (** The span is the set of vectors orthogonal to every [z] orthogonal
      to the points, an intersection of closed sets. *)
  Lemma closed_span `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
      : closed (fun w => Build_HProp (span X w)).
  Proof.
    refine (closed_iff (inner_dist dot) _ _
              (closed_forall (inner_dist dot)
                 (fun z w => Build_HProp ((forall i, dot (X i) z = 0) -> dot w z = 0))
                 (fun z => closed_imp (inner_dist dot) (Build_HProp (forall i, dot (X i) z = 0)) _
                             (closed_level_eq (inner_dist dot) _ (continuous_dot_r z) 0)))
              (fun w => (span_of_perp X w, perp_of_span X w))).
  Qed.

  (** A vector with [⟨w, w⟩ ≤ r] lies in the ball of radius [|r| + 1]. *)
  Lemma ball_of_dot_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (w : fvec (R := R) d) (r : R) (h : dot w w ≤ r)
    : ball (inner_dist dot) (fun _ => 0) (Rabs r + 1) w.
  Proof.
    change (inner_norm dot ((fun _ => 0) + - w) < Rabs r + 1).
    assert (e : (fun _ : Fin d => 0) + - w = - w)
      by (apply path_forall; intro j; change (0 + - w j = - w j); cring_paths).
    rewrite e. set (n := inner_norm dot (- w)).
    pose proof (inner_norm_square dot (- w)) as sq. rewrite dot_neg_l, dot_neg_r in sq.
    pose proof (inner_norm_nonneg dot (- w)) as nn. fold n in sq, nn.
    pose proof (Rle_abs r) as ra. pose proof (Rabs_pos r) as rp.
    destruct (Rle_lt_dec (Rabs r + 1) n) as [k | k]; [| exact k].
    apply Empty_rec.
    assert (k1 : (Rabs r + 1) * 1 ≤ (Rabs r + 1) * n) by (apply Rmult_le_compat_l; linarith).
    assert (k2 : (Rabs r + 1) * n ≤ n * n) by (apply Rmult_le_compat_r; linarith).
    linarith.
  Qed.

  Lemma compact_span_ball `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (r : R)
    : IsCompact (fun w => Build_HProp (span X w * (dot w w ≤ r))).
  Proof.
    apply (snd (heine_borel_euclid d _)). split.
    - exact (closed_and (inner_dist dot) _ _ (closed_span X)
               (closed_sublevel (inner_dist dot) _ continuous_dot_self r)).
    - refine (tr (Rabs r + 1; fun w k => ball_of_dot_le w r (snd k))).
  Qed.

  Theorem span_quad_lower `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
    : merely {c : R & (0 < c) * (forall w, span X w -> c * dot w w ≤ data_quad X w)}%type.
  Proof.
    set (S := fun w => Build_HProp (span X w * (dot w w = 1))).
    assert (cS : IsCompact S).
    { apply (snd (heine_borel_euclid d _)). split.
      - exact (closed_and (inner_dist dot) _ _ (closed_span X)
                 (closed_level_eq (inner_dist dot) _ continuous_dot_self 1)).
      - refine (tr (Rabs 1 + 1; fun w k => ball_of_dot_le w 1 _)).
        rewrite (snd k). exact (Rle_refl _). }
    assert (cq : IsContinuous (data_quad X))
      by exact (continuous_of_gradient _ _ (data_quad_gradient X)).
    assert (qn : forall w, 0 ≤ data_quad X w)
      by (intro w; apply sum_fin_nonneg; intro i; apply Rle_0_sqr).
    assert (pos : forall w, S w -> 0 < data_quad X w).
    { intros w [sw w1]. destruct (Rle_lt_dec (data_quad X w) 0) as [k | k]; [| exact k].
      apply Empty_rec.
      assert (q0 : data_quad X w = 0) by (apply Rle_antisym; [exact k | exact (qn w)]).
      pose proof (sum_fin_nonneg_zero N _ (fun i => Rle_0_sqr _) q0) as z.
      assert (w0 : w = 0)
        by (apply (span_orth_zero X w sw); intro i; exact (square_zero _ (z i))).
      rewrite w0, dot_zero_l in w1. exact (Rlt_irrefl _ (Rlt_rewrite_l w1 Rlt_0_1)). }
    pose proof (compact_pos_lower (inner_dist dot) (data_quad X) cq S cS pos) as e.
    strip_truncations. destruct e as [c [hc lc]]. refine (tr (c; (hc, fun w sw => _))).
    pose proof (dot_self_nonneg w) as dn.
    destruct (Rle_lt_dec (dot w w) 0) as [k | k].
    { assert (z : dot w w = 0) by (apply Rle_antisym; assumption). rewrite z.
      assert (p : c * 0 = 0) by cring_paths. rewrite p. exact (qn w). }
    (* Scale [w] onto the sphere. *)
    pose proof (inner_norm_square dot w) as sq. pose proof (inner_norm_nonneg dot w) as nn.
    set (n := inner_norm dot w) in *.
    assert (np : 0 < n).
    { destruct (Rle_lt_dec n 0) as [k2 | k2]; [| exact k2].
      assert (n0 : n = 0) by (apply Rle_antisym; assumption). rewrite n0 in sq.
      apply Empty_rec. assert (p : 0 * 0 = 0) by cring_paths. rewrite p in sq.
      rewrite <- sq in k. exact (Rlt_irrefl _ k). }
    pose proof (Rlt_neq _ np) as nz.
    set (v := scalar (/ n) w).
    assert (sv : S v).
    { split; [exact (submodule_scalar (span X) _ _ sw) |].
      unfold v. rewrite dot_scalar_l, dot_scalar_r, <- sq. cfield_paths. exact nz. }
    pose proof (lc v sv) as cv.
    assert (qv : data_quad X v = / n * / n * data_quad X w).
    { unfold data_quad. rewrite sum_fin_mult_l. apply sum_fin_ext. intro i. unfold v.
      rewrite dot_scalar_r. cring_paths. }
    rewrite qv in cv.
    assert (m : c * (n * n) ≤ / n * / n * data_quad X w * (n * n))
      by (apply Rmult_le_compat_r; [apply Rle_0_sqr | exact cv]).
    assert (p : / n * / n * data_quad X w * (n * n) = data_quad X w) by (cfield_paths; exact nz).
    rewrite p, sq in m. exact m.
  Qed.

  (** * 2. Sublevel sets are bounded *)

  Theorem pot_sublevel_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (alpha beta : Fin N -> R)
      (ha : forall i, 0 < alpha i) (hb : forall i, 0 < beta i)
    : merely {r : R & forall w, span X w -> exp_pot X alpha beta w ≤ exp_pot X alpha beta 0
                              -> dot w w ≤ r}.
  Proof.
    pose proof (span_quad_lower X) as e. strip_truncations. destruct e as [c [hc lc]].
    set (B := exp_pot X alpha beta 0 + sum_fin N (fun i => term_const (alpha i) (beta i))).
    set (Q := sum_fin N (fun i => B / alpha i * (B / alpha i))).
    refine (tr (/ c * Q; fun w sw hF => _)).
    assert (low : sum_fin N (fun i => alpha i * Rabs (dot (X i) w)
                                       - term_const (alpha i) (beta i))
                  ≤ exp_pot X alpha beta w)
      by (apply sum_fin_le; intro i; exact (exp_term_lower _ _ _ (ha i) (hb i))).
    rewrite sum_fin_plus, sum_fin_neg in low.
    set (A := sum_fin N (fun i => alpha i * Rabs (dot (X i) w))) in low.
    assert (AB : A ≤ B) by (unfold B; linarith).
    (* Every margin is bounded, [|⟨xᵢ, w⟩| ≤ B / αᵢ]. *)
    assert (zi : forall i, Rabs (dot (X i) w) ≤ B / alpha i).
    { intro i. pose proof (ha i) as ai.
      assert (t : alpha i * Rabs (dot (X i) w) ≤ A).
      { apply (sum_fin_term_le N (fun i => alpha i * Rabs (dot (X i) w))). intro j.
        exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ (ha j)) (Rabs_pos _)). }
      assert (p : Rabs (dot (X i) w) = / alpha i * (alpha i * Rabs (dot (X i) w)))
        by (cfield_paths; repeat split; positivity).
      rewrite p. assert (q : B / alpha i = / alpha i * B) by cring_paths. rewrite q.
      apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (Rinv_pos _ ai)) | linarith]. }
    assert (zq : forall i, dot (X i) w * dot (X i) w ≤ B / alpha i * (B / alpha i)).
    { intro i. rewrite <- Rabs_square. pose proof (Rabs_pos (dot (X i) w)) as a0.
      pose proof (zi i) as z.
      assert (m1 : Rabs (dot (X i) w) * Rabs (dot (X i) w)
                   ≤ Rabs (dot (X i) w) * (B / alpha i))
        by (apply Rmult_le_compat_l; assumption).
      assert (m2 : Rabs (dot (X i) w) * (B / alpha i) ≤ B / alpha i * (B / alpha i))
        by (apply Rmult_le_compat_r; linarith).
      linarith. }
    assert (qQ : data_quad X w ≤ Q) by (apply sum_fin_le; exact zq).
    pose proof (lc w sw) as cw.
    assert (p : dot w w = / c * (c * dot w w)) by (cfield_paths; repeat split; positivity).
    rewrite p. apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (Rinv_pos _ hc)) | linarith].
  Qed.

  (** * 3. The minimum and Lemma 17 *)

  Theorem pot_min_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (alpha beta : Fin N -> R)
      (ha : forall i, 0 < alpha i) (hb : forall i, 0 < beta i)
    : merely {m : fvec (R := R) d & span X m
                * (forall w, span X w -> exp_pot X alpha beta m ≤ exp_pot X alpha beta w)}%type.
  Proof.
    pose proof (pot_sublevel_bounded X alpha beta ha hb) as e. strip_truncations. destruct e as [r hr].
    set (K := fun w => Build_HProp (span X w * (dot w w ≤ Rabs r))).
    assert (cF : IsContinuous (exp_pot X alpha beta))
      by exact (continuous_of_gradient _ _ (exp_pot_gradient X alpha beta)).
    assert (k0 : K 0).
    { split; [exact (subgroup_unit (span X)) |]. rewrite dot_zero_l. exact (Rabs_pos r). }
    pose proof (compact_attains_min (inner_dist dot) (exp_pot X alpha beta) cF K
                  (compact_span_ball X (Rabs r)) (tr (exist K 0 k0))) as e.
    strip_truncations. destruct e as [m [km lm]].
    refine (tr (m; (fst km, fun w sw => _))).
    (* Outside the ball, [F] exceeds [F(0) ≥ F(m)]. *)
    destruct (Rle_lt_dec (exp_pot X alpha beta w) (exp_pot X alpha beta 0)) as [k | k].
    - apply lm. split; [exact sw |]. exact (Rle_trans _ _ _ (hr w sw k) (Rle_abs r)).
    - pose proof (lm 0 k0) as l0. linarith.
  Qed.

  Theorem pot_min_grad `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (alpha beta : Fin N -> R)
      (m : fvec (R := R) d) (hm : span X m)
    (hmin : forall w, span X w -> exp_pot X alpha beta m ≤ exp_pot X alpha beta w)
    : exp_pot_grad X alpha beta m = 0.
  Proof.
    set (g := exp_pot_grad X alpha beta m).
    assert (sg : span X g) by exact (tr (_; idpath)).
    assert (l0 : line_point m g 0 = m)
      by (apply path_forall; intro j; change (m j + 0 * g j = m j); cring_paths).
    pose proof (line_deriv (exp_pot X alpha beta) m g _ 0
                  (exp_pot_gradient X alpha beta (line_point m g 0))) as h.
    rewrite l0 in h.
    (* Along the line through [m] in the direction [g], [F] is least at [0]. *)
    assert (gg : dot g g = 0).
    { refine (deriv_local_min _ 0 _ 1 h Rlt_0_1 (fun y _ => _)).
      change (exp_pot X alpha beta (line_point m g 0) ≤ exp_pot X alpha beta (line_point m g y)).
      rewrite l0. apply hmin.
      exact (subgroup_op (span X) _ _ hm (submodule_scalar (span X) _ _ sg)). }
    exact (dot_self_zero g gg).
  Qed.

  (** Lemma 17's existence: for [ŵ = Σ αₙ xₙ] with every [αₙ > 0], some
      [w̃] in the span of the points solves eq. 103. It is the only one
      by [ExpSystem.exp_comb_unique], which the proof uses to leave the
      truncation; the statement does not say so. *)
  Theorem lemma17 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (alpha beta : Fin N -> R)
      (ha : forall i, 0 < alpha i) (hb : forall i, 0 < beta i)
      (wh : fvec (R := R) d) (hw : wh = fvec_rec N X alpha)
    : {w : fvec (R := R) d & span X w * (exp_comb X beta w = wh)}%type.
  Proof.
    assert (hp : IsHProp {w : fvec (R := R) d & span X w * (exp_comb X beta w = wh)}%type).
    { apply hprop_allpath. intros [w1 [s1 e1]] [w2 [s2 e2]].
      apply path_sigma_hprop. exact (exp_comb_unique X beta hb w1 w2 s1 s2 (e1 @ e2^)). }
    refine (Trunc_rec _ (pot_min_exists X alpha beta ha hb)). intros [m [sm hmin]].
    exists m. split; [exact sm |].
    pose proof (pot_min_grad X alpha beta m sm hmin) as g0. rewrite exp_pot_grad_split in g0.
    rewrite hw. apply path_forall; intro j. pose proof (ap10 g0 j) as gj.
    change (fvec_rec N X alpha j + - exp_comb X beta m j = 0) in gj. linarith.
  Qed.

End Existence.
