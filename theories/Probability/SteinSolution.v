(** Existence of a bounded solution of Stein's equation for the
    standard normal law, and the bound on its second derivative. For a
    continuous [h] bounded by [H] with normal expectation [c], the
    primitive of [(h - c) φ] has equal limits at both ends, its integral
    over the line being [c - c = 0]; so a bounded solution [f] of
    [f' (w) - w f (w) = h (w) - c] exists ([stein_first]), with the
    bounds of SteinBounded. If [h] has a derivative bounded by [H₁],
    then [f'] is a bounded solution of the same equation with
    [k = f + h'], so [|f''| ≤ 3 (2 (H + |c|) + H₁)] ([stein_solution]).

    Original, following Ross, Fundamentals of Stein's method,
    Probability Surveys 8 (2011), arXiv 1109.1880v1, Lemma 2.5 (page 9):
    the existence of a bounded solution, for continuous bounded [h],
    and item 1 with cruder constants, [|f| ≤ 2 (H + |c|)] and
    [|f'| ≤ 3 (H + |c|)] where Ross has [√(π/2)] and [2] times the
    supremum of [|h - c|]. Of item 2 only the second-derivative bound
    is proved, and in another form, argued afresh by applying the
    first-derivative bound to [f']: [|f''| ≤ 3 (2 (H + |c|) + H₁)] for
    [h] bounded and differentiable with [|h'| ≤ H₁], where Ross has
    [|f''| ≤ 2 |h'|] for absolutely continuous [h]. Item 2's
    [|f| ≤ 2 |h'|] and [|f'| ≤ √(2/π) |h'|] are not proved.

    Contents:
    1. Integrals from the limits of a primitive
    2. Existence, and the second derivative
    3. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity Derivatives ChainRule Reciprocal
  MeanValue Integral IntegralContinuous FTC Primitive ImproperLine ImproperAlgebra LimitAtInfinity.
From Quince.Probability Require Import Density NormalDensity NormalTail SteinBounded.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

Section SteinSolution.


  (** * 1. Integrals from the limits of a primitive *)

  (** A primitive with limits at both ends gives the integral over the
      line. *)
  Lemma improper_of_limits `{lem : ExcludedMiddle} `{ua : Univalence}
      (u P : R -> R) (hc : forall x, continuity_pt u x)
    (hP : forall x, derivable_pt_lim P x (u x)) (L1 L2 : R)
    (h1 : limit_top P L1) (h2 : limit_bot P L2)
    : is_improper u (L1 - L2).
  Proof.
    refine (fun A B AB => continuity_implies_RiemannInt u A B AB (fun t _ _ => hc t),
            fun eps he => _).
    refine (Trunc_rec _ (h1 (eps / 2) (Rhalf_pos eps he))). intros [B1 hB1].
    refine (Trunc_functor (-1) _ (h2 (eps / 2) (Rhalf_pos eps he))). intros [B2 hB2].
    exists (Rmax 0 (Rmax B1 B2)). intros A B pr hA hB.
    pose proof (Rmax_l 0 (Rmax B1 B2)). pose proof (Rmax_r 0 (Rmax B1 B2)).
    pose proof (Rmax_l B1 B2). pose proof (Rmax_r B1 B2).
    rewrite (FTC_Riemann P u A B pr (fun x _ _ => hP x)).
    pose proof (Rdist_lt_bounds _ _ _ (hB1 B ltac:(linarith))) as [a1 a2].
    pose proof (hB2 (- A) ltac:(linarith)) as v. cbv beta in v. rewrite Ropp_involutive in v.
    destruct (Rdist_lt_bounds _ _ _ v) as [b1 b2].
    apply Rdist_lt_of_bounds; linarith.
  Qed.

  (** * 2. Existence, and the second derivative *)

  Section Existence.

    Context (h : R -> R) (Hb : R).

    (** The limits of a primitive of [k φ] for bounded continuous [k]. *)
    Lemma primitive_limits `{lem : ExcludedMiddle} `{ua : Univalence}
        (k : R -> R) (hkc : forall x, continuity_pt k x) (M : R)
      (hk : forall x, Rabs (k x) ≤ M)
      : {P : R -> R & prod (forall x, derivable_pt_lim P x (k x * std_normal x))
          {L1 : R & {L2 : R & prod (limit_top P L1) (limit_bot P L2)}}}.
    Proof.
      pose proof (fun x => continuity_pt_mult _ _ x (hkc x) (continuity_std_normal x)) as cm.
      set (P := primitive (fun t => k t * std_normal t) cm 0).
      assert (hP : forall x, derivable_pt_lim P x (k x * std_normal x))
        by exact (derivable_pt_lim_primitive _ cm 0).
      destruct (right_limit k P M hk hP) as [L1 h1].
      destruct (right_limit (fun t => - k (- t)) (fun t => P (- t)) M
                  (fun t => Rle_rewrite_l (Rabs_Ropp _)^ (hk (- t)))
                  (derivable_reflect k P hP)) as [L2 h2].
      exact (P; (hP, (L1; (L2; (h1, h2))))).
    Qed.

    Theorem normal_expectation_exists `{lem : ExcludedMiddle} `{ua : Univalence}
        (hcont : forall x, continuity_pt h x) (hb : forall x, Rabs (h x) ≤ Hb)
        : {c : R & is_expectation (normal_density 0 1 Rlt_0_1) h c}.
    Proof.
      destruct (primitive_limits h hcont Hb hb) as [P [hP [L1 [L2 [h1 h2]]]]].
      exact (L1 - L2; improper_of_limits _ P
                        (fun x => continuity_pt_mult _ _ x (hcont x) (continuity_std_normal x))
                        hP L1 L2 h1 h2).
    Qed.

    Section Solution.

      Context (c : R).

      Definition stein_d1 (f : R -> R) (w : R) : R := w * f w + (h w - c).

      Lemma centered_bound `{lem : ExcludedMiddle} `{ua : Univalence}
          (hb : forall x, Rabs (h x) ≤ Hb) (x : R) : Rabs (h x - c) ≤ Hb + Rabs c.
      Proof.
        pose proof (Rabs_triang (h x) (- c)). rewrite Rabs_Ropp in *. pose proof (hb x).
        linarith.
      Qed.

      (** The centred integrand integrates to [0] over the line. *)
      Lemma centered_total `{lem : ExcludedMiddle} `{ua : Univalence}
          (hN : is_expectation (normal_density 0 1 Rlt_0_1) h c)
          : is_improper (fun y => (h y - c) * std_normal y) 0.
      Proof.
        pose proof (improper_plus _ _ _ _ hN (improper_scal (- c) _ _ (normal_total 0 1 Rlt_0_1)))
          as t.
        assert (e : c + - c * 1 = 0) by cring_paths. rewrite e in t.
        refine (improper_ext _ _ _ (fun y => _) t). unfold std_normal.
        change (h y * normal 0 1 y + - c * normal 0 1 y = (h y - c) * normal 0 1 y). cring_paths.
      Qed.

      Theorem stein_first `{lem : ExcludedMiddle} `{ua : Univalence}
          (hcont : forall x, continuity_pt h x) (hb : forall x, Rabs (h x) ≤ Hb)
          (hN : is_expectation (normal_density 0 1 Rlt_0_1) h c)
        : {f : R -> R & prod (forall w, derivable_pt_lim f w (stein_d1 f w))
                             (forall w, Rabs (f w) ≤ 2 * (Hb + Rabs c))}.
      Proof.
        pose proof (fun x => continuity_pt_minus _ _ x (hcont x) (continuity_pt_const c x)) as kc.
        destruct (primitive_limits (fun t => h t - c) kc (Hb + Rabs c) (centered_bound hb))
          as [P [hP [L1 [L2 [h1 h2]]]]].
        assert (e : L1 - L2 = 0).
        { exact (improper_unique _ _ _ (improper_of_limits _ P
                   (fun x => continuity_pt_mult _ _ x (kc x) (continuity_std_normal x))
                   hP L1 L2 h1 h2) (centered_total hN)). }
        assert (e2 : L2 = L1).
        { refine (_ @ ap (fun z => L1 - z) e @ _); cring_paths. }
        rewrite e2 in h2.
        exists (fun w => (P w - L1) / std_normal w). split.
        - intro w. pose proof (std_normal_pos w) as q.
          refine (limit_value _ _ _ _ _
                    (derivable_pt_lim_div (fun v => P v - L1) std_normal w _ _ (Rlt_neq _ q)
                       (derivable_pt_lim_minus _ _ w _ _ (hP w) (derivable_pt_lim_const L1 w))
                       (derivable_std_normal w))).
          unfold stein_d1. cfield_paths. apply Rlt_neq; exact q.
        - intro w. pose proof (std_normal_pos w) as q.
          pose proof (stein_tail _ P (Hb + Rabs c) L1 (centered_bound hb) hP h1 h2 w) as t.
          rewrite Rdist_sym in t. unfold Rdist in t.
          assert (e3 : Rabs ((P w - L1) / std_normal w) * std_normal w = Rabs (P w - L1)).
          { rewrite Rabs_mult, (Rabs_pos_eq (/ std_normal w)) by
              exact (Rlt_le_incl _ _ (Rinv_pos _ q)).
            cfield_paths. apply Rlt_neq; exact q. }
          apply (Rmult_le_reg_r _ _ _ q). rewrite e3.
          pose proof (Rabs_pos w). pose proof (Rabs_pos (P w - L1)).
          pose proof (Rmult_le_pos _ _ (Rabs_pos (P w - L1)) (Rabs_pos w)).
          assert (e4 : Rabs (P w - L1) * (1 + Rabs w)
                       = Rabs (P w - L1) + Rabs (P w - L1) * Rabs w) by cring_paths.
          assert (e5 : 2 * (Hb + Rabs c) * std_normal w = 2 * (Hb + Rabs c) * std_normal w)
            by reflexivity.
          rewrite e4 in t. linarith.
      Qed.

      Section Second.

        Context (h' : R -> R) (H1 : R).

        Definition stein_d2 (f : R -> R) (w : R) : R := f w + w * stein_d1 f w + h' w.

        (** For [h - c] with a bounded derivative, the bounded solution has
            [|f| ≤ 2 M₀], [|f'| ≤ 3 M₀] and [|f''| ≤ 3 (2 M₀ + H₁)], where
            [M₀ = H + |c|]. *)
        Theorem stein_solution `{lem : ExcludedMiddle} `{ua : Univalence}
            (hcont : forall x, continuity_pt h x) (hb : forall x, Rabs (h x) ≤ Hb)
            (hN : is_expectation (normal_density 0 1 Rlt_0_1) h c)
            (hd : forall x, derivable_pt_lim h x (h' x)) (hb1 : forall x, Rabs (h' x) ≤ H1)
          : {f : R -> R & prod
              (prod (forall w, derivable_pt_lim f w (stein_d1 f w))
                    (forall w, derivable_pt_lim (stein_d1 f) w (stein_d2 f w)))
              (prod (prod (forall w, Rabs (f w) ≤ 2 * (Hb + Rabs c))
                          (forall w, Rabs (stein_d1 f w) ≤ 3 * (Hb + Rabs c)))
                    (forall w, Rabs (stein_d2 f w) ≤ 3 * (2 * (Hb + Rabs c) + H1)))}.
        Proof.
          destruct (stein_first hcont hb hN) as [f [hf bf]].
          assert (d1 : forall w, derivable_pt_lim (stein_d1 f) w (stein_d2 f w)).
          { intro w. refine (limit_value _ _ _ _ _
              (derivable_pt_lim_plus _ _ w _ _
                 (derivable_pt_lim_mult _ _ w _ _ (derivable_pt_lim_id w) (hf w))
                 (derivable_pt_lim_minus _ _ w _ _ (hd w) (derivable_pt_lim_const c w)))).
            unfold stein_d2. cring_paths. }
          assert (b1 : forall w, Rabs (stein_d1 f w) ≤ 3 * (Hb + Rabs c)).
          { exact (solution_deriv_bound f (fun t => h t - c) (Hb + Rabs c) (2 * (Hb + Rabs c))
                     (centered_bound hb) hf bf). }
          refine (f; ((hf, d1), ((bf, b1), fun w => _))).
          assert (kb : forall x, Rabs (f x + h' x) ≤ 2 * (Hb + Rabs c) + H1).
          { intro x. pose proof (Rabs_triang (f x) (h' x)). pose proof (bf x). pose proof (hb1 x).
            linarith. }
          assert (d1' : forall x, derivable_pt_lim (stein_d1 f) x
                                    (x * stein_d1 f x + (f x + h' x))).
          { intro x. refine (limit_value _ _ _ _ _ (d1 x)). unfold stein_d2. cring_paths. }
          pose proof (solution_deriv_bound (stein_d1 f) (fun x => f x + h' x)
                        (2 * (Hb + Rabs c) + H1) (3 * (Hb + Rabs c)) kb d1' b1 w) as r.
          refine (Rle_rewrite_l (ap Rabs _) r). unfold stein_d2. cring_paths.
        Qed.

      End Second.

    End Solution.

  End Existence.

  (** * 3. Examples *)

  Example stein_d1_at (h f : R -> R) (c w : R) : stein_d1 h c f w = w * f w + (h w - c)
    := idpath.

  Example stein_d2_at (h h' f : R -> R) (c w : R)
    : stein_d2 h c h' f w = f w + w * stein_d1 h c f w + h' w := idpath.

End SteinSolution.
