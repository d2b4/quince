(** The sandwich of Tsitsiklis's lemma 8, in the proof of his theorem 3
    (Machine Learning 16, 1994, p. 196). A sequence [x] whose steps
    satisfy [x_{t+1} ≤ (1 - αₜ) xₜ + βₜ (bD + wₜ)] and
    [x_{t+1} ≥ (1 - αₜ) xₜ + βₜ (-bD + wₜ)], with [|x₀| ≤ D], lies
    between [-Yₜ + Wₜ] and [Yₜ + Wₜ], where [W] is the averaging
    recursion of the noise [w] from [0] and [Y] the same recursion of the
    constant [bD] from [D]; so [|xₜ| ≤ |Wₜ| + Yₜ]. When [βₜ ≤ αₜ ≤ 1],
    [bD ≥ 0] and the sums of [αₜ] diverge, [Yₜ - bD] is at most a
    product of the [1 - αₖ] times [D - bD], which tends to [0]; for
    [β = α] it is that product exactly, and [Y → bD]. Hence, once
    [|Wₜ| ≤ bεD] eventually, [|xₜ| ≤ b (1 + 2ε) D] eventually; the
    same holds almost surely for random sequences. Example: with
    [β = α = 1] the comparison sequence is [bD] after one step.

    Re-proved from FormalML QLearn/Tsitsiklis ([lemma8_part1],
    [lemma8_part2], [lemma8_abs], [lemma8_abs_part2],
    [lemma8_abs_combined], [Y_prod], [Y_lim], [Y_alpha_beta_le],
    [Y_lim_beta], [Y_limsup_beta_const], their [_beta] and [_almost]
    forms; lines 1492-2603 read; the module names no author; IBM's
    FormalML project).
    Changes: one statement for the step sizes [α] and [β], upstream's
    forms with [β = α] being instances; [|x₀| ≤ D] rather than
    [|xₜ| ≤ D] for every [t], the only use; the comparison sequence
    bounded above by its closed form for [α] directly, rather than
    through a second recursion defined by [fix]; eventual bounds in
    place of [LimSup_seq], so the combined bound is an index merely
    existing at each point rather than a function chosen by
    [exists_almost]; over any measure.
    Against lemma 8 and the bound after it (p. 196): step sizes [α] and
    [β], the paper's [Yᵢ] the case [β = α] with [b] its factor [β]; the
    bound [b (1 + 2ε) D] from some time on in place of
    [lim sup |xᵢ(t)| ≤ β (1 + ε) Dₖ].

    Contents:
    1. The comparison sequence
    2. The sandwich
    3. The eventual bound
    4. Almost surely

    Layer: MDP.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs
  AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra InfiniteProduct ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal Measure AlmostEverywhere AELimit.

Local Open Scope hierarchy_scope.

(** * 1. The comparison sequence *)

Section Comparison.

  (** For [β ≤ α] and [bD ≥ 0], [Y] lies below its closed form for [β = α]. *)
  Lemma comparison_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (Y alpha beta : nat -> R) (b D : R) (hY0 : Y 0%nat = D) (ha1 : forall t, alpha t ≤ 1)
      (hY : forall t, Y (S t) = (1 - alpha t) * Y t + beta t * (b * D))
      (hba : forall t, beta t ≤ alpha t) (hbD : 0 ≤ b * D) (t : nat)
    : Y t - b * D ≤ (D - b * D) * prod_range (fun k => 1 - alpha k) t.
  Proof.
    induction t as [| t IH].
    - rewrite hY0. change (D - b * D ≤ (D - b * D) * 1). rewrite Rmult_1_r. exact (Rle_refl _).
    - rewrite hY, prod_range_S.
      assert (p : 0 ≤ 1 - alpha t) by (pose proof (ha1 t); linarith).
      pose proof (Rmult_le_compat_l (1 - alpha t) _ _ p IH) as h1.
      assert (h2 : 0 ≤ (alpha t - beta t) * (b * D))
        by (apply Rmult_le_pos; [pose proof (hba t); linarith | exact hbD]).
      assert (e1 : (1 - alpha t) * Y t + beta t * (b * D) - b * D
                   = (1 - alpha t) * (Y t - b * D) - (alpha t - beta t) * (b * D)) by cring_paths.
      assert (e2 : forall P, (D - b * D) * (P * (1 - alpha t)) = (1 - alpha t) * ((D - b * D) * P))
        by (intros P; cring_paths).
      rewrite e1, e2. linarith.
  Qed.

  (** For [β = α] it is the closed form. *)
  Lemma comparison_closed `{ua : Univalence}
      (Y alpha beta : nat -> R) (b D : R) (hY0 : Y 0%nat = D)
      (hY : forall t, Y (S t) = (1 - alpha t) * Y t + beta t * (b * D))
      (hba : forall t, beta t = alpha t) (t : nat)
    : Y t = (D - b * D) * prod_range (fun k => 1 - alpha k) t + b * D.
  Proof.
    induction t as [| t IH].
    - rewrite hY0. change (D = (D - b * D) * 1 + b * D). cring_paths.
    - rewrite hY, prod_range_S, IH, hba. cring_paths.
  Qed.

  Theorem comparison_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (Y alpha beta : nat -> R) (b D : R) (hY0 : Y 0%nat = D) (ha1 : forall t, alpha t ≤ 1)
      (hY : forall t, Y (S t) = (1 - alpha t) * Y t + beta t * (b * D))
      (hba : forall t, beta t = alpha t) (ha0 : forall t, 0 ≤ alpha t)
    (hdiv : cv_infty (sum_range alpha))
    : Un_cv Y (b * D).
  Proof.
    assert (e : (D - b * D) * 0 + b * D = b * D) by cring_paths.
    refine (transport (Un_cv Y) e _).
    refine (Un_cv_ext _ _ _ (fun t => (comparison_closed Y alpha beta b D hY0 hY hba t)^) _).
    exact (CV_plus _ _ _ _ (CV_scal _ _ _ (prod_one_minus_lim_0 alpha ha0 ha1 hdiv)) (Un_cv_const _)).
  Qed.

  (** For [β ≤ α], [Y] is eventually below [bD + ε]. *)
  Theorem comparison_eventually `{lem : ExcludedMiddle} `{ua : Univalence}
      (Y alpha beta : nat -> R) (b D : R) (hY0 : Y 0%nat = D) (ha1 : forall t, alpha t ≤ 1)
      (hY : forall t, Y (S t) = (1 - alpha t) * Y t + beta t * (b * D))
      (hba : forall t, beta t ≤ alpha t) (hbD : 0 ≤ b * D)
    (ha0 : forall t, 0 ≤ alpha t) (hdiv : cv_infty (sum_range alpha)) (eps : R) (he : 0 < eps)
    : merely {N : nat & forall t, (N <= t)%nat -> Y t < b * D + eps}.
  Proof.
    pose proof (CV_scal (D - b * D) _ _ (prod_one_minus_lim_0 alpha ha0 ha1 hdiv) eps he) as c.
    refine (Trunc_functor (-1) _ c). intros [N hN]. exists N. intros t ht.
    assert (e0 : (D - b * D) * 0 = 0) by cring_paths.
    pose proof (hN t ht) as h. rewrite e0, Rdist_0_r in h.
    pose proof (Rle_abs ((D - b * D) * prod_range (fun k => 1 - alpha k) t)).
    pose proof (comparison_le Y alpha beta b D hY0 ha1 hY hba hbD t). linarith.
  Qed.
End Comparison.

(** With [β = α = 1] the comparison sequence is [bD] after one step. *)
Example comparison_alpha_one `{ua : Univalence} (Y : nat -> R) (b D : R) (hY0 : Y 0%nat = D)
  (hY : forall t, Y (S t) = (1 - 1) * Y t + 1 * (b * D)) (t : nat)
  : Y (S t) = b * D.
Proof.
  rewrite (comparison_closed Y (fun _ => 1) (fun _ => 1) b D hY0 hY
             (fun _ => idpath) (S t)), prod_range_S.
  cring_paths.
Qed.

Section Sandwich.

  (** * 2. The sandwich *)

  Lemma sandwich_upper `{lem : ExcludedMiddle} `{ua : Univalence}
      (x Y W alpha beta w : nat -> R) (b D : R) (hY0 : Y 0%nat = D) (hW0 : W 0%nat = 0)
      (ha1 : forall t, alpha t ≤ 1) (hW : forall t, W (S t) = (1 - alpha t) * W t + beta t * w t)
      (hY : forall t, Y (S t) = (1 - alpha t) * Y t + beta t * (b * D)) (hx0 : Rabs (x 0%nat) ≤ D)
      (hup : forall t, x (S t) ≤ (1 - alpha t) * x t + beta t * (b * D + w t))
    (t : nat)
    : x t ≤ Y t + W t.
  Proof.
    induction t as [| t IH].
    - rewrite hY0, hW0. pose proof (Rle_abs (x 0%nat)). linarith.
    - rewrite hY, hW. pose proof (hup t).
      assert (p : 0 ≤ 1 - alpha t) by (pose proof (ha1 t); linarith).
      pose proof (Rmult_le_compat_l (1 - alpha t) _ _ p IH).
      assert (e : (1 - alpha t) * Y t + beta t * (b * D) + ((1 - alpha t) * W t + beta t * w t)
                  = (1 - alpha t) * (Y t + W t) + beta t * (b * D + w t)) by cring_paths.
      rewrite e. linarith.
  Qed.

  Lemma sandwich_lower `{lem : ExcludedMiddle} `{ua : Univalence}
      (x Y W alpha beta w : nat -> R) (b D : R) (hY0 : Y 0%nat = D) (hW0 : W 0%nat = 0)
      (ha1 : forall t, alpha t ≤ 1) (hW : forall t, W (S t) = (1 - alpha t) * W t + beta t * w t)
      (hY : forall t, Y (S t) = (1 - alpha t) * Y t + beta t * (b * D)) (hx0 : Rabs (x 0%nat) ≤ D)
      (hlo : forall t, (1 - alpha t) * x t + beta t * (- (b * D) + w t) ≤ x (S t))
    (t : nat)
    : - Y t + W t ≤ x t.
  Proof.
    induction t as [| t IH].
    - rewrite hY0, hW0. pose proof (Rle_abs (- x 0%nat)). rewrite Rabs_Ropp in X. linarith.
    - rewrite hY, hW. pose proof (hlo t).
      assert (p : 0 ≤ 1 - alpha t) by (pose proof (ha1 t); linarith).
      pose proof (Rmult_le_compat_l (1 - alpha t) _ _ p IH).
      assert (e : - ((1 - alpha t) * Y t + beta t * (b * D)) + ((1 - alpha t) * W t + beta t * w t)
                  = (1 - alpha t) * (- Y t + W t) + beta t * (- (b * D) + w t)) by cring_paths.
      rewrite e. linarith.
  Qed.

  Lemma sandwich_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      (x Y W alpha beta w : nat -> R) (b D : R) (hY0 : Y 0%nat = D) (hW0 : W 0%nat = 0)
      (ha1 : forall t, alpha t ≤ 1) (hW : forall t, W (S t) = (1 - alpha t) * W t + beta t * w t)
      (hY : forall t, Y (S t) = (1 - alpha t) * Y t + beta t * (b * D)) (hx0 : Rabs (x 0%nat) ≤ D)
    (hup : forall t, x (S t) ≤ (1 - alpha t) * x t + beta t * (b * D + w t))
    (hlo : forall t, (1 - alpha t) * x t + beta t * (- (b * D) + w t) ≤ x (S t)) (t : nat)
    : Rabs (x t) ≤ Rabs (W t) + Y t.
  Proof.
    pose proof (sandwich_upper x Y W alpha beta w b D hY0 hW0 ha1 hW hY hx0 hup t). pose proof (sandwich_lower x Y W alpha beta w b D hY0 hW0 ha1 hW hY hx0 hlo t).
    assert (h : Rabs (x t - W t) ≤ Y t) by (apply Rabs_le; linarith).
    pose proof (Rabs_triang (x t - W t) (W t)) as tr.
    assert (e : x t - W t + W t = x t) by cring_paths. rewrite e in tr. linarith.
  Qed.

  (** * 3. The eventual bound *)

  Theorem sandwich_eventually `{lem : ExcludedMiddle} `{ua : Univalence}
      (x Y W alpha beta w : nat -> R) (b D : R) (hY0 : Y 0%nat = D) (hW0 : W 0%nat = 0)
      (ha1 : forall t, alpha t ≤ 1) (hW : forall t, W (S t) = (1 - alpha t) * W t + beta t * w t)
      (hY : forall t, Y (S t) = (1 - alpha t) * Y t + beta t * (b * D)) (hx0 : Rabs (x 0%nat) ≤ D)
      (ha0 : forall t, 0 ≤ alpha t) (hba : forall t, beta t ≤ alpha t)
    (hdiv : cv_infty (sum_range alpha))
    (hup : forall t, x (S t) ≤ (1 - alpha t) * x t + beta t * (b * D + w t))
    (hlo : forall t, (1 - alpha t) * x t + beta t * (- (b * D) + w t) ≤ x (S t))
    (hb : 0 < b) (hD : 0 < D) (eps : R) (he : 0 < eps)
    (hWe : merely {N : nat & forall t, (N <= t)%nat -> Rabs (W t) ≤ b * eps * D})
    : merely {N : nat & forall t, (N <= t)%nat -> Rabs (x t) ≤ b * (1 + 2 * eps) * D}.
  Proof.
    assert (hbD : 0 ≤ b * D) by (apply Rmult_le_pos; linarith).
    assert (hbe : 0 < b * eps * D)
      by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat |]; assumption).
    pose proof (comparison_eventually Y alpha beta b D hY0 ha1 hY hba hbD ha0 hdiv _ hbe) as hc.
    strip_truncations. destruct hWe as [N1 h1], hc as [N2 h2]. apply tr.
    exists (N1 + N2)%nat. intros t ht.
    pose proof (h1 t (leq_trans (leq_add_r N1 N2) ht)).
    pose proof (h2 t (leq_trans (leq_add_l N2 N1) ht)).
    pose proof (sandwich_abs x Y W alpha beta w b D hY0 hW0 ha1 hW hY hx0 hup hlo t).
    assert (e : b * (1 + 2 * eps) * D = b * eps * D + (b * D + b * eps * D)) by cring_paths.
    rewrite e. linarith.
  Qed.
End Sandwich.

(** * 4. Almost surely *)

Section AlmostSurely.

  Theorem sandwich_eventually_ae `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (x Y W alpha beta w : nat -> X -> R) (b : R) (D : X -> R) (hY0 : forall z, Y 0%nat z = D z)
      (hW0 : forall z, W 0%nat z = 0)
      (hW : forall t z, W (S t) z = (1 - alpha t z) * W t z + beta t z * w t z)
      (hY : forall t z, Y (S t) z = (1 - alpha t z) * Y t z + beta t z * (b * D z))
      (ha0 : forall t, ae mu (fun z => 0 ≤ alpha t z))
    (ha1 : forall t, ae mu (fun z => alpha t z ≤ 1))
    (hba : forall t, ae mu (fun z => beta t z ≤ alpha t z))
    (hdiv : ae mu (fun z => cv_infty (sum_range (fun t => alpha t z))))
    (hup : forall t, ae mu (fun z => x (S t) z ≤ (1 - alpha t z) * x t z + beta t z * (b * D z + w t z)))
    (hlo : forall t, ae mu (fun z => (1 - alpha t z) * x t z + beta t z * (- (b * D z) + w t z)
                                     ≤ x (S t) z))
    (hx0 : ae mu (fun z => Rabs (x 0%nat z) ≤ D z)) (hD : ae mu (fun z => 0 < D z))
    (hb : 0 < b) (eps : R) (he : 0 < eps)
    (hWe : ae mu (fun z => merely {N : nat & forall t, (N <= t)%nat -> Rabs (W t z) ≤ b * eps * D z}))
    : ae mu (fun z => merely {N : nat & forall t, (N <= t)%nat
                                                  -> Rabs (x t z) ≤ b * (1 + 2 * eps) * D z}).
  Proof.
    refine (ae_mono mu _ _ _
              (ae_and mu _ _ (ae_countable mu _ ha0)
                 (ae_and mu _ _ (ae_countable mu _ ha1)
                    (ae_and mu _ _ (ae_countable mu _ hba)
                       (ae_and mu _ _ hdiv
                          (ae_and mu _ _ (ae_countable mu _ hup)
                             (ae_and mu _ _ (ae_countable mu _ hlo)
                                (ae_and mu _ _ hx0 (ae_and mu _ _ hD hWe))))))))).
    intros z [a0 [a1 [ba [dv [up [lo [x0 [dz we]]]]]]]].
    exact (sandwich_eventually (fun t => x t z) (fun t => Y t z) (fun t => W t z)
             (fun t => alpha t z) (fun t => beta t z) (fun t => w t z) b (D z) (hY0 z) (hW0 z) a1
             (fun t => hW t z) (fun t => hY t z) x0 a0 ba dv up lo hb dz eps he we).
  Qed.
End AlmostSurely.
