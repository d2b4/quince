(** The smooth step [s(t) = e^{-1/t}] for [t > 0], [0] for [t ≤ 0]
    ([smooth_step]). Its [k]-th derivative is [p_k(1/t) e^{-1/t}] on
    [t > 0] and [0] on [t ≤ 0] ([step_deriv]), with [p₀ = 1] and
    [p_{k+1}(u) = u² (p_k(u) - p_k'(u))] ([step_poly]): differentiating
    [p(1/t) e^{-1/t}] gives [t⁻² (p - p')(1/t) e^{-1/t}]
    ([step_formula_derivable]). At [0] the difference quotient is [0]
    from the left and [u p_k(u) e^{-u}] with [u = 1/h] from the right,
    which tends to [0] (Analysis/RealPoly's [rpoly_exp_decay]). So each
    [step_deriv k] has derivative [step_deriv (k + 1)] at every point
    ([step_deriv_derivable]): [s] is smooth on [R], as a tower of
    derivatives. Examples: [step_poly 1] is [u²], and [s] vanishes at
    [-1].

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), proof of 1.5 (p. 4),
    where [h(t) = e^{-1/t}] for [t > 0], [0] for [t ≤ 0] is "a smooth
    function on R".

    Contents:
    1. The step and its derivatives
    2. Away from zero
    3. At zero

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import List Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean Pow Abs
  Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp ExpDerivative Derivatives ChainRule
  Reciprocal RealPoly.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The step and its derivatives *)

Definition smooth_step `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : R
  := match Rle_lt_dec t 0 with
     | inl _ => 0
     | inr _ => exp (- / t)
     end.

(** [p₀ = 1], [p_{k+1} = u² (p_k - p_k')]. *)
Fixpoint step_poly (k : nat) : list R
  := match k with
     | O => 1 :: nil
     | S k => 0 :: 0 :: rpoly_add (step_poly k) (rpoly_scale (- 1) (rpoly_deriv (step_poly k)))
     end.

Definition step_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (t : R) : R
  := match Rle_lt_dec t 0 with
     | inl _ => 0
     | inr _ => rpoly_eval (step_poly k) (/ t) * exp (- / t)
     end.

Example step_poly_one : step_poly 1 = 0 :: 0 :: (1 + - 1 * 0) :: nil
  := idpath.

Example smooth_step_neg `{lem : ExcludedMiddle} `{ua : Univalence} : smooth_step (- 1) = 0.
Proof.
  unfold smooth_step. destruct (Rle_lt_dec (- 1) 0) as [_ | h]; [reflexivity|].
  pose proof Rlt_0_1. destruct (Rlt_not_le _ _ h ltac:(linarith)).
Qed.

Lemma step_deriv_nonpos `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) (t : R) (ht : t ≤ 0) : step_deriv k t = 0.
Proof.
  unfold step_deriv. destruct (Rle_lt_dec t 0) as [_ | h]; [reflexivity|].
  destruct (Rlt_not_le _ _ h ht).
Qed.

Lemma step_deriv_pos `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (t : R) (ht : 0 < t)
  : step_deriv k t = rpoly_eval (step_poly k) (/ t) * exp (- / t).
Proof.
  unfold step_deriv. destruct (Rle_lt_dec t 0) as [h | _]; [|reflexivity].
  destruct (Rlt_not_le _ _ ht h).
Qed.

(** The step is the derivative of order [0]. *)
Lemma smooth_step_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) : smooth_step t = step_deriv 0 t.
Proof.
  unfold smooth_step, step_deriv. destruct (Rle_lt_dec t 0); [reflexivity|].
  cbn. cring_paths.
Qed.

(** * 2. Away from zero *)

(** [(p(1/t) e^{-1/t})' = t⁻² (p - p')(1/t) e^{-1/t}]. *)
Lemma step_formula_derivable `{lem : ExcludedMiddle} `{ua : Univalence}
  (p : list R) (t : R) (ht : t <> 0)
  : derivable_pt_lim (fun y => rpoly_eval p (/ y) * exp (- / y)) t
      (rpoly_eval (0 :: 0 :: rpoly_add p (rpoly_scale (- 1) (rpoly_deriv p))) (/ t)
       * exp (- / t)).
Proof.
  pose proof (derivable_pt_lim_inv (fun y => y) t 1 ht (derivable_pt_lim_id t)) as dinv.
  pose proof (derivable_pt_lim_comp (fun y => / y) (rpoly_eval p) t _ _ dinv
                (rpoly_eval_derivable p (/ t))) as dp.
  pose proof (derivable_pt_lim_exp_comp (fun y => - / y) t _
                (derivable_pt_lim_opp _ _ _ dinv)) as de.
  refine (transport (derivable_pt_lim _ t) _
            (derivable_pt_lim_mult _ _ t _ _ dp de)).
  cbn. rewrite rpoly_eval_add, rpoly_eval_scale.
  cfield_paths. exact ht.
Qed.

(** * 3. At zero *)

(** From the right the quotient is [u p(u) e^{-u}], [u = 1/h]. *)
Lemma step_deriv_at_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) : derivable_pt_lim (step_deriv k) 0 0.
Proof.
  intros eps he.
  destruct (rpoly_exp_decay (step_poly k) 1 eps he) as [B [b hB]].
  apply tr. exists (/ B). refine (Rinv_pos B b, fun h hn hd => _).
  rewrite Rdist_0_r in hd. rewrite Rdist_0_r.
  rewrite (step_deriv_nonpos k 0 (Rle_refl 0)).
  assert (h0 : 0 + h = h) by cring_paths. rewrite h0.
  destruct (Rle_lt_dec h 0) as [hle | hpos].
  - rewrite (step_deriv_nonpos k h hle).
    assert (z : (0 + - 0) * / h = 0) by cring_paths. rewrite z, Rabs_R0. exact he.
  - rewrite (step_deriv_pos k h hpos).
    assert (q : (rpoly_eval (step_poly k) (/ h) * exp (- / h) + - 0) * / h
                = pow (/ h) 1 * rpoly_eval (step_poly k) (/ h) * exp (- / h)).
    { rewrite pow_1. cring_paths. }
    rewrite q. apply hB.
    rewrite (Rabs_pos_eq h (Rlt_le_incl _ _ hpos)) in hd.
    pose proof (Rinv_lt_contravar h (/ B) hpos hd) as hu.
    rewrite (Rinv_involutive_pos B b) in hu.
    exact (Rlt_le_incl _ _ hu).
Qed.

(** Each derivative has the next as its derivative at every point. *)
Theorem step_deriv_derivable `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (t : R)
  : derivable_pt_lim (step_deriv k) t (step_deriv (S k) t).
Proof.
  destruct (Rle_lt_dec t 0) as [hle | hpos].
  - rewrite (step_deriv_nonpos (S k) t hle).
    destruct (R_decidable_paths t 0) as [t0 | nt].
    + rewrite t0. exact (step_deriv_at_zero k).
    + assert (tneg : t < 0).
      { destruct (Rle_lt_dec 0 t) as [h | h]; [|exact h].
        destruct (nt (Rle_antisym _ _ hle h)). }
      assert (nt0 : 0 < - t) by linarith.
      refine (derivable_pt_lim_local (fun _ => 0) (step_deriv k) t 0 (- t) nt0 _
                (derivable_pt_lim_const 0 t)).
      intros y hy. destruct (Rdist_lt_bounds _ _ _ hy) as [_ hi].
      symmetry. apply step_deriv_nonpos. linarith.
  - rewrite (step_deriv_pos (S k) t hpos).
    assert (nt : t <> 0) by exact (fun e => Rlt_irrefl 0 (transport (fun z => 0 < z) e hpos)).
    refine (derivable_pt_lim_local _ (step_deriv k) t _ t hpos _
              (step_formula_derivable (step_poly k) t nt)).
    intros y hy. destruct (Rdist_lt_bounds _ _ _ hy) as [lo _].
    symmetry. apply step_deriv_pos. linarith.
Qed.
