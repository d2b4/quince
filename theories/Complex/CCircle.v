(** The circle [c + r (cos t + i sin t)] on [[0, 2π]] as a path: it is C¹ and
    closed, its length is [2π r], the integral of [1 / (z - c)] around it is
    [2πi], and the integral of a map bounded by [M] on it is at most
    [M · 2π r]. Since that integral of [1 / (z - c)] is not zero, it has no
    primitive at the circle's points.

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course
    in Complex Analysis, edition 1.6 (August 2025), Example 4.1.7 (p. 63) and
    Example 4.2.8 (p. 65), read in the authors' PDF on the rendered pages. The
    book writes the circle with the exponential; here it is written with
    [cos] and [sin], whose derivatives are in TrigDerivative. The book's
    Example 4.2.8 takes [c = 0] and [r = 1], and leaves the integral to an
    exercise; the computation here, that the integrand is [i] at every [t], is
    this file's.

    Contents:
    1. The circle
    2. C¹ and closed
    3. Its length, and the bound
    4. The integral of [1 / (z - c)]
    5. No primitive

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Monoid Ring
  Field DecField CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity Derivatives Integral IntegralLinear Sqrt
  TrigSeries TrigDerivative TrigIdentities Pi Tan Complex ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CDerivativeRational CIntegral CPath CPathIntegral CPathPrimitive.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The circle *)

Definition Ccircle `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (r : R) (t : R) : C := c + C_of_R r * Build_C (cos t) (sin t).

Definition Ccircle' `{lem : ExcludedMiddle} `{ua : Univalence}
  (r : R) (t : R) : C := C_of_R r * Build_C (- sin t) (cos t).

Example Ccircle_at_0 `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (r : R) : Ccircle c r 0 = c + C_of_R r.
Proof.
  unfold Ccircle. rewrite cos_0, sin_0. apply ap. apply path_C; cbn; cring_paths.
Qed.

Example Ccircle'_at_0 `{lem : ExcludedMiddle} `{ua : Univalence}
  (r : R) : Ccircle' r 0 = C_of_R r * Ci.
Proof.
  unfold Ccircle'. rewrite cos_0, sin_0. apply ap. apply path_C; cbn; cring_paths.
Qed.

Section Circle.

  (** * 2. C¹ and closed *)

  Lemma Ccircle_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : C) (r t : R) : path_deriv (Ccircle c r) t (Ccircle' r t).
  Proof.
    split.
    - assert (ev : Re (Ccircle' r t) = 0 + r * - sin t) by (cbn; cring_paths).
      rewrite ev.
      refine (derivable_pt_lim_ext _ _ t _ (fun s => _)
                (derivable_pt_lim_plus _ _ t _ _ (derivable_pt_lim_const (Re c) t)
                   (derivable_pt_lim_scal r _ t _ (derivable_pt_lim_cos t)))).
      cbn. cring_paths.
    - assert (ev : Im (Ccircle' r t) = 0 + r * cos t) by (cbn; cring_paths).
      rewrite ev.
      refine (derivable_pt_lim_ext _ _ t _ (fun s => _)
                (derivable_pt_lim_plus _ _ t _ _ (derivable_pt_lim_const (Im c) t)
                   (derivable_pt_lim_scal r _ t _ (derivable_pt_lim_sin t)))).
      cbn. cring_paths.
  Qed.

  Lemma Ccircle_C1 `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : C) (r : R) : IsC1On (Ccircle c r) (Ccircle' r) 0 (2 * pi).
  Proof.
    refine ((fun t _ _ => Ccircle_deriv c r t), _).
    pose proof (fun t => derivable_continuous_pt _ _ _ (derivable_pt_lim_sin t)) as cs.
    pose proof (fun t => derivable_continuous_pt _ _ _ (derivable_pt_lim_cos t)) as cc.
    split; intros t _ _.
    - exact (continuity_pt_minus _ _ t
               (continuity_pt_mult _ _ t (continuity_pt_const r t) (continuity_pt_opp _ t (cs t)))
               (continuity_pt_mult _ _ t (continuity_pt_const 0 t) (cc t))).
    - exact (continuity_pt_plus _ _ t
               (continuity_pt_mult _ _ t (continuity_pt_const r t) (cc t))
               (continuity_pt_mult _ _ t (continuity_pt_const 0 t) (continuity_pt_opp _ t (cs t)))).
  Qed.

  Lemma two_pi_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} : 0 ≤ 2 * pi.
  Proof. pose proof pi_pos. pose proof Rlt_0_1. apply Rlt_le_incl. linarith. Qed.

  Lemma Ccircle_piecewise `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (r : R)
    : IsPiecewiseC1 (Ccircle c r) (Ccircle' r) 0 nil (2 * pi).
  Proof. exact (IsC1On_piece _ _ 0 (2 * pi) two_pi_nonneg (Ccircle_C1 c r)). Qed.

  Lemma Ccircle_closed `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : C) (r : R) : Ccircle c r (2 * pi) = Ccircle c r 0.
  Proof.
    assert (e2 : 2 * pi = pi + pi) by cring_paths.
    destruct (sin_cos_plus pi pi) as [es ec].
    assert (s2 : sin (2 * pi) = 0).
    { rewrite e2, es, sin_pi. cring_paths. }
    assert (c2 : cos (2 * pi) = 1).
    { rewrite e2, ec, sin_pi, cos_pi. cring_paths. }
    unfold Ccircle. rewrite s2, c2, cos_0, sin_0. reflexivity.
  Qed.

  (** * 3. Its length, and the bound *)

  Lemma Ccircle'_Cmod `{lem : ExcludedMiddle} `{ua : Univalence}
    (r t : R) (hr : 0 ≤ r) : Cmod (Ccircle' r t) = r.
  Proof.
    unfold Ccircle'. rewrite Cmod_mult, Cmod_C_of_R, (Rabs_right r hr).
    assert (e : - sin t * - sin t + cos t * cos t = 1).
    { refine (_ @ sin2_cos2 t). cring_paths. }
    rewrite (Cmod_unit _ _ e). cring_paths.
  Qed.

  Lemma Ccircle_length `{lem : ExcludedMiddle} `{ua : Univalence}
    (r : R) (hr : 0 ≤ r) : path_length (Ccircle' r) 0 (2 * pi) (r * (2 * pi)).
  Proof.
    pose proof (Riemann_integrable_const r 0 (2 * pi) two_pi_nonneg) as p.
    assert (e : forall t, r = Cmod (Ccircle' r t)) by (intro t; exact (Ccircle'_Cmod r t hr)^).
    unshelve eexists.
    - exact (squeeze_integrable _ 0 (2 * pi) _
               (squeezed_ext _ _ 0 (2 * pi) _ e (integrable_squeezed _ 0 (2 * pi) p))).
    - refine ((RiemannInt_ext _ _ 0 (2 * pi) p _ e)^ @ _).
      refine (RiemannInt_const r 0 (2 * pi) p @ _). cring_paths.
  Qed.

  Theorem Ccircle_integral_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (c : C) (r M : R) (hr : 0 ≤ r) (I : C)
    (h : has_path_integral f (Ccircle c r) (Ccircle' r) 0 (2 * pi) I)
    (hM : forall t, 0 ≤ t -> t ≤ 2 * pi -> Cmod (f (Ccircle c r t)) ≤ M)
    : Cmod I ≤ M * (r * (2 * pi)).
  Proof.
    exact (path_integral_bound f _ _ 0 (2 * pi) M _ I two_pi_nonneg h (Ccircle_length r hr) hM).
  Qed.

  (** * 4. The integral of [1 / (z - c)] *)

  Lemma Cunit_neq_0 `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) : Build_C (cos t) (sin t) <> 0.
  Proof.
    intro e. pose proof (sin2_cos2 t) as S.
    pose proof (ap Re e) as er. pose proof (ap Im e) as ei. cbn in er, ei.
    rewrite er, ei in S.
    apply (Rlt_irrefl (0 : R)). refine (Rlt_le_trans _ _ _ Rlt_0_1 _).
    right. rewrite <- S. cring_paths.
  Qed.

  Lemma Ccircle_sub `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : C) (r t : R) : Ccircle c r t - c = C_of_R r * Build_C (cos t) (sin t).
  Proof. unfold Ccircle. cring_paths. Qed.

  Lemma Ccircle_scale_neq_0 `{lem : ExcludedMiddle} `{ua : Univalence}
    (r t : R) (hr : 0 < r) : C_of_R r * Build_C (cos t) (sin t) <> 0.
  Proof.
    refine (decfield_mult_nonzero _ _ _ (Cunit_neq_0 t)).
    intro e. pose proof (ap Re e) as e'. cbn in e'. rewrite e' in hr. exact (Rlt_irrefl _ hr).
  Qed.

  (** The integrand is [i] at every [t]. *)
  Lemma Ccircle_integrand `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (r t : R) (hr : 0 < r)
    : / (Ccircle c r t - c) * Ccircle' r t = Ci.
  Proof.
    pose proof (Ccircle_scale_neq_0 r t hr) as nw.
    pose proof (Ccircle_sub c r t) as e1.
    assert (e2 : Ccircle' r t = C_of_R r * Build_C (cos t) (sin t) * Ci)
      by (apply path_C; cbn; cring_paths).
    rewrite e1, e2. pose proof (decfield_mult_inv _ nw) as ew.
    set (w := C_of_R r * Build_C (cos t) (sin t)) in *.
    transitivity ((w * / w) * Ci); [cring_paths | rewrite ew; cring_paths].
  Qed.

  Theorem Ccircle_integral_inv `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : C) (r : R) (hr : 0 < r)
    : has_path_integral (fun z => / (z - c)) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
        (C_of_R (2 * pi) * Ci).
  Proof.
    pose proof (C_has_integral_const Ci 0 (2 * pi) two_pi_nonneg) as H0.
    assert (e : Ci * C_of_R (2 * pi - 0) = C_of_R (2 * pi) * Ci)
      by (apply path_C; cbn; cring_paths).
    rewrite e in H0.
    exact (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => (Ccircle_integrand c r t hr)^) H0).
  Qed.

  (** * 5. No primitive *)

  Lemma Cinv_sub_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
    (c z : C) (n : z - c <> 0) : C_continuous_at (fun w => / (w - c)) z.
  Proof.
    pose proof (C_derivable_pt_lim_minus _ _ z _ _ (C_derivable_pt_lim_id z)
                  (C_derivable_pt_lim_const c z)) as d.
    exact (C_derivable_continuous _ z _ (C_derivable_pt_lim_inv _ z _ n d)).
  Qed.

  Theorem Ccircle_inv_no_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : C) (r : R) (hr : 0 < r) (F : C -> C)
    (hF : forall t, 0 ≤ t -> t ≤ 2 * pi
          -> C_derivable_pt_lim F (Ccircle c r t) (/ (Ccircle c r t - c)))
    : Empty.
  Proof.
    assert (hf : forall t, 0 ≤ t -> t ≤ 2 * pi
                 -> C_continuous_at (fun z => / (z - c)) (Ccircle c r t)).
    { intros t _ _. apply Cinv_sub_continuous. rewrite Ccircle_sub.
      exact (Ccircle_scale_neq_0 r t hr). }
    pose proof (path_integral_primitive_closed F (fun z => / (z - c)) _ _ 0 (2 * pi) nil
                  (Ccircle_piecewise c r) (Ccircle_closed c r) hF hf) as P.
    pose proof (ap Im (C_has_integral_unique _ _ _ _ _ P (Ccircle_integral_inv c r hr))) as e.
    assert (e' : (0 : R) = 2 * pi) by (refine (e @ _); cbn; cring_paths).
    pose proof pi_pos. pose proof Rlt_0_1.
    assert (p2 : 0 < 2 * pi) by linarith.
    rewrite <- e' in p2. exact (Rlt_irrefl _ p2).
  Qed.
End Circle.
