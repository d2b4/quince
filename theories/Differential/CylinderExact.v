(** The two restrictions of a closed form on a cylinder differ by an exact form.
    For a closed [η] on [U × R], [d (κ η) = i₁* η - i₀* η] on [U], where
    [iₑ x = (x, e)]: closedness turns the [t]-derivative of [η] into the integrand
    of [d (κ η)] ([cyl_closed_identity]), and the fundamental theorem of calculus
    finishes ([cyl_ftc]). So the difference is exact ([cylinder_exact]), in degree
    [0] because it vanishes.

    Original, over [Differential/CylinderOp] and [Poincare]. Sjamaar, *Manifolds
    and Differential Forms*, revised edition (2017), Lemma 10.7 (p. 128),
    [i₁* - i₀* = κ d + d κ], taken here for closed forms only, with the computation
    in coordinates worked out here.

    Contents:
    1. Along the segment
    2. The two restrictions differ by an exact form

    Layer: Differential.
    Dependencies: CylinderOp, CylinderSmooth, ClosedForms, Poincare, ExtDerivExpand,
    Forms, ExtDeriv, FormPartials, Pullback, ChartExtDeriv, VecPrepend; Tensor
    WedgeOne; Analysis CylinderIntegral, Derivatives, ChainRule, Integral,
    IntegralLinear, IntegralRel, FTC, OpenVec, ContinuityVec; Combinatorics ListSum;
    Algebra Module, FreeModule, MatrixRing; Numbers Linarith; Reals Axioms, Ring,
    Pow; Hierarchy List, FinSets, Operations, Notations; HoTT Basics, Types,
    Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations.
From Quince.Reals Require Import Axioms Ring Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule MatrixRing.
From Quince.Tensor Require Import WedgeOne.
From Quince.Analysis Require Import Derivatives ChainRule Integral IntegralLinear IntegralRel FTC
  OpenVec ContinuityVec CylinderIntegral.
From Quince.Differential Require Import Forms ExtDeriv FormPartials Pullback ChartExtDeriv VecPrepend
  ExtDerivExpand Poincare ClosedForms CylinderSmooth CylinderOp.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Along the segment *)

Section Segment.

  Context `{ExcludedMiddle} `{Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (eta : form n.+1 k) (he : IsSmoothFormOn (cyl_over U) eta).

  Local Notation D := (fun i => form_family (cyl_over U) (isopenvec_cyl_over U oU) eta (snd he) [i]).

  (** Along the segment over [x], [η]'s coefficient has derivative [∂ₜ η]. *)
  Lemma cyl_last_deriv (x : fvec (R := R) n) (ux : U x) (u : Fin k -> fvec (R := R) n.+1) (t : R)
    : derivable_pt_lim (fun s => eta (cyl_point x s) u) t (D (inr tt) (cyl_point x t) u).
  Proof.
    set (q := cyl_point x t).
    pose proof (isformderivon_form_family (cyl_over U) (isopenvec_cyl_over U oU) eta he q ux u
                  (inr tt)) as r.
    assert (key : forall s, cyl_point x s = q + scalar (s - t) (fbasis n.+1 (inr tt))).
    { intro s. rewrite fbasis_cyl_last. apply path_forall; intros [l | []].
      - change (x l = x l + (s - t) * 0). ring_paths.
      - change (s = t + (s - t) * 1). ring_paths. }
    assert (hf : derivable_pt_lim (fun s => s - t) t 1).
    { pose proof (derivable_pt_lim_minus _ _ t _ _ (derivable_pt_lim_id t)
                    (derivable_pt_lim_const t t)) as e.
      refine (transport (derivable_pt_lim _ t) _ e). ring_paths. }
    assert (hg : derivable_pt_lim (fun s => eta (q + scalar s (fbasis n.+1 (inr tt))) u) (t - t)
                   (D (inr tt) q u)).
    { refine (transport (fun z => derivable_pt_lim _ z _) _ r). ring_paths. }
    pose proof (derivable_pt_lim_comp _ _ t _ _ hf hg) as e.
    refine (transport (fun F => derivable_pt_lim F t _) (path_forall _ _ (fun s => _))
              (transport (derivable_pt_lim _ t) _ e)).
    - cbn beta. rewrite <- key. reflexivity.
    - change (D (inr tt) q u * 1 = D (inr tt) q u). ring_paths.
  Qed.

  Lemma cyl_last_integrable (x : fvec (R := R) n) (ux : U x) (u : Fin k -> fvec (R := R) n.+1)
    : Riemann_integrable (fun t => D (inr tt) (cyl_point x t) u) 0 1.
  Proof.
    refine (cyl_integrable U _ (fun z uz => _) x ux).
    exact (continuous_at_vec_coord (cyl_gradient U oU (fun y => eta y u) (snd he u)) z (inr tt)
             (cyl_gradient_continuous U oU _ (snd he u) z uz)).
  Qed.

  (** The fundamental theorem along the segment. *)
  Lemma cyl_ftc (x : fvec (R := R) n) (ux : U x) (u : Fin k -> fvec (R := R) n.+1)
    : is_integral (fun t => D (inr tt) (cyl_point x t) u) 0 1
        (eta (cyl_point x 1) u - eta (cyl_point x 0) u).
  Proof.
    pose proof (cyl_last_integrable x ux u) as p.
    refine (transport (is_integral _ 0 1) _ (RiemannInt_is_integral _ 0 1 p)).
    exact (FTC_Riemann (fun s => eta (cyl_point x s) u) _ 0 1 p
             (fun t _ _ => cyl_last_deriv x ux u t)).
  Qed.

End Segment.

(** * 2. The two restrictions differ by an exact form *)

Section Exact.

  Context `{ExcludedMiddle} `{Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U).

  Local Notation oC := (isopenvec_cyl_over U oU).

  (** Closedness in degree [k + 1]: [∂ₜ η] on [v] in [Rⁿ] is the sum of the
      partials along [Rⁿ] with [∂/∂t] put in the first slot. *)
  Lemma cyl_closed_identity {k : nat} (eta : form n.+1 k.+1) (he : IsSmoothFormOn (cyl_over U) eta)
    (ce : IsClosedOn (cyl_over U) eta) (z : fvec (R := R) n.+1) (uz : cyl_over U z)
    (v : Fin k.+1 -> fvec (R := R) n)
    : form_family (cyl_over U) oC eta (snd he) [inr tt] z (fun i => matrix_apply cyl_jacobian (v i))
      = sum_fin k.+1 (fun i => pow (-1) (fin_to_nat i) * sum_fin n (fun q => v i q
          * form_family (cyl_over U) oC eta (snd he) [inl q] z
              (cyl_slot (fun r => v (fskip k i r))))).
  Proof.
    set (P := form_family (cyl_over U) oC eta (snd he)).
    set (v' := fun i => matrix_apply cyl_jacobian (v i)).
    pose proof (ap10 (ce _ (isformderivon_form_family (cyl_over U) oC eta he) z uz)
                  (fprepend (fbasis n.+1 (inr tt)) v')) as e0. cbn beta in e0.
    rewrite (ext_deriv_prepend (cyl_over U) (fun j => P [j])
               (fun j => isformon_partials (cyl_over U) oC 1%nat eta P (fst he)
                           (isformpartialson_form_family (cyl_over U) oC eta (snd he) 1%nat) [j] _)
               z uz (fbasis n.+1 (inr tt)) v') in e0.
    rewrite (sum_fbasis_last (fun j => P [j] z v')) in e0.
    assert (eT : sum_fin k.+1 (fun i => pow (-1) (fin_to_nat i) * sum_fin n.+1 (fun j => v' i j
                   * P [j] z (fprepend (fbasis n.+1 (inr tt)) (fun q => v' (fskip k i q)))))
                 = sum_fin k.+1 (fun i => pow (-1) (fin_to_nat i) * sum_fin n (fun q => v i q
                     * P [inl q] z (cyl_slot (fun r => v (fskip k i r)))))).
    { apply sum_fin_ext; intro i. apply ap.
      exact (sum_cyl_vec (v i)
               (fun j => P [j] z (fprepend (fbasis n.+1 (inr tt)) (fun q => v' (fskip k i q))))). }
    rewrite eT in e0.
    set (S := P [inr tt] z v') in *.
    set (T := sum_fin k.+1 _) in *.
    refine (_ @ ap (fun a => a + T) e0 @ _).
    - change (S = (S + - T) + T). ring_paths.
    - change (0 + T = T). ring_paths.
  Qed.

  (** [d (κ η) = ins₁* η - ins₀* η] for a closed [η], whichever [κ η] and whichever
      first partials of it are given. *)
  Theorem cylinder_op_deriv {k : nat} (eta : form n.+1 k.+1) (he : IsSmoothFormOn (cyl_over U) eta)
    (ce : IsClosedOn (cyl_over U) eta) (kap : form n k) (hk : IsCylinderOp U eta kap)
    (Dk : Fin n -> form n k) (hD : IsFormDerivOn U kap Dk) (x : fvec (R := R) n) (ux : U x)
    : ext_deriv Dk x
      = form_sub (pullback (fun x => cyl_point x 1) (fun _ => cyl_jacobian) eta)
          (pullback (fun x => cyl_point x 0) (fun _ => cyl_jacobian) eta) x.
  Proof.
    assert (h01 : (0 : R) ≤ 1) by linarith.
    pose proof (issmoothformon_cyl_op U oU eta he kap hk) as sk.
    set (Q := form_family U oU kap (snd sk)).
    assert (hQ : IsFormDerivOn U kap (fun j => Q [j])) by exact (isformderivon_form_family U oU kap sk).
    rewrite (ext_deriv_unique U oU kap kap (fun _ _ _ => idpath) Dk _ hD hQ x ux).
    apply path_forall; intro v.
    rewrite (ext_deriv_expand U (fun j => Q [j])
               (fun j => isformon_partials U oU 1%nat kap Q (fst sk)
                           (isformpartialson_form_family U oU kap (snd sk) 1%nat) [j] _) x ux v).
    set (P := form_family (cyl_over U) oC eta (snd he)).
    (** [d (κ η) x v] is the integral of a sum over the partials along [Rⁿ]. *)
    pose proof (fun i j => cyl_integrable U (fun z => P [inl j] z (cyl_slot (fun r => v (fskip k i r))))
                  (fun z uz => continuous_at_vec_coord
                     (cyl_gradient U oU (fun y => eta y (cyl_slot (fun r => v (fskip k i r)))) (snd he _))
                     z (inl j) (cyl_gradient_continuous U oU _ (snd he _) z uz)) x ux) as pI.
    pose proof (fun i => is_integral_sum_fin n
       (fun j t => v i j * P [inl j] (cyl_point x t) (cyl_slot (fun r => v (fskip k i r)))) 0 1
       (fun j => v i j * Q [j] x (fun r => v (fskip k i r))) h01
       (fun j => Riemann_integrable_scal _ _ 0 1 (pI i j))
       (fun j => is_integral_scal _ _ 0 1 _ (pI i j)
                   (cyl_op_partial_value U oU eta he kap hk _ hQ x ux _ j))) as inner.
    destruct (is_integral_sum_fin k.+1
       (fun i t => pow (-1) (fin_to_nat i) * sum_fin n (fun j => v i j
          * P [inl j] (cyl_point x t) (cyl_slot (fun r => v (fskip k i r))))) 0 1
       (fun i => pow (-1) (fin_to_nat i) * sum_fin n (fun j => v i j * Q [j] x (fun r => v (fskip k i r))))
       h01 (fun i => Riemann_integrable_scal _ _ 0 1 (fst (inner i)))
       (fun i => is_integral_scal _ _ 0 1 _ (fst (inner i)) (snd (inner i)))) as [pA hA].
    (** By closedness that integrand is [∂ₜ η], whose integral is the difference. *)
    set (u := fun i => matrix_apply cyl_jacobian (v i)).
    pose proof (cyl_last_integrable U oU eta he x ux u) as pl.
    refine (is_integral_unique _ 0 1 _ _ pl (is_integral_ext_on _ _ 0 1 _ pA pl _ hA)
              (cyl_ftc U oU eta he x ux u)).
    intros t _ _. exact (cyl_closed_identity eta he ce (cyl_point x t) ux v)^.
  Qed.

  Theorem cylinder_exact {k : nat} (eta : form n.+1 k) (he : IsSmoothFormOn (cyl_over U) eta)
    (ce : IsClosedOn (cyl_over U) eta)
    : IsExactOn U (form_sub (pullback (fun x => cyl_point x 1) (fun _ => cyl_jacobian) eta)
                    (pullback (fun x => cyl_point x 0) (fun _ => cyl_jacobian) eta)).
  Proof.
    assert (h01 : (0 : R) ≤ 1) by linarith.
    destruct k as [| k].
    - intros x ux. apply path_forall; intro v.
      set (u := fun i => matrix_apply cyl_jacobian (v i)).
      change (eta (cyl_point x 1) u - eta (cyl_point x 0) u = 0).
      pose proof (cyl_last_integrable U oU eta he x ux u) as p.
      refine (is_integral_unique _ 0 1 _ _ p (cyl_ftc U oU eta he x ux u) _).
      refine (is_integral_ext_on _ _ 0 1 _ (Riemann_integrable_const 0 0 1 h01) p _ is_integral_zero).
      intros t _ _.
      pose proof (ap10 (ce _ (isformderivon_form_family (cyl_over U) oC eta he) (cyl_point x t) ux)
                    (fun _ => fbasis n.+1 (inr tt))) as e0.
      rewrite ext_deriv_zero_form in e0. cbn beta in e0.
      rewrite (sum_fbasis_last (fun j => form_family (cyl_over U) oC eta (snd he) [j] (cyl_point x t)
                                           (fun i => Empty_rec i))) in e0.
      refine (e0^ @ _). apply ap. apply path_forall; intros [].
    - destruct (cyl_op_exists U oU eta he) as [kap hk].
      exact (tr (kap; (issmoothformon_cyl_op U oU eta he kap hk,
                       fun Dk hD x ux => cylinder_op_deriv eta he ce kap hk Dk hD x ux))).
  Qed.

End Exact.
