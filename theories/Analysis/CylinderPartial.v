(** The partials of an integral over the segments of a cylinder. For [c] with
    continuous partials on [U × R], the partial along [j] of [K x = ∫₀¹ c (x, t) dt]
    is the integral of [∂ⱼ c] ([cylinder_partial]): differentiation under the
    integral, with the parameter clamped so that every slice is integrable.

    Original, as Analysis/RadialIntegral's [radial_partial]; for Sjamaar's cylinder
    operator, *Manifolds and Differential Forms*, revised edition (2017), p. 128.

    Layer: Analysis.
    Dependencies: CylinderIntegral, Derivatives, ChainRule, Integral, IntegralRel,
    IntegralContinuous, ParamContinuity, ParamDerivative, JointContinuity,
    JointContinuityVec, FrechetDerivative, ContinuityVec, OpenVec, OpenSubsets,
    PartialIncrement; LinearAlgebra DotProduct; Algebra Module, FreeModule; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs, AbsTriangle,
    Dist, MinMax; Hierarchy FinSets, Operations, Notations; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives ChainRule Integral IntegralLinear IntegralRel
  IntegralContinuous ParamContinuity ParamDerivative JointContinuity JointContinuityVec
  FrechetDerivative ContinuityVec OpenVec OpenSubsets PartialIncrement CylinderIntegral.

Local Open Scope hierarchy_scope.

Section Partial.

  Context `{ExcludedMiddle} `{Funext} {n : nat} (U : fvec (R := R) n -> HProp).

  (** For [c] with continuous partials [Dc] on the cylinder, and [Kc] its
      integral over the segment at each point of [U], the partial of [Kc] along
      [j] at [x] is the integral of [∂ⱼ c]. *)
  Theorem cylinder_partial (oU : IsOpenVec U) (c : fvec (R := R) n.+1 -> R)
    (Dc : fvec (R := R) n.+1 -> fvec (R := R) n.+1)
    (hD : forall z, cyl_over U z -> forall j, rpartial c z j (Dc z j))
    (hcD : forall z, cyl_over U z -> continuous_at_vec Dc z) (Kc : fvec (R := R) n -> R)
    (hK : forall y, U y -> is_integral (fun t => c (cyl_point y t)) 0 1 (Kc y))
    (x : fvec (R := R) n) (ux : U x) (j : Fin n) (I : R)
    (hI : is_integral (fun t => Dc (cyl_point x t) (inl j)) 0 1 I)
    : rpartial Kc x j I.
  Proof.
    pose proof (isopenvec_cyl_over U oU) as oC.
    pose proof (fun y uy => continuous_of_partials_on (cyl_over U) oC (fun z (_ : Fin 1) => c z)
                   (fun z _ l => Dc z l) (fun z uz _ l => hD z uz l) (fun z uz _ => hcD z uz) y uy)
      as cc.
    refine (Trunc_rec _ (oU x ux)). intros [r [pr hr]].
    (** The steps [s eⱼ] with [|s| < rho] stay in [U]. *)
    set (rho := Rmin 1 r).
    assert (prho : 0 < rho) by exact (Rmin_pos _ _ Rlt_0_1 pr).
    assert (uball : forall s, Rabs s < rho -> U (x + scalar s (fbasis n j))).
    { intros s hs. apply hr. rewrite dot_scalar_basis.
      pose proof (Rabs_pos s) as h0. pose proof (Rmin_l 1 r) as h1. pose proof (Rmin_r 1 r) as h2.
      pose proof (Rle_abs (s * s)) as e0. rewrite Rabs_mult in e0. unfold rho in hs.
      assert (e1 : Rabs s * Rabs s ≤ Rabs s * 1)
        by (apply Rmult_le_compat_l; [exact h0 | linarith]).
      assert (e2 : Rabs s * 1 = Rabs s) by ring_paths. linarith. }
    (** Clamping the parameter makes every slice integrable, as
        [param_derivative] asks; near [0] the clamp is the identity. *)
    assert (ph : 0 < rho / 2) by (apply Rdiv_pos; [exact prho | linarith]).
    set (cl := fun s => clamp (- (rho / 2)) (rho / 2) s).
    assert (hcl : forall s, Rabs (cl s) < rho).
    { intro s. assert (lh : - (rho / 2) ≤ rho / 2) by linarith.
      pose proof (clamp_lo (- (rho / 2)) (rho / 2) s). pose proof (clamp_hi _ _ s lh).
      refine (Rle_lt_trans _ (rho / 2) _ (Rabs_le _ _ _ _) _); unfold cl; linarith. }
    assert (hcl' : forall s, Rabs s < rho / 2 -> cl s = s).
    { intros s hs. destruct (Rabs_def2 _ _ hs) as [a b]. apply clamp_id; linarith. }
    set (F := fun s t => c (cyl_point (x + scalar (cl s) (fbasis n j)) t)).
    set (g := fun s t => Dc (cyl_point (x + scalar s (fbasis n j)) t) (inl j)).
    pose proof (fun s => cyl_integrable U c cc _ (uball _ (hcl s))) as pf.
    (** The slices' derivatives: the step [s eⱼ] moves the point by [s eⱼ]. *)
    assert (hd : forall t s, 0 ≤ t -> t ≤ 1 -> Rdist s 0 < rho / 2
                 -> derivable_pt_lim (fun s' => F s' t) s (g s t)).
    { intros t s h0 h1 hs. rewrite Rdist_0_r in hs.
      assert (hs' : Rabs s < rho) by linarith.
      set (q := cyl_point (x + scalar s (fbasis n j)) t).
      assert (uq : cyl_over U q) by exact (uball s hs').
      assert (key : forall s', cyl_point (x + scalar s' (fbasis n j)) t
                               = q + scalar (s' - s) (fbasis n.+1 (inl j))).
      { intro s'. rewrite fbasis_cyl_inl. apply path_forall; intros [l | []].
        - change (x l + s' * fbasis n j l
                  = (x l + s * fbasis n j l) + (s' - s) * fbasis n j l). ring_paths.
        - change (t = t + (s' - s) * 0). ring_paths. }
      assert (hf : derivable_pt_lim (fun s' => s' - s) s 1).
      { pose proof (derivable_pt_lim_minus _ _ s _ _ (derivable_pt_lim_id s)
                      (derivable_pt_lim_const s s)) as e.
        refine (transport (derivable_pt_lim _ s) _ e). ring_paths. }
      assert (hg : derivable_pt_lim (fun u => c (q + scalar u (fbasis n.+1 (inl j)))) (s - s)
                     (Dc q (inl j))).
      { refine (transport (fun z => derivable_pt_lim _ z _) _ (hD q uq (inl j))). ring_paths. }
      pose proof (derivable_pt_lim_comp _ _ s _ _ hf hg) as e.
      assert (pd : 0 < rho / 2 - Rabs s) by linarith.
      refine (derivable_pt_lim_local _ _ s _ _ pd _ (transport (derivable_pt_lim _ s) _ e)).
      - intros s' hs2. unfold F. rewrite hcl'.
        + cbn beta. rewrite key. reflexivity.
        + pose proof (Rabs_triang (s' - s) s) as tr.
          assert (es : s' - s + s = s') by ring_paths. rewrite es in tr.
          change (Rabs (s' - s) < rho / 2 - Rabs s) in hs2. linarith.
      - unfold g. fold q. change (Dc q (inl j) * 1 = Dc q (inl j)). ring_paths. }
    (** The derivative is jointly continuous. *)
    assert (hg2 : forall t, 0 ≤ t -> t ≤ 1 -> cont2_at g 0 t).
    { intros t h0 h1. unfold g.
      refine (cont2_compose_vec (fun z => Dc z (inl j))
                (fun s t => cyl_point (x + scalar s (fbasis n j)) t) 0 t _ _).
      - intros [l | []].
        + change (cont2_at (fun s _ => x l + s * fbasis n j l) 0 t).
          exact (cont2_plus _ _ 0 t (cont2_const _ 0 t)
                   (cont2_mult _ _ 0 t (cont2_fst 0 t) (cont2_const _ 0 t))).
        + exact (cont2_snd 0 t).
      - refine (continuous_at_vec_coord Dc _ (inl j) (hcD _ (uball 0 _))).
        rewrite Rabs_R0. exact prho. }
    assert (pg : Riemann_integrable (g 0) 0 1).
    { refine (continuity_implies_RiemannInt _ 0 1 _
                (fun t h0 h1 => cont2_slice_snd g 0 t (hg2 t h0 h1))).
      linarith. }
    assert (cd : (0 : R) ≤ 1) by linarith.
    pose proof (param_derivative F g 0 1 0 (rho / 2) cd ph hd hg2 pf pg) as hp.
    assert (x00 : x + scalar 0 (fbasis n j) = x)
      by (apply path_forall; intro i; change (x i + 0 * fbasis n j i = x i); ring_paths).
    assert (eI : RiemannInt (g 0) 0 1 pg = I).
    { refine (RiemannInt_unique _ 0 1 I pg (is_integral_ext _ _ 0 1 I _ hI)).
      intro t. unfold g. rewrite x00. reflexivity. }
    rewrite eI in hp.
    (** Near [0] the clamped integrals are [Kc]'s values. *)
    refine (derivable_pt_lim_local _ _ 0 I (rho / 2) ph _ hp).
    intros s hs. rewrite Rdist_0_r in hs.
    refine (RiemannInt_unique _ 0 1 _ (pf s) (is_integral_ext _ _ 0 1 _ _
              (hK _ (uball s ltac:(linarith))))).
    intro t. unfold F. rewrite (hcl' s hs). reflexivity.
  Qed.

End Partial.
