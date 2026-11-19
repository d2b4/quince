(** The action is Fréchet differentiable on [C¹ [a, b]], and its derivative is the first
    variation. For a Lagrangian [L x u z] differentiable in its two last slots with partials
    [L_y], [L_z] ([HasDeriv2]), and with [L], [L_y], [L_z] jointly continuous ([cont3_at]), the
    action [J y = ∫ₐᵇ L (x, y, y')] of a curve [y] of [C1ab a b] ([c1_action]) has at [y] the
    Fréchet derivative [η ↦ ∫ₐᵇ (L_y η + L_z η')] ([first_var], [action_fderiv]), for the norm
    [max |y| + max |y'|] of Differential/C1Interval (Liberzon (2.14)).

    With [δ] from [uniform_along] (Differential/LagrangianUniform) for [L_y] and [L_z] along
    [(y, y')], the error of [J] at [y + η], for [‖η‖ < δ], is the integral of an error bounded
    at each [x] by [ε (|η x| + |η' x|) ≤ ε ‖η‖] ([increment_line], [c1_sum_le_norm]). The
    pointwise [HasDeriv2] alone would not do: the radius must not depend on [x].

    The first variation is bounded linear, with constant
    [(max |L_y (x, y, y')| + max |L_z (x, y, y')|) (b - a)] ([isboundedlinear_first_var]), and
    by Differential/Gateaux it is so the Gâteaux derivative of the action ([action_gateaux]).
    Excluded middle enters through section 5's integral and through [C1ab]'s norm, as a section
    hypothesis.

    Original; the space, the first variation and its formula as in D. Liberzon, *Calculus of
    Variations and Optimal Control Theory*, the author's preliminary copy of the Princeton book,
    1.3.1, pp. 14–15, 1.3.2, pp. 16–17, and 2.3.1, (2.14), p. 29, read in the author's PDF
    (dated August 9, 2011) on 2026-11-07. [action_fderiv] is the first part of Exercise 2.3, p.
    29: (2.14) is the first variation in the sense of (1.38), p. 17, for the [1]-norm, here for
    [n = 1].

    Contents:
    1. The action and the first variation on [C¹ [a, b]]
    2. The Fréchet derivative of the action
    3. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle
  MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Analysis Require Import Continuity Derivatives ExtremeValue Integral
  IntegralLinear IntegralContinuous ParamContinuity.
From Quince.Topology Require Import IntervalSup.
From Quince.Functional Require Import Normed BoundedLinear.
From Quince.Differential Require Import FDeriv Gateaux Lagrangian LagrangianUniform C1Interval
  C1Complete.
Local Open Scope hierarchy_scope.

(** * 1. The action and the first variation on [C¹ [a, b]] *)

Section Action.

  Context `{Funext} (a b : R) (hab : a ≤ b).

  Local Notation nrm := (c1_norm a b hab).

  Lemma c1_fun_cont `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : C1ab a b) (x : R) : continuity_pt (c1_fun u) x.
  Proof. exact (derivable_continuous_pt _ x _ (fst (fst u.2) x)). Qed.

  Lemma c1_der_cont `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : C1ab a b) (x : R) : continuity_pt (c1_der u) x.
  Proof. exact (snd (fst u.2) x). Qed.

  (** On [[a, b]], [|u x| + |u' x|] is at most the norm. *)
  Lemma c1_sum_le_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : C1ab a b) (x : R) (x1 : a ≤ x) (x2 : x ≤ b)
    : Rabs (c1_fun u x) + Rabs (c1_der u x) ≤ nrm u.
  Proof.
    unfold c1_norm.
    match goal with |- _ ≤ sup_abs ?f _ _ _ ?h1 + sup_abs ?g _ _ _ ?h2 =>
      pose proof (sup_abs_ge f a b hab h1 x x1 x2); pose proof (sup_abs_ge g a b hab h2 x x1 x2)
    end.
    linarith.
  Qed.

  (** A function of [(x, u, u')] along [u] is integrable. *)
  Definition along_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
      (F : R -> R -> R -> R) (hF : forall x u z, cont3_at F x u z)
    (u : C1ab a b) : Riemann_integrable (fun x => F x (c1_fun u x) (c1_der u x)) a b
    := continuity_implies_RiemannInt _ a b hab
         (fun x _ _ => continuity_along F hF (c1_fun u) (c1_der u) x (c1_fun_cont u x)
                         (c1_der_cont u x)).

  Context (Lag Ly Lz : R -> R -> R -> R).

  (** The action of [u]. *)
  Definition c1_action `{lem : ExcludedMiddle} `{ua : Univalence}
      (hLc : forall x u z, cont3_at Lag x u z) (u : C1ab a b) : R
    := action Lag a b (c1_fun u) (c1_der u) (along_integrable Lag hLc u).

  (** The integrand of the first variation at [y] in the direction [η]. *)
  Definition var_integrand `{lem : ExcludedMiddle} `{ua : Univalence} (y eta : C1ab a b) (x : R) : R
    := Ly x (c1_fun y x) (c1_der y x) * c1_fun eta x
       + Lz x (c1_fun y x) (c1_der y x) * c1_der eta x.

  Lemma var_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
      (hLy : forall x u z, cont3_at Ly x u z) (hLz : forall x u z, cont3_at Lz x u z)
      (y eta : C1ab a b) : Riemann_integrable (var_integrand y eta) a b.
  Proof.
    refine (continuity_implies_RiemannInt _ a b hab (fun x _ _ => _)).
    refine (continuity_pt_plus _ _ x (continuity_pt_mult _ _ x _ (c1_fun_cont eta x))
              (continuity_pt_mult _ _ x _ (c1_der_cont eta x))).
    - exact (continuity_along Ly hLy _ _ x (c1_fun_cont y x) (c1_der_cont y x)).
    - exact (continuity_along Lz hLz _ _ x (c1_fun_cont y x) (c1_der_cont y x)).
  Qed.

  (** The first variation of the action at [y]: [η ↦ ∫ₐᵇ (L_y η + L_z η')]. *)
  Definition first_var `{lem : ExcludedMiddle} `{ua : Univalence}
      (hLy : forall x u z, cont3_at Ly x u z) (hLz : forall x u z, cont3_at Lz x u z)
      (y eta : C1ab a b) : R
    := RiemannInt (var_integrand y eta) a b (var_integrable hLy hLz y eta).

  Global Instance ismodulehom_first_var `{lem : ExcludedMiddle} `{ua : Univalence}
      (hLy : forall x u z, cont3_at Ly x u z) (hLz : forall x u z, cont3_at Lz x u z)
      (y : C1ab a b) : IsModuleHom (R := R) (first_var hLy hLz y).
  Proof.
    split.
    - intros u v. unfold first_var.
      assert (X : forall x, var_integrand y (u + v) x = var_integrand y u x + var_integrand y v x)
        by (intro x; unfold var_integrand; cbn; cring_paths).
      rewrite (RiemannInt_ext _ _ a b _
                 (Riemann_integrable_plus _ _ a b (var_integrable hLy hLz y u) (var_integrable hLy hLz y v)) X).
      exact (RiemannInt_plus _ _ a b _ _ _).
    - intros r u. unfold first_var.
      assert (X : forall x, var_integrand y (scalar r u) x = r * var_integrand y u x)
        by (intro x; unfold var_integrand; cbn; cring_paths).
      rewrite (RiemannInt_ext _ _ a b _ (Riemann_integrable_scal r _ a b (var_integrable hLy hLz y u)) X).
      exact (RiemannInt_scal r _ a b _ _).
  Qed.

  Global Instance isboundedlinear_first_var `{lem : ExcludedMiddle} `{ua : Univalence}
      (hLy : forall x u z, cont3_at Ly x u z) (hLz : forall x u z, cont3_at Lz x u z) (y : C1ab a b)
    : IsBoundedLinear (K := R) nrm Rabs (first_var hLy hLz y).
  Proof.
    split; [exact _ |].
    assert (c1 : continuous_on (fun x => Ly x (c1_fun y x) (c1_der y x)) a b)
      by exact (fun x _ _ => continuity_along Ly hLy _ _ x (c1_fun_cont y x) (c1_der_cont y x)).
    assert (c2 : continuous_on (fun x => Lz x (c1_fun y x) (c1_der y x)) a b)
      by exact (fun x _ _ => continuity_along Lz hLz _ _ x (c1_fun_cont y x) (c1_der_cont y x)).
    pose proof (sup_abs_nonneg _ a b hab c1) as n1. pose proof (sup_abs_nonneg _ a b hab c2) as n2.
    pose proof (sup_abs_ge _ a b hab c1) as b1. pose proof (sup_abs_ge _ a b hab c2) as b2.
    set (M1 := sup_abs _ a b hab c1) in *. set (M2 := sup_abs _ a b hab c2) in *.
    apply tr. exists ((M1 + M2) * (b - a)).
    refine (Rmult_le_pos (M1 + M2) (b - a) ltac:(linarith) ltac:(linarith), fun v => _).
    pose proof (normed_nonneg (abs := Rabs) (nrm := nrm) v) as nv.
    assert (E : (M1 + M2) * nrm v * (b - a) = (M1 + M2) * (b - a) * nrm v) by cring_paths.
    refine (Rle_trans _ _ _ (RiemannInt_abs_bound _ a b ((M1 + M2) * nrm v) _ (fun x x1 x2 => _))
              (Rle_of_eq _ _ E)).
    unfold var_integrand.
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _). rewrite !Rabs_mult.
    pose proof (b1 x x1 x2) as l1. pose proof (b2 x x1 x2) as l2. cbv beta in l1, l2.
    pose proof (c1_fun_le_norm a b hab v x x1 x2) as v1.
    pose proof (c1_der_le_norm a b hab v x) as v2.
    pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos (c1_fun v x)) l1).
    pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos (c1_der v x)) l2).
    pose proof (Rmult_le_compat_l _ _ _ n1 v1). pose proof (Rmult_le_compat_l _ _ _ n2 v2).
    assert (E' : (M1 + M2) * nrm v = M1 * nrm v + M2 * nrm v) by cring_paths.
    rewrite E'. linarith.
  Qed.

  (** * 2. The Fréchet derivative of the action *)

  Theorem action_fderiv `{lem : ExcludedMiddle} `{ua : Univalence}
      (hL : forall x u z, HasDeriv2 (Lag x) u z (Ly x u z) (Lz x u z))
      (hLc : forall x u z, cont3_at Lag x u z) (hLy : forall x u z, cont3_at Ly x u z)
      (hLz : forall x u z, cont3_at Lz x u z)
      (y : C1ab a b) : HasFDerivAt nrm Rabs (c1_action hLc) y (first_var hLy hLz y).
  Proof.
    split; [exact _ |].
    intros eps he.
    assert (pl : 0 < b - a + 1) by linarith.
    pose proof (Rdiv_pos _ _ he pl) as pe.
    set (e := eps / (b - a + 1)) in *.
    refine (Trunc_rec _ (uniform_along Ly hLy (c1_fun y) (c1_der y) (c1_fun_cont y)
                           (c1_der_cont y) a b e pe)). intros [d1 [pd1 h1]].
    refine (Trunc_rec _ (uniform_along Lz hLz (c1_fun y) (c1_der y) (c1_fun_cont y)
                           (c1_der_cont y) a b e pe)). intros [d2 [pd2 h2]].
    apply tr. exists (Rmin d1 d2). refine (Rmin_pos _ _ pd1 pd2, fun eta heta => _).
    pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2).
    pose proof (normed_nonneg (abs := Rabs) (nrm := nrm) eta) as nv.
    pose (rem := fun x => Lag x (c1_fun y x + c1_fun eta x) (c1_der y x + c1_der eta x)
                         - Lag x (c1_fun y x) (c1_der y x) - var_integrand y eta x).
    pose proof (Riemann_integrable_minus _ _ a b (along_integrable Lag hLc (y + eta))
                  (along_integrable Lag hLc y)) as p2.
    pose proof (Riemann_integrable_minus _ _ a b p2 (var_integrable hLy hLz y eta)) as pr.
    assert (E : fremainder (c1_action hLc) y (first_var hLy hLz y) eta = RiemannInt rem a b pr).
    { unfold fremainder, c1_action, action, first_var, rem.
      rewrite (RiemannInt_minus _ _ a b p2 (var_integrable hLy hLz y eta) pr).
      rewrite (RiemannInt_minus _ _ a b (along_integrable Lag hLc (y + eta))
                 (along_integrable Lag hLc y) p2).
      reflexivity. }
    rewrite E.
    refine (Rle_trans _ _ _ (RiemannInt_abs_bound rem a b (e * nrm eta) pr (fun x x1 x2 => _)) _).
    - pose proof (c1_sum_le_norm eta x x1 x2) as s.
      pose proof (Rabs_pos (c1_fun eta x)). pose proof (Rabs_pos (c1_der eta x)).
      assert (th : forall d, Rmin d1 d2 ≤ d -> forall t, 0 ≤ t -> t ≤ 1 -> forall w,
                   Rabs w ≤ nrm eta -> Rabs (t * w) < d).
      { intros d dd t t0 t1 w hw. rewrite Rabs_mult, (Rabs_pos_eq t t0).
        pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos w) t1). linarith. }
      refine (Rle_trans _ _ _ (increment_line (Lag x) (Ly x) (Lz x) (hL x) _ _ _ _ e
                                 (fun t t0 t1 => _) (fun t t0 t1 => _))
                (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pe) s)).
      + refine (Rlt_le_incl _ _ (h1 x x1 x2 _ _ (th d1 ltac:(assumption) t t0 t1 _ _)
                                  (th d1 ltac:(assumption) t t0 t1 _ _))); linarith.
      + refine (Rlt_le_incl _ _ (h2 x x1 x2 _ _ (th d2 ltac:(assumption) t t0 t1 _ _)
                                  (th d2 ltac:(assumption) t t0 t1 _ _))); linarith.
    - assert (E1 : e * nrm eta * (b - a) = (e * (b - a)) * nrm eta) by cring_paths.
      assert (E2 : e * (b - a + 1) = eps) by (unfold e; cfield_paths; repeat split; positivity).
      assert (E3 : e * (b - a + 1) = e * (b - a) + e) by cring_paths.
      rewrite E1. refine (Rmult_le_compat_r _ _ _ nv _). linarith.
  Qed.

  (** The first variation is so the Gâteaux derivative of the action. *)
  Corollary action_gateaux `{lem : ExcludedMiddle} `{ua : Univalence}
      (hL : forall x u z, HasDeriv2 (Lag x) u z (Ly x u z) (Lz x u z))
      (hLc : forall x u z, cont3_at Lag x u z) (hLy : forall x u z, cont3_at Ly x u z)
      (hLz : forall x u z, cont3_at Lz x u z)
      (y : C1ab a b) : HasGateauxAt (c1_action hLc) y (first_var hLy hLz y).
  Proof. exact (fderiv_gateaux nrm (c1_action hLc) y (first_var hLy hLz y) (action_fderiv hL hLc hLy hLz y)). Qed.

End Action.

(** * 3. Examples *)

Example c1_action_const `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (a b : R) (hab : a ≤ b) (c : R)
  (u : C1ab a b)
  : c1_action a b hab (fun _ _ _ => c) (cont3_const c) u = c * (b - a).
Proof. exact (action_const c a b _ _ _). Qed.

Example first_var_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (a b : R) (hab : a ≤ b)
  (y eta : C1ab a b)
  : first_var a b hab (fun _ _ _ => 0) (fun _ _ _ => 0) (cont3_const 0) (cont3_const 0) y eta
    = 0.
Proof.
  unfold first_var.
  assert (X : forall x, var_integrand a b (fun _ _ _ => 0) (fun _ _ _ => 0) y eta x = 0)
    by (intro x; unfold var_integrand; cring_paths).
  rewrite (RiemannInt_ext _ _ a b _ (continuity_implies_RiemannInt _ a b hab
             (fun x _ _ => continuity_pt_const 0 x)) X).
  rewrite RiemannInt_const. cring_paths.
Qed.
