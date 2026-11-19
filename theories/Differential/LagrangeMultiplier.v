(** The Lagrange multiplier for one constraint, in a normed space and for an integral
    constraint on [C¹ [a, b]].

    - [fderiv_plane]: if [J] has the Fréchet derivative [L] at [y], then
      [(α, β) ↦ J (y + α h + β h₀)] has the derivative [(L h, L h₀)] at [(0, 0)] in the sense of
      [HasDeriv2], since [‖α h + β h₀‖ ≤ (|α| + |β|) (‖h‖ + ‖h₀‖ + 1)].
    - [fderiv_multiplier]: let [J] be Fréchet differentiable at [y] with derivative [L], and [C]
      Fréchet differentiable everywhere, with [δC (y) h₀ ≠ 0]. If [y] is least for [J] among the
      points [y + α h + β h₀] near [y] where [C = C (y)], then
      [L h + λ δC (y) h = 0] with [λ = - L h₀ / δC (y) h₀]. Differential/MultiplierPlane's rule
      in the plane of [h] and [h₀] gives [L h · δC h₀ = L h₀ · δC h]; [C] is continuous along
      lines since its Gâteaux derivatives exist ([fderiv_gateaux]).
    - [lagrange_multiplier]: for Lagrangians [L] and [M] with the hypotheses of
      Differential/ActionDerivative, let [y] minimise the action [J] of [L] locally in the
      norm of [C¹ [a, b]] among the curves with [y]'s endpoints and the same constraint value
      [C (u) = ∫ₐᵇ M (x, u, u')] (Liberzon's weak minimum). If some [η₀] vanishing at [a] and
      [b] has [δC (η₀) ≠ 0], that is if [y] is not an extremal of [C], one [λ] serves every
      [η] vanishing at [a] and [b]: [δJ (η) + λ δC (η) = 0], the first variation of
      [J + λ C] vanishes. Liberzon's conclusion, p. 43, is that [y] is an extremal of
      [J + λ C] (2.50), the Euler–Lagrange equation for [L + λ M]; Differential/EulerLagrange's
      route would give it from this, and is not run here. His hypothesis is that [y] is not an
      extremal of [C]; here it is an [η₀] with [δC (η₀) ≠ 0]. Only a minimum is treated.

    Original; D. Liberzon, *Calculus of Variations and Optimal Control Theory*, the author's
    preliminary copy of the Princeton book, 2.5.1, pp. 42–44, the necessary condition stated on
    p. 43 and left as Exercise 2.9, p. 44, and its discussion of why [y] must not be an extremal
    of [C], p. 43, read in the author's PDF (dated August 9, 2011) on 2026-11-07.

    Contents:
    1. Functionals on planes
    2. The multiplier in a normed space
    3. An integral constraint

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Monoid Group CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Analysis Require Import Sequences Continuity Derivatives ChainRule.
From Quince.Functional Require Import Normed BoundedLinear.
From Quince.Differential Require Import FDeriv Gateaux Lagrangian MultiplierPlane C1Interval
  ActionDerivative.

Local Open Scope hierarchy_scope.

(** * 1. Functionals on planes *)

Section Plane.

  Context {E : Type} `{Plus E} `{Zero E} `{Neg E} `{Scalar R E} (nE : E -> R).

  (** The point [y + α h + β h₀]. *)
  Definition plane (y h h0 : E) (al be : R) : E := y + (scalar al h + scalar be h0).

  Lemma plane_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} (y h h0 : E) : plane y h h0 0 0 = y.
  Proof.
    unfold plane. rewrite !scalar_zero_l, (monoid_unit_l (0 : E)). exact (monoid_unit_r y).
  Qed.

  Example plane_one_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} (y h h0 : E) : plane y h h0 1 0 = y + (h + 0).
  Proof. unfold plane. rewrite scalar_one, scalar_zero_l. reflexivity. Qed.

  Lemma plane_shift `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} (y h h0 : E) (al be t : R)
    : plane y h h0 al (be + t) = plane y h h0 al be + scalar t h0.
  Proof.
    unfold plane. rewrite scalar_plus_l, (sg_assoc (scalar al h)), (sg_assoc y). reflexivity.
  Qed.

  Lemma plane_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} (h h0 : E) (al be : R)
    : nE (scalar al h + scalar be h0) ≤ Rabs al * nE h + Rabs be * nE h0.
  Proof.
    rewrite <- (normed_scalar (abs := Rabs) al h), <- (normed_scalar (abs := Rabs) be h0).
    exact (normed_triangle _ _).
  Qed.

  Theorem fderiv_plane `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE}
      (J : E -> R) (y h h0 : E) (L : E -> R) (hJ : HasFDerivAt nE Rabs J y L)
    : HasDeriv2 (fun al be => J (plane y h h0 al be)) 0 0 (L h) (L h0).
  Proof.
    destruct hJ as [bl s].
    intros eps pe.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nE) h) as n1.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nE) h0) as n2.
    set (N := nE h + nE h0 + 1).
    assert (pN : 0 < N) by (unfold N; linarith).
    assert (p2N : 0 < 2 * N) by linarith.
    refine (Trunc_functor (-1) _ (s (eps / N) (Rdiv_pos _ _ pe pN))). intros [d [pd hd]].
    exists (d / (2 * N)). refine (Rdiv_pos _ _ pd p2N, fun al be ha hb => _).
    assert (e1 : 0 + al = al) by cring_paths. assert (e2 : 0 + be = be) by cring_paths.
    rewrite e1, e2, plane_zero. unfold plane.
    pose proof (plane_norm h h0 al be) as nk.
    set (k := scalar al h + scalar be h0) in *.
    pose proof (Rabs_pos al) as a0. pose proof (Rabs_pos be) as b0.
    assert (B : Rabs al * nE h + Rabs be * nE h0 ≤ (Rabs al + Rabs be) * N).
    { assert (X1 : Rabs al * nE h ≤ Rabs al * N)
        by (apply Rmult_le_compat_l; [exact a0 | unfold N; linarith]).
      assert (X2 : Rabs be * nE h0 ≤ Rabs be * N)
        by (apply Rmult_le_compat_l; [exact b0 | unfold N; linarith]).
      assert (X3 : (Rabs al + Rabs be) * N = Rabs al * N + Rabs be * N) by cring_paths.
      linarith. }
    assert (kd : nE k < d).
    { assert (q : d / (2 * N) * N = d / 2)
        by (cfield_paths; repeat split; positivity).
      pose proof (Rmult_lt_compat_r _ _ _ pN ha) as qa. rewrite q in qa.
      pose proof (Rmult_lt_compat_r _ _ _ pN hb) as qb. rewrite q in qb.
      assert (X3 : (Rabs al + Rabs be) * N = Rabs al * N + Rabs be * N) by cring_paths.
      pose proof (Rhalf_sum d). linarith. }
    pose proof (hd k kd) as Rm. unfold fremainder in Rm.
    unfold k in Rm. rewrite (modulehom_plus L), !(modulehom_scalar L) in Rm. fold k in Rm.
    change (scalar al (L h)) with (al * L h) in Rm.
    change (scalar be (L h0)) with (be * L h0) in Rm.
    assert (E3 : L h * al + L h0 * be = al * L h + be * L h0) by cring_paths.
    rewrite E3. refine (Rle_trans _ _ _ Rm _).
    assert (E4 : eps * (Rabs al + Rabs be) = eps / N * ((Rabs al + Rabs be) * N))
      by (cfield_paths; repeat split; positivity).
    rewrite E4. refine (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rdiv_pos _ _ pe pN)) _).
    exact (Rle_trans _ _ _ nk B).
  Qed.

  (** A functional differentiable everywhere is continuous along lines in a plane. *)
  Lemma fderiv_plane_cont `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} (C : E -> R) (dC : E -> E -> R)
    (hC : forall z, HasFDerivAt nE Rabs C z (dC z)) (y h h0 : E) (al be0 : R)
    : continuity_pt (fun be => C (plane y h h0 al be)) be0.
  Proof.
    set (z := plane y h h0 al be0).
    pose proof (snd (fderiv_gateaux nE C z (dC z) (hC z)) h0) as D.
    assert (D1 : derivable_pt_lim (fun t => C (plane y h h0 al (be0 + t))) 0 (dC z h0)).
    { refine (derivable_pt_lim_ext _ _ 0 _ (fun t => _) D). cbn beta.
      rewrite plane_shift. reflexivity. }
    pose proof (derivable_pt_lim_shift _ (- be0) be0 _
                  (transport (fun p => derivable_pt_lim _ p _)
                     (ltac:(cring_paths) : 0 = - be0 + be0) D1)) as D2.
    cbn beta in D2.
    refine (derivable_continuous_pt _ be0 _
              (derivable_pt_lim_ext _ _ be0 _ (fun t => ap (fun s => C (plane y h h0 al s)) _) D2)).
    cring_paths.
  Qed.

  (** * 2. The multiplier in a normed space *)

  Theorem fderiv_multiplier `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} (J C : E -> R) (dC : E -> E -> R) (y h h0 : E) (L : E -> R)
    (hJ : HasFDerivAt nE Rabs J y L) (hC : forall z, HasFDerivAt nE Rabs C z (dC z))
    (hreg : dC y h0 <> 0)
    (hmin : merely {d : R & prod (0 < d) (forall al be, Rabs al < d -> Rabs be < d
              -> C (plane y h h0 al be) = C y -> J y ≤ J (plane y h h0 al be))})
    : L h + (- L h0 / dC y h0) * dC y h = 0.
  Proof.
    assert (hmin' : merely {d : R & prod (0 < d) (forall al be, Rabs al < d -> Rabs be < d
              -> C (plane y h h0 al be) = C (plane y h h0 0 0)
              -> J (plane y h h0 0 0) ≤ J (plane y h h0 al be))})
      by (rewrite !plane_zero; exact hmin).
    pose proof (multiplier_plane (fun al be => J (plane y h h0 al be))
                  (fun al be => C (plane y h h0 al be)) (L h) (L h0) (dC y h) (dC y h0)
                  (fderiv_plane J y h h0 L hJ) (fderiv_plane C y h h0 (dC y) (hC y)) hreg
                  (fun al be => fderiv_plane_cont C dC hC y h h0 al be) hmin') as P.
    assert (E1 : L h + (- L h0 / dC y h0) * dC y h
                 = (L h * dC y h0 - L h0 * dC y h) / dC y h0)
      by (cfield_paths; exact hreg).
    rewrite E1, P. cfield_paths. exact hreg.
  Qed.

End Plane.

(** * 3. An integral constraint *)

Section Constraint.

  Context `{Funext} (a b : R) (hab : a ≤ b).

  Local Notation nrm := (c1_norm a b hab).

  Context (Lag Ly Lz : R -> R -> R -> R) (Mg My Mz : R -> R -> R -> R).

  Local Notation J hLc := (c1_action a b hab Lag hLc).
  Local Notation C hMc := (c1_action a b hab Mg hMc).
  Local Notation dJ hLy hLz := (first_var a b hab Ly Lz hLy hLz).
  Local Notation dC hMy hMz := (first_var a b hab My Mz hMy hMz).

  Theorem lagrange_multiplier `{lem : ExcludedMiddle} `{ua : Univalence}
      (hL : forall x u z, HasDeriv2 (Lag x) u z (Ly x u z) (Lz x u z))
      (hLc : forall x u z, cont3_at Lag x u z) (hLy : forall x u z, cont3_at Ly x u z)
      (hLz : forall x u z, cont3_at Lz x u z)
      (hM : forall x u z, HasDeriv2 (Mg x) u z (My x u z) (Mz x u z))
      (hMc : forall x u z, cont3_at Mg x u z) (hMy : forall x u z, cont3_at My x u z)
      (hMz : forall x u z, cont3_at Mz x u z) (y eta0 : C1ab a b) (e0a : c1_fun eta0 a = 0)
    (e0b : c1_fun eta0 b = 0) (hreg : (dC hMy hMz) y eta0 <> 0)
    (hmin : merely {d : R & prod (0 < d) (forall u : C1ab a b, nrm (u - y) < d
              -> c1_fun u a = c1_fun y a -> c1_fun u b = c1_fun y b -> (C hMc) u = (C hMc) y -> (J hLc) y ≤ (J hLc) u)})
    : {lam : R & forall eta : C1ab a b, c1_fun eta a = 0 -> c1_fun eta b = 0
         -> (dJ hLy hLz) y eta + lam * (dC hMy hMz) y eta = 0}.
  Proof.
    exists (- (dJ hLy hLz) y eta0 / (dC hMy hMz) y eta0). intros eta ea eb.
    refine (fderiv_multiplier nrm (J hLc) (C hMc) (dC hMy hMz) y eta eta0 ((dJ hLy hLz) y)
              (action_fderiv a b hab Lag Ly Lz hL hLc hLy hLz y)
              (action_fderiv a b hab Mg My Mz hM hMc hMy hMz) hreg _).
    refine (Trunc_functor (-1) _ hmin). intros [d [pd hd]].
    pose proof (normed_nonneg (abs := Rabs) (nrm := nrm) eta) as n1.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nrm) eta0) as n2.
    set (N := nrm eta + nrm eta0 + 1).
    assert (pN : 0 < N) by (unfold N; linarith).
    assert (p2N : 0 < 2 * N) by linarith.
    exists (d / (2 * N)). refine (Rdiv_pos _ _ pd p2N, fun al be ha hb hc => hd _ _ _ _ hc).
    - (* the plane stays in the ball *)
      unfold plane. rewrite (abgroup_comm y), (group_op_inv_cancel_r _ y).
      pose proof (plane_norm nrm eta eta0 al be) as nk.
      assert (q : d / (2 * N) * N = d / 2)
        by (cfield_paths; repeat split; positivity).
      pose proof (Rmult_lt_compat_r _ _ _ pN ha) as qa. rewrite q in qa.
      pose proof (Rmult_lt_compat_r _ _ _ pN hb) as qb. rewrite q in qb.
      assert (X1 : Rabs al * nrm eta ≤ Rabs al * N)
        by (apply Rmult_le_compat_l; [exact (Rabs_pos al) | unfold N; linarith]).
      assert (X2 : Rabs be * nrm eta0 ≤ Rabs be * N)
        by (apply Rmult_le_compat_l; [exact (Rabs_pos be) | unfold N; linarith]).
      pose proof (Rhalf_sum d). linarith.
    - (* the endpoints are kept *)
      change (c1_fun y a + (al * c1_fun eta a + be * c1_fun eta0 a) = c1_fun y a).
      rewrite ea, e0a. cring_paths.
    - change (c1_fun y b + (al * c1_fun eta b + be * c1_fun eta0 b) = c1_fun y b).
      rewrite eb, e0b. cring_paths.
  Qed.

End Constraint.
