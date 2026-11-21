(** Gâteaux derivatives of real functionals on a normed space. [J : E -> R] has the Gâteaux
    derivative [dJ] at [y] when [dJ] is linear and, along every line [a ↦ y + a h], the map
    [a ↦ J (y + a h)] has derivative [dJ h] at [0] ([HasGateauxAt]). This is the first variation
    of the calculus of variations, and it is unique.

    A Fréchet derivative is a Gâteaux one ([fderiv_gateaux]): the remainder at [a h] is small
    against [|a| ‖h‖], so the difference quotient along the line is within [ε] of [L h]. At a
    local minimum or maximum along a line the Gâteaux derivative vanishes there, by section 5's
    [deriv_local_min]; so a Fréchet derivative is zero at a local extremum of [J]
    ([fderiv_local_min], [fderiv_local_max]).

    The results take [ExcludedMiddle] and, through the reals, [Univalence], but no choice. The
    [Funext] of [gateaux_unique], whose conclusion is an equality of functions, comes from
    [Univalence].

    Original; D. Liberzon, *Calculus of Variations and Optimal Control Theory*, the author's
    preliminary copy of the Princeton book, 1.3.2, p. 16 (the first variation as the derivative
    along [y + α η], (1.33)–(1.36), vanishing at a minimum, (1.37)), read in the author's PDF
    (dated August 9, 2011) on 2026-11-07.

    Contents:
    1. The Gâteaux derivative
    2. Fréchet derivatives are Gâteaux derivatives
    3. Local extrema
    4. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Operations Notations Monoid Group CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Analysis Require Import Derivatives Rolle.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear.
From Quince.Differential Require Import FDeriv.

Local Open Scope hierarchy_scope.

(** * 1. The Gâteaux derivative *)

Definition HasGateauxAt `{lem : ExcludedMiddle} `{ua : Univalence}
    {E : Type} `{Plus E, Scalar R E} (J : E -> R) (y : E) (dJ : E -> R)
  : Type
  := prod (IsModuleHom (R := R) dJ)
          (forall h, derivable_pt_lim (fun a => J (y + scalar a h)) 0 (dJ h)).

Section Gateaux.

  Local Lemma plus_scalar_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {E : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} (nE : E -> R)
      `{IsNormed0 : !IsNormed E nE} (y h : E) : y + scalar 0 h = y.
  Proof. rewrite (scalar_zero_l h). exact (monoid_unit_r y). Qed.

  Lemma gateaux_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      {E : Type} `{H : Plus E} `{H2 : Scalar R E} (J : E -> R) (y : E) (dJ dJ' : E -> R)
    (hJ : HasGateauxAt J y dJ) (hJ' : HasGateauxAt J y dJ')
    : dJ = dJ'.
  Proof.
    apply path_forall. intros h. exact (uniqueness_limite _ 0 _ _ (snd hJ h) (snd hJ' h)).
  Qed.

  (** * 2. Fréchet derivatives are Gâteaux derivatives *)

  (** For [|t| < δ / (‖h‖ + 1)] the step [t h] is in the ball of radius [δ], and the
      difference quotient minus [L h] is the remainder at [t h] divided by [t]. *)
  Theorem fderiv_gateaux `{lem : ExcludedMiddle} `{ua : Univalence}
      {E : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} (nE : E -> R)
      `{IsNormed0 : !IsNormed E nE}
      (J : E -> R) (y : E) (L : E -> R) (hJ : HasFDerivAt nE Rabs J y L)
    : HasGateauxAt J y L.
  Proof.
    destruct hJ as [bl s]. refine (bounded_hom, _).
    intros h eps pe.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nE) h) as nh.
    assert (pm : 0 < nE h + 1) by linarith.
    pose proof (Rdiv_pos _ _ pe pm) as pe'.
    refine (Trunc_functor (-1) _ (s _ pe')). intros [d [pd hd]].
    exists (d / (nE h + 1)). refine (Rdiv_pos _ _ pd pm, fun t nt ht => _).
    rewrite Rdist_0_r in ht.
    pose proof (normed_scalar (abs := Rabs) (nrm := nE) t h) as ns.
    pose proof (Rabs_pos t) as at0.
    assert (sh : nE (scalar t h) < d).
    { rewrite ns. assert (q : d / (nE h + 1) * (nE h + 1) = d).
      { cfield_paths. repeat split; positivity. }
      pose proof (Rmult_lt_compat_r _ _ _ pm ht) as q2. rewrite q in q2.
      assert (Rabs t * nE h ≤ Rabs t * (nE h + 1)).
      { apply Rmult_le_compat_l; [exact at0 | linarith]. }
      linarith. }
    pose proof (hd _ sh) as b.
    pose proof (quotient_error (fun a => J (y + scalar a h)) 0 (L h) t nt) as qe.
    cbn beta in qe.
    assert (r : J (y + scalar (0 + t) h) - J (y + scalar 0 h) - L h * t
                = fremainder J y L (scalar t h)).
    { unfold fremainder. rewrite (Rplus_0_l t), (plus_scalar_zero nE).
      rewrite (modulehom_scalar L). change (scalar t (L h)) with (t * L h). cring_paths. }
    rewrite r in qe. rewrite ns in b.
    pose proof (Rabs_pos_lt t nt) as pt.
    unfold Rdist.
    set (q := Rabs ((J (y + scalar (0 + t) h) - J (y + scalar 0 h)) / t - L h)) in *.
    assert (qb : q ≤ eps / (nE h + 1) * nE h).
    { refine (Rmult_le_reg_r _ _ _ pt _). rewrite qe.
      assert (k : eps / (nE h + 1) * nE h * Rabs t = eps / (nE h + 1) * (Rabs t * nE h))
        by cring_paths.
      rewrite k. exact b. }
    assert (k : eps / (nE h + 1) * (nE h + 1) = eps).
    { cfield_paths. repeat split; positivity. }
    assert (k2 : eps / (nE h + 1) * nE h < eps / (nE h + 1) * (nE h + 1)).
    { apply Rmult_lt_compat_l; [exact pe' | linarith]. }
    rewrite k in k2. linarith.
  Qed.

  (** * 3. Local extrema *)

  Lemma gateaux_local_min `{lem : ExcludedMiddle} `{ua : Univalence}
      {E : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} (nE : E -> R)
      `{IsNormed0 : !IsNormed E nE} (J : E -> R) (y : E) (dJ : E -> R) (hJ : HasGateauxAt J y dJ)
    (h : E) (d : R) (pd : 0 < d) (hmin : forall a, Rabs a < d -> J y ≤ J (y + scalar a h))
    : dJ h = 0.
  Proof.
    refine (deriv_local_min _ 0 _ d (snd hJ h) pd _).
    intros a ha. rewrite Rdist_0_r in ha. rewrite (plus_scalar_zero nE). exact (hmin a ha).
  Qed.

  Lemma gateaux_local_max `{lem : ExcludedMiddle} `{ua : Univalence}
      {E : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} (nE : E -> R)
      `{IsNormed0 : !IsNormed E nE} (J : E -> R) (y : E) (dJ : E -> R) (hJ : HasGateauxAt J y dJ)
    (h : E) (d : R) (pd : 0 < d) (hmax : forall a, Rabs a < d -> J (y + scalar a h) ≤ J y)
    : dJ h = 0.
  Proof.
    refine (deriv_local_max _ 0 _ d (snd hJ h) pd _).
    intros a ha. rewrite Rdist_0_r in ha. rewrite (plus_scalar_zero nE). exact (hmax a ha).
  Qed.

  (** The line through [y] in direction [h] stays in the ball of radius [d] for
      [|a| < d / (‖h‖ + 1)]. *)
  Lemma line_in_ball `{lem : ExcludedMiddle} `{ua : Univalence}
      {E : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} (nE : E -> R)
      `{IsNormed0 : !IsNormed E nE} (y h : E) (d : R) (pd : 0 < d)
    : {d' : R & prod (0 < d') (forall a, Rabs a < d' -> nE ((y + scalar a h) - y) < d)}.
  Proof.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nE) h) as nh.
    assert (pm : 0 < nE h + 1) by linarith.
    exists (d / (nE h + 1)). refine (Rdiv_pos _ _ pd pm, fun a ha => _).
    rewrite (abgroup_comm y), (group_op_inv_cancel_r (scalar a h) y), (normed_scalar (abs := Rabs)).
    pose proof (Rabs_pos a) as a0.
    assert (q : d / (nE h + 1) * (nE h + 1) = d).
    { cfield_paths. repeat split; positivity. }
    pose proof (Rmult_lt_compat_r _ _ _ pm ha) as q2. rewrite q in q2.
    assert (Rabs a * nE h ≤ Rabs a * (nE h + 1)).
    { apply Rmult_le_compat_l; [exact a0 | linarith]. }
    linarith.
  Qed.

  Theorem fderiv_local_min `{lem : ExcludedMiddle} `{ua : Univalence}
      {E : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} (nE : E -> R)
      `{IsNormed0 : !IsNormed E nE}
      (J : E -> R) (y : E) (L : E -> R) (hJ : HasFDerivAt nE Rabs J y L)
    (d : R) (pd : 0 < d) (hmin : forall z, nE (z - y) < d -> J y ≤ J z) (h : E)
    : L h = 0.
  Proof.
    destruct (line_in_ball nE y h d pd) as [d' [pd' hd']].
    exact (gateaux_local_min nE J y L (fderiv_gateaux nE J y L hJ) h d' pd'
             (fun a ha => hmin _ (hd' a ha))).
  Qed.

  Theorem fderiv_local_max `{lem : ExcludedMiddle} `{ua : Univalence}
      {E : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} (nE : E -> R)
      `{IsNormed0 : !IsNormed E nE}
      (J : E -> R) (y : E) (L : E -> R) (hJ : HasFDerivAt nE Rabs J y L)
    (d : R) (pd : 0 < d) (hmax : forall z, nE (z - y) < d -> J z ≤ J y) (h : E)
    : L h = 0.
  Proof.
    destruct (line_in_ball nE y h d pd) as [d' [pd' hd']].
    exact (gateaux_local_max nE J y L (fderiv_gateaux nE J y L hJ) h d' pd'
             (fun a ha => hmax _ (hd' a ha))).
  Qed.

End Gateaux.

(** * 4. Examples *)

Example hasgateauxat_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
    (J : R -> R) (y : R) (dJ : R -> R)
  : HasGateauxAt J y dJ
    = prod (IsModuleHom (R := R) dJ)
           (forall h, derivable_pt_lim (fun a => J (y + scalar a h)) 0 (dJ h))
  := idpath.

Example hasgateauxat_id `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : HasGateauxAt (fun y : R => y) x (fun v => v).
Proof. exact (fderiv_gateaux Rabs _ x _ (hasfderivat_id x)). Qed.
