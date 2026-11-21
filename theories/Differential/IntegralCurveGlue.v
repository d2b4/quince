(** Integral curves of a vector field on a Hausdorff manifold restricted to a subinterval
    ([integral_curve_restrict]), shifted in time ([integral_curve_shift]), replaced by a curve
    equal to them on their interval ([integral_curve_local]), and two that meet at a point of
    both intervals: they agree on the overlap ([integral_curves_agree], from the uniqueness of
    Differential/IntegralCurveExists) and glue to one integral curve on the union
    ([integral_curve_glue]), defined piecewise by excluded middle on the order. These are the
    steps of Michor's proofs of Lemma 3.6 (prolonging [cₓ]) and of the group law in 3.7.

    Written here, for Michor, *Topics in Differential Geometry* (2008), author's PDF, the proof
    of Lemma 3.6, p. 23, and the proof of 3.7, p. 24 (text, 2026-11-20), where the gluing is
    a step of the prose.

    Contents:
    1. Restricting and shifting
    2. Agreeing and gluing

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Derived Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.Analysis Require Import Derivatives ChainRule.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Differential Require Import Atlas VectorField IntegralCurve IntegralCurveExists.

Local Open Scope hierarchy_scope.

Section IntegralCurveGlue.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{PropResizing} {M : Type} `{IsTopology M}
    `{!IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
    (X : vector_field psi Vc).

  Local Notation IC := (IsIntegralCurve psi Vc X).

  (** * 1. Restricting and shifting *)

  Lemma integral_curve_restrict (a b a' b' : R) (g : R -> M) (hg : IC a b g)
    (ha : a ≤ a') (hb : b' ≤ b) : IC a' b' g.
  Proof. intros t t1 t2. apply hg; linarith. Qed.

  (** [u ↦ γ(s + u)] is an integral curve on [(a - s, b - s)]. *)
  Lemma integral_curve_shift (a b s : R) (g : R -> M) (hg : IC a b g)
    : IC (a - s) (b - s) (fun u => g (s + u)).
  Proof.
    intros t t1 t2 f. apply (derivable_pt_lim_shift (fun u => f.1 (g u)) s t).
    apply hg; linarith.
  Qed.

  (** A curve equal on [(a, b)] to an integral curve is one there. *)
  Lemma integral_curve_local (a b : R) (k1 k2 : R -> M) (hk : IC a b k1)
    (e : forall u, a < u -> u < b -> k1 u = k2 u) : IC a b k2.
  Proof.
    intros u u1 u2 f.
    refine (transport (fun z => derivable_pt_lim _ u ((X.1 f).1 z)) (e u u1 u2) _).
    assert (p1 : 0 < u - a) by linarith. assert (p2 : 0 < b - u) by linarith.
    refine (derivable_pt_lim_local (fun s => f.1 (k1 s)) _ u _ _ (Rmin_glb_lt _ _ 0 p1 p2) _
              (hk u u1 u2 f)).
    intros y hy. pose proof (Rmin_l (u - a) (b - u)). pose proof (Rmin_r (u - a) (b - u)).
    unfold Rdist in hy. destruct (Rabs_def2 _ _ hy) as [y1 y2].
    exact (ap f.1 (e y ltac:(linarith) ltac:(linarith))).
  Qed.

  (** * 2. Agreeing and gluing *)

  (** Two integral curves that meet at a point of both intervals agree on their overlap. *)
  Lemma integral_curves_agree (a1 b1 a2 b2 u0 : R) (g1 g2 : R -> M)
    (h1 : IC a1 b1 g1) (h2 : IC a2 b2 g2) (u01 : a1 < u0) (u02 : u0 < b1)
    (u03 : a2 < u0) (u04 : u0 < b2) (e : g1 u0 = g2 u0)
    (u : R) (u1 : a1 < u) (u2 : u < b1) (u3 : a2 < u) (u4 : u < b2)
    : g1 u = g2 u.
  Proof.
    pose proof (Rmax_l a1 a2). pose proof (Rmax_r a1 a2).
    pose proof (Rmin_l b1 b2). pose proof (Rmin_r b1 b2).
    refine (integral_curve_unique Uc phi psi Vc X (Rmax a1 a2) (Rmin b1 b2) g1 g2
              (integral_curve_restrict a1 b1 _ _ g1 h1 (Rmax_l _ _) (Rmin_l _ _))
              (integral_curve_restrict a2 b2 _ _ g2 h2 (Rmax_r _ _) (Rmin_r _ _))
              u0 (Rmax_lub_lt _ _ _ u01 u03) (Rmin_glb_lt _ _ _ u02 u04) e u
              (Rmax_lub_lt _ _ _ u1 u3) (Rmin_glb_lt _ _ _ u2 u4)).
  Qed.

  Lemma Rmin_lt_other (x y u : R) (h : Rmin x y < u) (hx : u ≤ x) : y < u.
  Proof.
    destruct (Rle_lt_dec x y) as [l | l].
    - rewrite (Rmin_left x y l) in h. destruct (Rlt_irrefl u (Rle_lt_trans _ _ _ hx h)).
    - rewrite (Rmin_right x y (Rlt_le_incl _ _ l)) in h. exact h.
  Qed.

  Lemma Rmax_gt_other (x y u : R) (h : u < Rmax x y) (hx : x ≤ u) : u < y.
  Proof.
    destruct (Rle_lt_dec x y) as [l | l].
    - rewrite (Rmax_right x y l) in h. exact h.
    - rewrite (Rmax_left x y (Rlt_le_incl _ _ l)) in h.
      destruct (Rlt_irrefl u (Rlt_le_trans _ _ _ h hx)).
  Qed.

  (** Two integral curves that meet at a point of both intervals glue to one on the union. *)
  Lemma integral_curve_glue (a1 b1 a2 b2 u0 : R) (g1 g2 : R -> M)
    (h1 : IC a1 b1 g1) (h2 : IC a2 b2 g2) (u01 : a1 < u0) (u02 : u0 < b1)
    (u03 : a2 < u0) (u04 : u0 < b2) (e : g1 u0 = g2 u0)
    : {g : R -> M & IC (Rmin a1 a2) (Rmax b1 b2) g
        * (forall u, a1 < u -> u < b1 -> g1 u = g u)
        * (forall u, a2 < u -> u < b2 -> g2 u = g u)}%type.
  Proof.
    pose proof (integral_curves_agree a1 b1 a2 b2 u0 g1 g2 h1 h2 u01 u02 u03 u04 e) as ag.
    set (g := fun u => match Rle_lt_dec u a1 with
                       | inl _ => g2 u
                       | inr _ => match Rle_lt_dec b1 u with inl _ => g2 u | inr _ => g1 u end
                       end).
    assert (e1 : forall u, a1 < u -> u < b1 -> g1 u = g u).
    { intros u x1 x2. unfold g. destruct (Rle_lt_dec u a1) as [l | l].
      - destruct (Rlt_irrefl u (Rle_lt_trans _ _ _ l x1)).
      - destruct (Rle_lt_dec b1 u) as [l' | l']; [|reflexivity].
        destruct (Rlt_irrefl u (Rlt_le_trans _ _ _ x2 l')). }
    assert (e2 : forall u, a2 < u -> u < b2 -> g2 u = g u).
    { intros u x1 x2. unfold g. destruct (Rle_lt_dec u a1) as [l | l]; [reflexivity|].
      destruct (Rle_lt_dec b1 u) as [l' | l']; [reflexivity|]. exact (ag u l l' x1 x2)^. }
    refine (g; (_, e1, e2)). intros u x1 x2.
    destruct (Rle_lt_dec u a1) as [l | l].
    - pose proof (Rmin_lt_other _ _ _ x1 l).
      exact (integral_curve_local a2 b2 g2 g h2 e2 u ltac:(assumption) ltac:(linarith)).
    - destruct (Rle_lt_dec b1 u) as [l' | l'].
      + pose proof (Rmax_gt_other _ _ _ x2 l').
        exact (integral_curve_local a2 b2 g2 g h2 e2 u ltac:(linarith) ltac:(assumption)).
      + exact (integral_curve_local a1 b1 g1 g h1 e1 u l l').
  Qed.

End IntegralCurveGlue.
