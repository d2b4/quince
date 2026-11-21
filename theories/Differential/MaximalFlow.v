(** The maximal flow of a vector field on a Hausdorff manifold and its group law. [t] lies in
    the flow domain of [p] ([flow_domain]) when some integral curve through [p] at [0] reaches
    [t]; the flow [mflow p t] is that curve's value at [t], the same for every such curve by
    uniqueness (Differential/IntegralCurveExists). Every integral curve through [p] on an
    interval about [0] lies in the domain and agrees with [mflow p] ([mflow_eq]), so
    [t ↦ mflow p t] is Michor's maximally defined integral curve [cₚ : Jₚ → M], and it is an
    integral curve about each point of its domain ([mflow_integral]). Off the domain [mflow p t]
    is [p], a value no statement uses.

    The group law [Fl(t + s, x) = Fl(t, Fl(s, x))] in Michor's two senses: if the right side
    exists so does the left, and they agree ([mflow_add]); if [s] and [t] have one sign and the
    left side exists, so does the right ([mflow_add_same_sign]). The second holds whenever
    [Fl(s, x)] exists ([mflow_add_back]). Both glue integral curves that meet at a point
    (Differential/IntegralCurveGlue). The flow inverts itself ([mflow_inverse]), and the zero
    field's flow is the identity for all time (Example [mflow_zero_field]).

    Written here, following Michor, *Topics in Differential Geometry* (2008), author's PDF,
    3.7, its Theorem and proof, p. 24 (text, 2026-11-20), where [Fl^X] is defined on
    [D(X) = ⋃ₓ Jₓ × {x}]. Here the domain is given by a predicate and the flow is total; the
    Theorem's smoothness of [Fl^X] and openness of [D(X)] in [R × M] are not proved, only that
    each [Jₓ] is open (from [mflow_integral]).

    Contents:
    1. The flow domain and the flow
    2. The group law
    3. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.Analysis Require Import Derivatives.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Differential Require Import Atlas VectorField IntegralCurve IntegralCurveExists
  IntegralCurveGlue.

Local Open Scope hierarchy_scope.

Section MaximalFlow.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{PropResizing} {M : Type} `{IsTopology M}
    `{!IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
    (X : vector_field psi Vc).

  Local Notation IC := (IsIntegralCurve psi Vc X).

  (** * 1. The flow domain and the flow *)

  (** An integral curve through [p] at [0] on an interval that contains [t]. *)
  Definition CurveThrough (p : M) (t : R) : Type
    := {a : R & {b : R & {g : R -> M
         & (a < 0) * (0 < b) * (a < t) * (t < b) * (g 0 = p) * IC a b g}}}%type.

  (** Michor's [Jₚ]: [t] is reached by some integral curve through [p]. *)
  Definition flow_domain (p : M) (t : R) : Type := merely (CurveThrough p t).

  (** Any two such curves agree at [t]. *)
  Lemma curve_through_agree (p : M) (t : R) (c1 c2 : CurveThrough p t)
    : c1.2.2.1 t = c2.2.2.1 t.
  Proof.
    destruct c1 as [a1 [b1 [g1 [[[[[x1 x2] x3] x4] x5] x6]]]].
    destruct c2 as [a2 [b2 [g2 [[[[[y1 y2] y3] y4] y5] y6]]]]. cbn.
    exact (integral_curves_agree Uc phi psi Vc X a1 b1 a2 b2 0 g1 g2 x6 y6 x1 x2 y1 y2 (x5 @ y5^)
             t x3 x4 y3 y4).
  Qed.

  #[local] Instance ishprop_flow_value (p : M) (t : R)
    : IsHProp {y : M & merely {c : CurveThrough p t & c.2.2.1 t = y}}.
  Proof.
    pose proof (ishset_atlas Uc phi psi Vc) as hs.
    apply hprop_allpath. intros [y1 w1] [y2 w2]. apply path_sigma_hprop; cbn.
    strip_truncations. destruct w1 as [c1 e1], w2 as [c2 e2].
    exact (e1^ @ curve_through_agree p t c1 c2 @ e2).
  Qed.

  (** Michor's [Fl^X(t, p)]: the value at [t] of an integral curve through [p], and [p] off
      the domain. *)
  Definition mflow (p : M) (t : R) : M
    := match LEM (flow_domain p t) _ with
       | inl h => (Trunc_rec (fun c : CurveThrough p t => (c.2.2.1 t; tr (c; idpath)))
                     h : {y : M & merely {c : CurveThrough p t & c.2.2.1 t = y}}).1
       | inr _ => p
       end.

  (** Maximality: an integral curve through [p] on [(a, b) ∋ 0] lies in the domain and is the
      flow there. *)
  Theorem mflow_eq (p : M) (a b : R) (g : R -> M) (ha : a < 0) (hb : 0 < b) (g0 : g 0 = p)
    (hg : IC a b g) (t : R) (t1 : a < t) (t2 : t < b)
    : flow_domain p t * (mflow p t = g t).
  Proof.
    pose (c := (a; (b; (g; (ha, hb, t1, t2, g0, hg)))) : CurveThrough p t).
    refine (tr c, _). unfold mflow. destruct (LEM (flow_domain p t) _) as [h | nh].
    - exact (ap pr1 (path_ishprop _ (g t; tr (c; idpath)))).
    - destruct (nh (tr c)).
  Qed.

  (** Every point has [0] in its domain, and [Fl(0, p) = p]. *)
  Theorem mflow_zero (p : M) : flow_domain p 0 * (mflow p 0 = p).
  Proof.
    pose proof (ishset_atlas Uc phi psi Vc) as hs.
    pose proof (integral_curve_exists Uc phi psi Vc X p) as ex. strip_truncations.
    destruct ex as [eps [g [[pe g0] hg]]].
    assert (m : - eps < 0) by linarith.
    destruct (mflow_eq p (- eps) eps g m pe g0 hg 0 m pe) as [d e].
    exact (d, e @ g0).
  Qed.

  (** [Jₚ] is open and [Fl(·, p)] an integral curve about each of its points. *)
  Theorem mflow_integral (p : M) (t : R) (ht : flow_domain p t)
    : merely {a : R & {b : R & (a < 0) * (0 < b) * (a < t) * (t < b)
        * IC a b (fun u => mflow p u) * (forall u, a < u -> u < b -> flow_domain p u)}}%type.
  Proof.
    strip_truncations. destruct ht as [a [b [g [[[[[x1 x2] x3] x4] x5] x6]]]].
    refine (tr (a; (b; (x1, x2, x3, x4, _, _)))).
    - exact (integral_curve_local psi Vc X a b g _ x6
               (fun u u1 u2 => (snd (mflow_eq p a b g x1 x2 x5 x6 u u1 u2))^)).
    - exact (fun u u1 u2 => fst (mflow_eq p a b g x1 x2 x5 x6 u u1 u2)).
  Qed.

  (** [Jₚ] contains every point between [0] and a point of it. *)
  Lemma flow_domain_between (p : M) (t s : R) (ht : flow_domain p t)
    (h : ((0 ≤ s) * (s ≤ t)) + ((t ≤ s) * (s ≤ 0))) : flow_domain p s.
  Proof.
    strip_truncations. destruct ht as [a [b [g [[[[[x1 x2] x3] x4] x5] x6]]]].
    apply tr. refine (a; (b; (g; (x1, x2, _, _, x5, x6)))); destruct h as [[h1 h2] | [h1 h2]];
      linarith.
  Qed.

  (** * 2. The group law *)

  (** Michor's 3.7, first clause: if [Fl(t, Fl(s, p))] exists, so does [Fl(s + t, p)], and they
      are equal. *)
  Theorem mflow_add (p : M) (s t : R) (hs : flow_domain p s) (ht : flow_domain (mflow p s) t)
    : flow_domain p (s + t) * (mflow p (s + t) = mflow (mflow p s) t).
  Proof.
    pose proof (ishset_atlas Uc phi psi Vc) as hset. strip_truncations.
    destruct hs as [a1 [b1 [g1 [[[[[x1 x2] x3] x4] x5] x6]]]].
    destruct ht as [a2 [b2 [g2 [[[[[y1 y2] y3] y4] y5] y6]]]].
    pose proof (snd (mflow_eq p a1 b1 g1 x1 x2 x5 x6 s x3 x4)) as m1.
    pose proof (snd (mflow_eq (mflow p s) a2 b2 g2 y1 y2 y5 y6 t y3 y4)) as m2.
    pose proof (integral_curve_shift psi Vc X a2 b2 (- s) g2 y6) as k6.
    assert (k5 : g1 s = g2 (- s + s)).
    { refine (m1^ @ y5^ @ ap g2 _). cring_paths. }
    destruct (integral_curve_glue Uc phi psi Vc X a1 b1 (a2 - - s) (b2 - - s) s g1 _ x6 k6 x3 x4
                ltac:(linarith) ltac:(linarith) k5) as [g [[hg e1] e2]].
    pose proof (Rmin_l a1 (a2 - - s)). pose proof (Rmin_r a1 (a2 - - s)).
    pose proof (Rmax_l b1 (b2 - - s)). pose proof (Rmax_r b1 (b2 - - s)).
    assert (q1 : Rmin a1 (a2 - - s) < 0) by linarith.
    assert (q2 : 0 < Rmax b1 (b2 - - s)) by linarith.
    destruct (mflow_eq p _ _ g q1 q2 ((e1 0 x1 x2)^ @ x5) hg (s + t)
                ltac:(linarith) ltac:(linarith)) as [d e].
    refine (d, e @ (e2 (s + t) ltac:(linarith) ltac:(linarith))^ @ ap g2 _ @ m2^).
    cring_paths.
  Qed.

  (** Where [Fl(s, p)] and [Fl(s + t, p)] exist, so does [Fl(t, Fl(s, p))], and they are
      equal. *)
  Theorem mflow_add_back (p : M) (s t : R) (hs : flow_domain p s)
    (hst : flow_domain p (s + t))
    : flow_domain (mflow p s) t * (mflow p (s + t) = mflow (mflow p s) t).
  Proof.
    pose proof (ishset_atlas Uc phi psi Vc) as hset. strip_truncations.
    destruct hs as [a1 [b1 [g1 [[[[[x1 x2] x3] x4] x5] x6]]]].
    destruct hst as [a2 [b2 [g2 [[[[[y1 y2] y3] y4] y5] y6]]]].
    destruct (integral_curve_glue Uc phi psi Vc X a1 b1 a2 b2 0 g1 g2 x6 y6 x1 x2 y1 y2 (x5 @ y5^))
      as [g [[hg e1] e2]].
    pose proof (Rmin_l a1 a2). pose proof (Rmin_r a1 a2).
    pose proof (Rmax_l b1 b2). pose proof (Rmax_r b1 b2).
    assert (q1 : Rmin a1 a2 < 0) by linarith. assert (q2 : 0 < Rmax b1 b2) by linarith.
    pose proof (snd (mflow_eq p (Rmin a1 a2) (Rmax b1 b2) g q1 q2 ((e1 0 x1 x2)^ @ x5) hg s
                       ltac:(linarith) ltac:(linarith))) as ms.
    pose proof (snd (mflow_eq p (Rmin a1 a2) (Rmax b1 b2) g q1 q2 ((e1 0 x1 x2)^ @ x5) hg (s + t)
                       ltac:(linarith) ltac:(linarith))) as mst.
    pose proof (integral_curve_shift psi Vc X _ _ s g hg) as hk.
    assert (k0 : g (s + 0) = mflow p s).
    { refine (ap g _ @ ms^). cring_paths. }
    destruct (mflow_eq (mflow p s) (Rmin a1 a2 - s) (Rmax b1 b2 - s) (fun u => g (s + u))
                ltac:(linarith) ltac:(linarith) k0 hk t ltac:(linarith) ltac:(linarith)) as [d e].
    exact (d, mst @ e^).
  Qed.

  (** Michor's 3.7, second clause: if [s] and [t] have one sign and [Fl(s + t, p)] exists, so
      does [Fl(t, Fl(s, p))], and they are equal. *)
  Theorem mflow_add_same_sign (p : M) (s t : R)
    (h : ((0 ≤ s) * (0 ≤ t)) + ((s ≤ 0) * (t ≤ 0))) (hst : flow_domain p (s + t))
    : flow_domain (mflow p s) t * (mflow p (s + t) = mflow (mflow p s) t).
  Proof.
    refine (mflow_add_back p s t (flow_domain_between p (s + t) s hst _) hst).
    destruct h as [[h1 h2] | [h1 h2]]; [left | right]; split; linarith.
  Qed.

  (** The flow inverts itself: [Fl(-t, Fl(t, p)) = p]. *)
  Theorem mflow_inverse (p : M) (t : R) (ht : flow_domain p t)
    : flow_domain (mflow p t) (- t) * (mflow (mflow p t) (- t) = p).
  Proof.
    assert (z : 0 = t + - t) by cring_paths.
    destruct (mflow_zero p) as [d0 e0].
    destruct (mflow_add_back p t (- t) ht (transport (flow_domain p) z d0)) as [d e].
    exact (d, e^ @ ap (mflow p) z^ @ e0).
  Qed.

End MaximalFlow.

(** * 3. Examples *)

Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{PropResizing} {M : Type} `{IsTopology M}
    `{!IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}.

  Local Notation Z := (vector_field_zero Uc phi psi Vc).

  (** A constant curve is an integral curve of the zero field. *)
  Example integral_curve_zero_field (p : M) (a b : R)
    : IsIntegralCurve psi Vc Z a b (fun _ => p).
  Proof. intros t _ _ f. exact (derivable_pt_lim_const (f.1 p) t). Qed.

  (** Through [p], the constant curve on [(min 0 t - 1, max 0 t + 1)]. *)
  Example curve_through_zero_field (p : M) (t : R) : CurveThrough psi Vc Z p t.
  Proof.
    pose proof (Rmin_l 0 t). pose proof (Rmin_r 0 t).
    pose proof (Rmax_l 0 t). pose proof (Rmax_r 0 t).
    refine (Rmin 0 t - 1; (Rmax 0 t + 1; ((fun _ => p); (_, _, _, _, idpath, _))));
      try linarith.
    apply integral_curve_zero_field.
  Qed.

  (** The zero field's flow is defined for all time, beyond any bounded interval. *)
  Example flow_domain_zero_field (p : M) (t : R) : flow_domain psi Vc Z p t
    := tr (curve_through_zero_field p t).

  (** The zero field's flow is the identity. *)
  Example mflow_zero_field (p : M) (t : R) : mflow Uc phi psi Vc Z p t = p.
  Proof.
    pose proof (Rmin_l 0 t). pose proof (Rmin_r 0 t).
    pose proof (Rmax_l 0 t). pose proof (Rmax_r 0 t).
    exact (snd (mflow_eq Uc phi psi Vc Z p (Rmin 0 t - 1) (Rmax 0 t + 1) (fun _ => p)
                  ltac:(linarith) ltac:(linarith) idpath (integral_curve_zero_field p _ _) t
                  ltac:(linarith) ltac:(linarith))).
  Qed.

End Examples.
