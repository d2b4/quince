(** The polynomials in [u x = cos (c x + c (M + 1))], for [M ≥ 0] and
    [c = π / (2 (M + 1))], are dense in the
    continuous functions on [[-(M + 1), M + 1]] ([approx_poly_cos]).
    There [c x + c (M + 1)] runs over [[0, π]], where [cos] is
    strictly decreasing, so [u] separates points and the polynomials in
    [u] form a function algebra that does ([poly_algebra]); the
    Stone-Weierstrass theorem applies. Every value of [u] is taken on
    the interval ([ucos_value]).

    Original, a step of Lévy's uniqueness theorem
    ([Statistics/CharFnCompact]).

    Contents:
    1. Polynomials in [u] on the interval
    2. Examples

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity TrigSeries TrigDerivative PolyFun Pi
  CosPi.
From Quince.Topology Require Import Space Metric Compact RealMetric RealContinuous CompactInterval
  CompactSubspace FunctionAlgebra.
From Quince.Probability Require Import StoneWeierstrass.

Local Open Scope hierarchy_scope.

#[local] Existing Instance open_R.

(** * 1. Polynomials in [u] on the interval *)

Section Interval.

  Context `{Funext} (M : R) (M0 : 0 ≤ M).

  Definition ucos_scale `{lem : ExcludedMiddle} `{ua : Univalence} : R := pi / ((M + 1) + (M + 1)).

  (** [u x = cos (c x + c (M + 1))], for [c = π / (2 (M + 1))]. *)
  Definition ucos `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : R := cos (ucos_scale * x + ucos_scale * (M + 1)).

  Definition cos_interval `{ua : Univalence} : R -> HProp := closed_interval (- (M + 1)) (M + 1).

  Definition cos_interval_space `{ua : Univalence} : Type := {x : R & cos_interval x}.

  Definition cos_interval_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      : cos_interval_space -> cos_interval_space -> R
    := sub_dist Rdist cos_interval.

  #[local] Instance open_cos_interval `{lem : ExcludedMiddle} `{ua : Univalence}
      : Open cos_interval_space := open_metric cos_interval_dist.

  Lemma ucos_scale_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < ucos_scale.
  Proof.
    pose proof Rlt_0_1. assert (h : 0 < (M + 1) + (M + 1)) by linarith.
    exact (Rdiv_pos _ _ pi_pos h).
  Qed.

  Lemma ucos_scale_turn `{lem : ExcludedMiddle} `{ua : Univalence}
      : ucos_scale * (M + 1) + ucos_scale * (M + 1) = pi.
  Proof.
    pose proof Rlt_0_1. assert (h : 0 < (M + 1) + (M + 1)) by linarith.
    unfold ucos_scale. cfield_paths. exact (Rlt_neq _ h).
  Qed.

  Lemma ucos_decreasing `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R)
    : cos_interval x -> cos_interval y -> x < y -> ucos y < ucos x.
  Proof.
    intros [hx _] [_ hy] xy. pose proof ucos_scale_pos as c0. pose proof ucos_scale_turn as ct.
    unfold ucos. apply cos_decreasing_pi.
    - pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ c0) (ltac:(linarith) : 0 ≤ x + (M + 1))).
      assert (e : ucos_scale * (x + (M + 1)) = ucos_scale * x + ucos_scale * (M + 1))
        by cring_paths.
      linarith.
    - pose proof (Rmult_lt_compat_l _ _ _ c0 xy). linarith.
    - pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ c0) hy). linarith.
  Qed.

  (** Every value of [u] is a value on the interval. *)
  Lemma ucos_value `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : {y : R & (cos_interval y * (ucos y = ucos t))%type}.
  Proof.
    pose proof ucos_scale_pos as c0. pose proof ucos_scale_turn as ct.
    destruct (cos_value_pi (ucos_scale * t + ucos_scale * (M + 1))) as [s [[s0 s1] e]].
    exists (s / ucos_scale - (M + 1)).
    assert (k : ucos_scale * (s / ucos_scale - (M + 1)) + ucos_scale * (M + 1) = s)
      by (cfield_paths; exact (Rlt_neq _ c0)).
    refine (_, _).
    - assert (k' : ucos_scale * (s / ucos_scale) = s)
        by (cfield_paths; exact (Rlt_neq _ c0)).
      split.
      + assert (l : ucos_scale * 0 ≤ ucos_scale * (s / ucos_scale)).
        { assert (z0 : ucos_scale * 0 = 0) by cring_paths. rewrite z0, k'. exact s0. }
        pose proof (Rmult_le_reg_l _ _ _ c0 l). cbn. linarith.
      + assert (l : ucos_scale * (s / ucos_scale) ≤ ucos_scale * ((M + 1) + (M + 1))).
        { assert (z0 : ucos_scale * ((M + 1) + (M + 1)) = pi)
            by (rewrite <- ct; cring_paths).
          rewrite z0, k'. exact s1. }
        pose proof (Rmult_le_reg_l _ _ _ c0 l). cbn. linarith.
    - unfold ucos. rewrite k. exact e.
  Qed.

  Lemma cos_interval_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : R -> R) (ch : forall y, continuity_pt h y)
    : IsContinuous (fun x : cos_interval_space => h x.1).
  Proof.
    apply (continuous_real_iff cos_interval_dist). intros x e he.
    refine (Trunc_rec _ (continuity_pt_full h x.1 (ch x.1) e he)). intros [r [r0 hr]].
    apply tr. exists r. split; [exact r0|]. intros y hy.
    unfold cos_interval_dist, sub_dist in hy. rewrite Rdist_sym in hy.
    exact (hr y.1 hy).
  Qed.

  Lemma ucos_continuity `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : continuity_pt ucos y.
  Proof.
    refine (continuity_pt_comp (fun x => ucos_scale * x + ucos_scale * (M + 1)) cos y _
              (continuity_pt_cos _)).
    refine (polyfun_continuous _
              (polyfun_ext _ _ _ (polyfun_affine (ucos_scale * (M + 1)) ucos_scale)) y).
    intro x. cring_paths.
  Qed.

  (** The polynomials in [u], on the interval. *)
  Definition poly_algebra `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : cos_interval_space -> R) : HProp
    := Build_HProp (merely {q : R -> R & (IsPolyFun q * forall x, f x = q (ucos x.1))%type}).

  Global Instance isfunctionalgebra_poly_algebra `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsFunctionAlgebra poly_algebra.
  Proof.
    constructor.
    - intro c. apply tr. exists (fun _ => c). exact (polyfun_const c, fun _ => idpath).
    - intros f g hf hg. strip_truncations. destruct hf as [q1 [p1 e1]], hg as [q2 [p2 e2]].
      apply tr. exists (fun y => q1 y + q2 y). refine (polyfun_plus _ _ p1 p2, fun x => _).
      rewrite e1, e2. reflexivity.
    - intros f g hf hg. strip_truncations. destruct hf as [q1 [p1 e1]], hg as [q2 [p2 e2]].
      apply tr. exists (fun y => q1 y * q2 y). refine (polyfun_mult _ _ p1 p2, fun x => _).
      rewrite e1, e2. reflexivity.
  Qed.

  Lemma poly_algebra_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : cos_interval_space -> R) (hf : poly_algebra f)
    : IsContinuous f.
  Proof.
    assert (hp : forall U : cos_interval_space -> HProp, IsHProp (is_open U)).
    { intro U. rewrite (open_metric_at cos_interval_dist U). exact _. }
    assert (IsHProp (IsContinuous f)) by (unfold IsContinuous; exact _).
    revert hf. apply Trunc_rec. intros [q [p e]].
    rewrite (path_forall _ _ e).
    exact (cos_interval_continuous (fun y => q (ucos y))
             (fun y => continuity_pt_comp ucos q y (ucos_continuity y)
                         (polyfun_continuous q p _))).
  Qed.

  Lemma poly_algebra_separates `{lem : ExcludedMiddle} `{ua : Univalence}
      : separates_points poly_algebra.
  Proof.
    intros x y hxy. apply tr. exists (fun w : cos_interval_space => ucos w.1). split.
    - apply tr. exists idmap. exact (polyfun_id, fun _ => idpath).
    - intro e. apply hxy. apply path_sigma_hprop.
      destruct (Rle_lt_dec x.1 y.1) as [l | l].
      + destruct (Rle_lt_dec y.1 x.1) as [m | m].
        * exact (Rle_antisym _ _ l m).
        * pose proof (ucos_decreasing _ _ x.2 y.2 m). rewrite e in X.
          destruct (Rlt_irrefl _ X).
      + pose proof (ucos_decreasing _ _ y.2 x.2 l). rewrite e in X.
        destruct (Rlt_irrefl _ X).
  Qed.

  (** A polynomial [q] with [|q (u x) - g x| < ε] on the interval. *)
  Theorem approx_poly_cos `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (cg : forall y, continuity_pt g y) (eps : R) (he : 0 < eps)
    : merely {q : R -> R & (IsPolyFun q
                            * forall x, cos_interval x -> Rabs (q (ucos x) - g x) < eps)%type}.
  Proof.
    (* The compactness term is given inline, as in [ExpSpan.exp_span_dense]. *)
    pose proof (stone_weierstrass cos_interval_dist
                  (compact_subspace Rdist cos_interval (compact_interval (- (M + 1)) (M + 1)))
                  poly_algebra poly_algebra_continuous poly_algebra_separates
                  (fun x => g x.1) (cos_interval_continuous g cg) eps he) as k.
    strip_truncations. destruct k as [f [hf hb]]. strip_truncations.
    destruct hf as [q [p e]]. apply tr. exists q. refine (p, fun x hx => _).
    pose proof (hb (x; hx)) as k. rewrite e in k. exact k.
  Qed.

End Interval.

(** * 2. Examples *)

Section Examples.

  Context `{Funext}.

  Example ucos_scale_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (M : R) : ucos_scale M = pi / ((M + 1) + (M + 1)) := idpath.

  Example ucos_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (M x : R) : ucos M x = cos (ucos_scale M * x + ucos_scale M * (M + 1)) := idpath.

  Example cos_interval_at `{ua : Univalence} (M x : R)
    : cos_interval M x = closed_interval (- (M + 1)) (M + 1) x := idpath.

  Example cos_interval_dist_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (M x y : R) (hx : cos_interval M x) (hy : cos_interval M y)
    : cos_interval_dist M (x; hx) (y; hy) = Rdist x y := idpath.

  (** [u] itself is in the algebra, as [q = id]. *)
  Example poly_algebra_ucos `{lem : ExcludedMiddle} `{ua : Univalence}
      (M : R) : poly_algebra M (fun w => ucos M w.1)
    := tr (idmap; (polyfun_id, fun _ => idpath)).

  (** At [M = 0], [u (-1) = cos 0 = 1]. *)
  Example ucos_left_end `{lem : ExcludedMiddle} `{ua : Univalence} : ucos 0 (- 1) = 1.
  Proof.
    unfold ucos. assert (e : ucos_scale 0 * - 1 + ucos_scale 0 * (0 + 1) = 0) by cring_paths.
    rewrite e. exact cos_0.
  Qed.

End Examples.
