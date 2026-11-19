(** The continuous maps [C(X, F)] from a compact metric space [X] into a normed module [F],
    with the sup norm, as a normed module ([isnormedmodule_cmap]).

    A point of [CMap dX nF] is Topology/ContinuousMap's record for the metric topologies of
    [dX] and of [F]'s norm, so two maps with the same values are equal. The operations,
    taken pointwise, are continuous by Functional/ContinuousNormed, and make [CMap dX nF] a
    module over the scalars of [F] ([isleftmodule_cmap]).

    The sup norm [sup_norm f] is the least upper bound of [0] and the values [‖f x‖], found by
    the completeness of [R] with no choice, as Functional/OperatorNorm finds the operator norm.
    The values are bounded since [X] is compact (Topology/RealContinuous's
    [continuous_bounded]). It bounds each value ([sup_norm_ge]) and is below every
    non-negative bound ([sup_norm_least]), and these make it a norm. The [0] in the set keeps
    the norm of the empty space's one map at [0].

    Original; S. Axler, *Measure, Integration & Real Analysis*, Springer GTM 282 (2020),
    author's PDF dated 12 June 2026, 6.38, p. 165 ([C([0, 1])] with the sup norm a Banach
    space, of which this file proves the norm and Functional/ContinuousMapsComplete the
    completeness), and J. Lebl, *Basic Analysis II*, version 6.3, Exercise 11.2.3, p. 151 (the
    uniform norm a norm on [C(X, C)] for a compact metric space [X]), for the statements.

    Contents:
    1. The module of continuous maps
    2. The sup norm
    3. Examples

    Layer: Functional.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Subsets Monoid Ring CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Topology Require Import Space Metric RealContinuous Compact ContinuousMap.
From Quince.Functional Require Import Normed NormedInstances ContinuousNormed.

Local Open Scope hierarchy_scope.

(** * 1. The module of continuous maps *)

Section Space.

  Context `{Funext} {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {X : Type} (dX : X -> X -> R) `{!IsMetric dX}
    {F : Type} `{Plus F, Zero F, Neg F, Scalar K F} (nF : F -> R) `{!IsNormedModule F abs nF}.

  #[local] Instance open_X : Open X := open_metric dX.
  #[local] Instance open_F : Open F := open_metric (norm_dist nF).
  #[local] Instance istopology_X `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsTopology X := istopology_metric dX.
  #[local] Instance istopology_F `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsTopology F := istopology_metric (norm_dist nF).

  Definition CMap : Type := ContinuousMap X F.

  Global Instance plus_cmap `{lem : ExcludedMiddle} `{ua : Univalence} : Plus CMap
    := fun f g => Build_ContinuousMap X F _ _ (fun x => f x + g x)
                    (continuous_normed_plus abs dX nF f g _ _).

  Global Instance zero_cmap `{lem : ExcludedMiddle} `{ua : Univalence} : Zero CMap
    := Build_ContinuousMap X F _ _ (fun _ => 0) (continuous_normed_const abs dX nF 0).

  Global Instance neg_cmap `{lem : ExcludedMiddle} `{ua : Univalence} : Neg CMap
    := fun f => Build_ContinuousMap X F _ _ (fun x => - f x) (continuous_normed_neg abs dX nF f _).

  Global Instance scalar_cmap `{lem : ExcludedMiddle} `{ua : Univalence} : Scalar K CMap
    := fun c f => Build_ContinuousMap X F _ _ (fun x => scalar c (f x))
                    (continuous_normed_scalar abs dX nF c f _).

  Definition cmap_const `{lem : ExcludedMiddle} `{ua : Univalence} (v : F) : CMap
    := Build_ContinuousMap X F _ _ (fun _ => v) (continuous_normed_const abs dX nF v).

  Lemma path_cmap `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : CMap) (h : forall x, f x = g x) : f = g.
  Proof. exact (path_continuous_map_pointwise f g h). Qed.

  Global Instance isleftmodule_cmap `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsLeftModule K CMap.
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _ (Build_IsAbGroup _ _ _ _
      (Build_IsGroup _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _) _ _ _ _).
    1: exact (istrunc_equiv_istrunc _ issig_continuous_map).
    all: intros; apply path_cmap; intro; cbn.
    - exact (sg_assoc (op := plus) _ _ _).
    - exact (monoid_unit_l (op := plus) _).
    - exact (monoid_unit_r (op := plus) _).
    - exact (group_inv_l (op := plus) _).
    - exact (group_inv_r (op := plus) _).
    - exact (abgroup_comm (op := plus) _ _).
    - exact (scalar_plus_l _ _ _).
    - exact (scalar_plus_r _ _ _).
    - exact (scalar_mult _ _ _).
    - exact (scalar_one _).
  Qed.

  (** * 2. The sup norm *)

  Definition cmap_sup_set (f : X -> F) : R -> HProp
    := fun r => Build_HProp (merely ((r = 0) + {x : X & r = nF (f x)})).

  Lemma cmap_sup_set_le `{ua : Univalence}
      (f : X -> F) (c : R) (hc : 0 ≤ c) (h : forall x, nF (f x) ≤ c)
    : is_upper_bound (cmap_sup_set f) c.
  Proof.
    intros r p. strip_truncations. destruct p as [p | [x p]].
    - exact (transport (fun w => w ≤ c) p^ hc).
    - exact (transport (fun w => w ≤ c) p^ (h x)).
  Qed.

  Context (cX : IsCompact (⊤ : X -> HProp)).

  Lemma cmap_sup_set_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : CMap) : bound (cmap_sup_set f).
  Proof.
    pose proof (continuous_bounded dX _ (continuous_norm_comp abs dX nF f _) cX) as b.
    strip_truncations. destruct b as [M h].
    refine (tr (Rabs M; cmap_sup_set_le f _ (Rabs_pos M) (fun x => _))).
    pose proof (Rle_abs (nF (f x))). pose proof (h x). pose proof (Rle_abs M). linarith.
  Qed.

  Definition sup_norm `{lem : ExcludedMiddle} `{ua : Univalence} (f : CMap) : R
    := (completeness (cmap_sup_set f) (cmap_sup_set_bound f) (tr (0; tr (inl idpath)))).1.

  Definition sup_norm_is_lub `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : CMap) : is_lub (cmap_sup_set f) (sup_norm f)
    := (completeness (cmap_sup_set f) (cmap_sup_set_bound f) (tr (0; tr (inl idpath)))).2.

  Lemma sup_norm_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (f : CMap) : 0 ≤ sup_norm f.
  Proof. exact (fst (sup_norm_is_lub f) 0 (tr (inl idpath))). Qed.

  Lemma sup_norm_ge `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : CMap) (x : X) : nF (f x) ≤ sup_norm f.
  Proof. exact (fst (sup_norm_is_lub f) _ (tr (inr (x; idpath)))). Qed.

  Lemma sup_norm_least `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : CMap) (c : R) (hc : 0 ≤ c) (h : forall x, nF (f x) ≤ c)
    : sup_norm f ≤ c.
  Proof. exact (snd (sup_norm_is_lub f) c (cmap_sup_set_le f c hc h)). Qed.

  Lemma sup_norm_triangle `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : CMap) : sup_norm (f + g) ≤ sup_norm f + sup_norm g.
  Proof.
    pose proof (sup_norm_nonneg f). pose proof (sup_norm_nonneg g).
    apply sup_norm_least; [linarith | intro x].
    pose proof (normed_triangle (abs := abs) (nrm := nF) (f x) (g x)).
    pose proof (sup_norm_ge f x). pose proof (sup_norm_ge g x).
    cbn. linarith.
  Qed.

  (** Each direction is the least-bound property; the second divides by [abs c] where that
      is positive. *)
  Lemma sup_norm_scalar `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : K) (f : CMap) : sup_norm (scalar c f) = abs c * sup_norm f.
  Proof.
    pose proof (absval_nonneg (abs := abs) c) as hc.
    apply Rle_antisym.
    - apply sup_norm_least; [exact (Rmult_le_pos _ _ hc (sup_norm_nonneg f)) | intro x].
      cbn. rewrite (normed_scalar (abs := abs) (nrm := nF)).
      exact (Rmult_le_compat_l _ _ _ hc (sup_norm_ge f x)).
    - destruct hc as [l | e].
      + pose proof (sup_norm_nonneg (scalar c f)) as h0.
        assert (p : 0 ≤ 1 / abs c) by exact (Rlt_le_incl _ _ (Rdiv_pos _ _ Rlt_0_1 l)).
        assert (m : sup_norm f ≤ 1 / abs c * sup_norm (scalar c f)).
        { apply sup_norm_least; [exact (Rmult_le_pos _ _ p h0) | intro x].
          pose proof (sup_norm_ge (scalar c f) x) as h1. cbn in h1.
          rewrite (normed_scalar (abs := abs) (nrm := nF)) in h1.
          refine (Rle_rewrite_l (_ : 1 / abs c * (abs c * nF (f x)) = _)
                    (Rmult_le_compat_l _ _ _ p h1)).
          cfield_paths. repeat split; positivity. }
        refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ l) m)).
        cfield_paths. repeat split; positivity.
      + rewrite <- e.
        refine (Rle_rewrite_l _ (sup_norm_nonneg (scalar c f))). cring_paths.
  Qed.

  Lemma sup_norm_zero_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : CMap) (e : sup_norm f = 0) : f = 0.
  Proof.
    apply path_cmap. intro x.
    apply (normed_zero (abs := abs) (nrm := nF)).
    apply Rle_antisym.
    - exact (Rle_rewrite_r e (sup_norm_ge f x)).
    - exact (normed_nonneg (abs := abs) (nrm := nF) _).
  Qed.

  Global Instance isnormedmodule_cmap `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsNormedModule CMap abs sup_norm.
  Proof.
    split.
    - exact isleftmodule_cmap.
    - exact sup_norm_nonneg.
    - exact sup_norm_zero_eq.
    - exact sup_norm_scalar.
    - exact sup_norm_triangle.
  Qed.

  (** On an inhabited space, a constant map has the norm of its value. *)
  Lemma sup_norm_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (x0 : X) (v : F) : sup_norm (cmap_const v) = nF v.
  Proof.
    apply Rle_antisym.
    - exact (sup_norm_least _ _ (normed_nonneg (abs := abs) v) (fun _ => Rle_refl _)).
    - exact (sup_norm_ge (cmap_const v) x0).
  Qed.

End Space.

#[global] Arguments CMap {X} dX {F _ _} nF.

(** * 3. Examples *)

Example cmap_plus_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (dX : X -> X -> R) `{!IsMetric dX}
  (f g : CMap dX Rabs) (x : X)
  : (f + g) x = f x + g x := idpath.

Example cmap_const_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (dX : X -> X -> R) `{!IsMetric dX} (v : R) (x : X)
  : cmap_const Rabs dX Rabs v x = v := idpath.

Example cmap_sup_set_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (dX : X -> X -> R) `{!IsMetric dX}
  (f : CMap dX Rabs) : cmap_sup_set Rabs f 0
  := tr (inl idpath).

Example cmap_scalar_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (dX : X -> X -> R) `{!IsMetric dX}
  (c : R) (f : CMap dX Rabs) (x : X)
  : scalar c f x = c * f x := idpath.

(** The norm of the zero map is [0]. *)
Example sup_norm_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (dX : X -> X -> R) `{!IsMetric dX}
  (cX : @IsCompact X (open_metric dX) ⊤)
  : sup_norm Rabs dX Rabs cX 0 = 0
  := normed_norm_zero Rabs (sup_norm Rabs dX Rabs cX).
