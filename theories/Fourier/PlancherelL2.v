(** The Fourier transform on complex [L²(R)], as pairs of real classes ([Measure/L2Complex]). The
    part [L¹ ∩ L²] ([L1L2]) is dense ([l1_l2_dense], by [Measure/L2Truncate]), the transform on it
    is an isometry by [Fourier/Plancherel] ([fourier_part_iso]), and so it extends to an isometry
    from [L²(R)] to itself ([fourier_l2_map], [fourier_l2_iso], [fourier_l2_norm], by
    [Topology/IsometricExtension]), with value [f̂] on the part ([fourier_l2]).

    Original, following Axler, *Measure, Integration & Real Analysis* (Springer GTM 282, 2020;
    author's PDF dated 12 June 2026), 11.86 (p. 376). Axler's [F] is a bounded linear operator; only
    the isometry and the agreement with [f̂] on [L¹ ∩ L²] are stated here, not linearity.

    Contents:
    1. The part
    2. The transform on the part
    3. The extension
    4. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Colimits.Quotient.
From Quince.Hierarchy Require Import Notations Monoid Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Sqrt Complex ComplexModulus.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space Metric CompleteMetric InnerNorm Hilbert
  IsometricExtension.
From Quince.Measure Require Import MeasurableMap Borel ExtendedReal Measure MeasurableReal
  Integrable IntegralLinear LpIntegrable L2Inner L2Hilbert L2Complex L2Truncate LebesgueBorel
  IntegralDilate ComplexIntegral ShearedPlane.
From Quince.Fourier Require Import Transform GaussL2 PlancherelLimit Plancherel.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section PlancherelL2.

  Local Notation L2 := (L2C lebesgue).
  Local Notation d2 := (inner_dist (l2c_inner lebesgue)).

  (** * 1. The part *)

  Definition L1L2 `{lem : ExcludedMiddle} `{ua : Univalence}
      : Type
    := {g : R -> C & {_ : IsCIntegrable lebesgue g
        & {_ : IsLp lebesgue 2 (fun x => Re (g x)) & IsLp lebesgue 2 (fun x => Im (g x))}}}.

  Definition l1l2_class `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : L1L2) : L2 := l2c_of lebesgue a.1 a.2.2.1 a.2.2.2.

  (** The pair of a cut of each part of a pair of [L²] functions. *)
  Local Definition cut_part `{lem : ExcludedMiddle} `{ua : Univalence}
      (f1 f2 : R -> R) (n m : nat) (x : R) : C
    := Build_C (cutoff f1 n x) (cutoff f2 m x).

  Theorem l1_l2_dense `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (u : L2) (e : R) (he : 0 < e)
    : merely {a : L1L2 & d2 u (l1l2_class a) < e}.
  Proof.
    destruct u as [u1 u2]. revert u1.
    srapply Quotient_ind_hprop. intros [f1 L1]. revert u2.
    srapply Quotient_ind_hprop. intros [f2 L2'].
    pose proof (cutoff_near f1 (e / 2) (Rhalf_pos e he)) as k1.
    pose proof (cutoff_near f2 (e / 2) (Rhalf_pos e he)) as k2.
    strip_truncations. destruct k1 as [n k1], k2 as [m k2].
    pose (c := Build_IsCIntegrable lebesgue (cut_part f1 f2 n m)
                 (integrable_cutoff f1 n) (integrable_cutoff f2 m)).
    refine (tr ((cut_part f1 f2 n m; (c; (islp_cutoff f1 n; islp_cutoff f2 m))); _)).
    refine (Rle_lt_trans _ _ _ (dist_le_parts lebesgue _ _) _).
    rewrite <- (Rhalf_sum e). exact (Rplus_lt_compat _ _ _ _ k1 k2).
  Qed.

  (** * 2. The transform on the part *)

  (** [plancherel_re] wants its [L²] proofs below its [L¹] proof, and density gives them above, so
      they are lowered here (pitfalls.md, Universes). *)
  Local Notation cl ch := (choice_lift (ch := ch)).

  (** GaussL2's [islp_lift], with the [L¹] and the [L²] proof at separate levels: a lemma would have
      them merged by minimization. *)
  Local Notation islp_lower ch h I L
    := (islp_two_of_square lebesgue h
          (IsMeasurableMap0 := integrable_measurable lebesgue
             (IsIntegrable := integrable_lift h I (HasTrChoice0 := cl ch)))
          (IsIntegrable0 := integrable_lift _ (integrable_square_l2 lebesgue h (IsLp0 := L))
             (HasTrChoice0 := cl ch))).

  Lemma fourier_part_re `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (g : R -> C) (c : IsCIntegrable lebesgue g)
    (r : IsLp lebesgue 2 (fun x => Re (g x))) (i : IsLp lebesgue 2 (fun x => Im (g x)))
    : IsLp lebesgue 2 (fun t => Re (fourier_transform g t)).
  Proof.
    exact (plancherel_re g (I := cintegrable_lift g c (HasTrChoice0 := cl ch))
             (r := islp_lower ch (fun x => Re (g x))
                     (cintegrable_re lebesgue (IsCIntegrable := c)) r)
             (i := islp_lower ch (fun x => Im (g x))
                     (cintegrable_im lebesgue (IsCIntegrable := c)) i)).
  Qed.

  Lemma fourier_part_im `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (g : R -> C) (c : IsCIntegrable lebesgue g)
    (r : IsLp lebesgue 2 (fun x => Re (g x))) (i : IsLp lebesgue 2 (fun x => Im (g x)))
    : IsLp lebesgue 2 (fun t => Im (fourier_transform g t)).
  Proof.
    exact (plancherel_im g (I := cintegrable_lift g c (HasTrChoice0 := cl ch))
             (r := islp_lower ch (fun x => Re (g x))
                     (cintegrable_re lebesgue (IsCIntegrable := c)) r)
             (i := islp_lower ch (fun x => Im (g x))
                     (cintegrable_im lebesgue (IsCIntegrable := c)) i)).
  Qed.

  Definition l1l2_fourier `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (a : L1L2) : L2
    := l2c_of lebesgue (fourier_transform a.1)
         (fourier_part_re a.1 a.2.1 a.2.2.1 a.2.2.2) (fourier_part_im a.1 a.2.1 a.2.2.1 a.2.2.2).

  Local Notation ip := (l2c_inner lebesgue).

  (** The inner product of a difference, as one integral. *)
  Local Lemma l2c_minus_inner `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (p q : R -> C)
    (r1 : IsLp lebesgue 2 (fun x => Re (p x))) (i1 : IsLp lebesgue 2 (fun x => Im (p x)))
    (r2 : IsLp lebesgue 2 (fun x => Re (q x))) (i2 : IsLp lebesgue 2 (fun x => Im (q x)))
    : ip (l2c_of lebesgue p r1 i1 - l2c_of lebesgue q r2 i2)
         (l2c_of lebesgue p r1 i1 - l2c_of lebesgue q r2 i2)
      = integral lebesgue (fun x => C_norm_sq (p x - q x)).
  Proof.
    pose proof (islp_minus lebesgue 2 one_le_two (fun x => Re (p x)) (fun x => Re (q x))) as a.
    pose proof (islp_minus lebesgue 2 one_le_two (fun x => Im (p x)) (fun x => Im (q x))) as b.
    pose proof (integrable_square_l2 lebesgue _ (IsLp0 := a)) as sa.
    pose proof (integrable_square_l2 lebesgue _ (IsLp0 := b)) as sb.
    exact (integral_plus lebesgue _ _ (IsIntegrable0 := sa) (IsIntegrable1 := sb))^.
  Qed.

  Local Lemma l2c_self_inner `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (p : R -> C)
    (r : IsLp lebesgue 2 (fun x => Re (p x))) (i : IsLp lebesgue 2 (fun x => Im (p x)))
    : ip (l2c_of lebesgue p r i) (l2c_of lebesgue p r i)
      = integral lebesgue (fun x => C_norm_sq (p x)).
  Proof.
    pose proof (integrable_square_l2 lebesgue _ (IsLp0 := r)) as sa.
    pose proof (integrable_square_l2 lebesgue _ (IsLp0 := i)) as sb.
    exact (integral_plus lebesgue _ _ (IsIntegrable0 := sa) (IsIntegrable1 := sb))^.
  Qed.

  (** One integral at two levels of its position 4, the level of the sets: [integral_dilate] at [1]
      lowers it, and no [integral_relevel] does (pitfalls.md, Universes). *)
  Local Lemma integral_lower `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (f : R -> R) (m : IsMeasurableMap f)
    : integral lebesgue f = integral lebesgue f.
  Proof.
    assert (n : (1 : R) <> 0) by exact R1_neq_R0.
    refine (ap _ (path_forall _ _ (fun x => ap f (Rmult_1_l x)^)) @ integral_dilate 1 n f @ _).
    rewrite Rabs_R1. pose proof (Rinv_l 1 R1_neq_R0) as i.
    refine (ap (fun t => t * _) (_ @ i) @ _); cring_paths.
  Qed.

  Local Lemma measurable_norm_parts `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : R -> C) (a : IsMeasurableMap (fun x => Re (p x)))
    (b : IsMeasurableMap (fun x => Im (p x)))
    : IsMeasurableMap (fun x => C_norm_sq (p x)).
  Proof.
    exact (measurable_real_plus _ _ (IsMeasurableMap0 := measurable_real_mult _ _)
             (IsMeasurableMap1 := measurable_real_mult _ _)).
  Qed.

  Local Lemma cintegrable_minus' `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (p q : R -> C)
    `{!IsCIntegrable lebesgue p} `{!IsCIntegrable lebesgue q}
    : IsCIntegrable lebesgue (fun x => p x - q x).
  Proof.
    pose proof (cintegrable_re lebesgue (g := p)) as ra.
    pose proof (cintegrable_im lebesgue (g := p)) as ia.
    pose proof (cintegrable_re lebesgue (g := q)) as rb.
    pose proof (cintegrable_im lebesgue (g := q)) as ib.
    split.
    - exact (integrable_plus lebesgue _ _ (IsIntegrable1 := integrable_opp lebesgue _)).
    - exact (integrable_plus lebesgue _ _ (IsIntegrable1 := integrable_opp lebesgue _)).
  Qed.

  (** Plancherel for a difference. *)
  Local Lemma plancherel_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (p q P Q : R -> C)
    (c : IsCIntegrable lebesgue (fun x => p x - q x))
    (r : IsLp lebesgue 2 (fun x => Re (p x - q x))) (i : IsLp lebesgue 2 (fun x => Im (p x - q x)))
    (m m1 : IsMeasurableMap (fun x => C_norm_sq (p x - q x)))
    (h : forall t, fourier_transform (fun x => p x - q x) t = P t - Q t)
    : integral lebesgue (fun t => C_norm_sq (P t - Q t))
      = integral lebesgue (fun x => C_norm_sq (p x - q x)).
  Proof.
    refine (_ @ plancherel (ch := cl ch) (fun x => p x - q x) (I := c) (r := r)
                  (i := i)
            @ integral_lower (HasTrChoice0 := cl ch) _ m1
            @ integral_lower (HasTrChoice0 := cl ch) _ m).
    apply ap, path_forall. intros t. apply ap. exact (h t)^.
  Qed.

  Theorem fourier_part_iso `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (a b : L1L2)
    : d2 (l1l2_fourier a) (l1l2_fourier b) = d2 (l1l2_class a) (l1l2_class b).
  Proof.
    destruct a as [p [ca [ra ia]]], b as [q [cb [rb ib]]].
    pose proof (cintegrable_minus' p q
                  (IsCIntegrable0 := cintegrable_lift p ca (HasTrChoice0 := cl ch))
                  (IsCIntegrable1 := cintegrable_lift q cb (HasTrChoice0 := cl ch))) as c.
    refine (ap sqrt _).
    refine (l2c_minus_inner _ _ _ _ _ _ @ _ @ (l2c_minus_inner _ _ _ _ _ _)^).
    pose proof (cintegrable_re lebesgue (IsCIntegrable := c)) as cr.
    pose proof (cintegrable_im lebesgue (IsCIntegrable := c)) as ci.
    pose proof (islp_minus lebesgue 2 one_le_two (fun x => Re (p x)) (fun x => Re (q x))
                  (IsLp0 := ra) (IsLp1 := rb)) as r.
    pose proof (islp_minus lebesgue 2 one_le_two (fun x => Im (p x)) (fun x => Im (q x))
                  (IsLp0 := ia) (IsLp1 := ib)) as i.
    pose proof (integrable_plus lebesgue _ _
                  (IsIntegrable0 := integrable_square_l2 lebesgue _ (IsLp0 := r))
                  (IsIntegrable1 := integrable_square_l2 lebesgue _ (IsLp0 := i))) as si.
    change (IsIntegrable lebesgue (fun x => C_norm_sq (p x - q x))) in si.
    pose proof (integrable_measurable lebesgue
                  (IsIntegrable := integrable_lift _ si
                     (HasTrChoice0 := cl ch))) as ms.
    exact (plancherel_minus p q _ _ c
             (islp_lower ch (fun x => Re (p x - q x)) cr r)
             (islp_lower ch (fun x => Im (p x - q x)) ci i)
             (measurable_norm_parts (fun x => p x - q x)
                (lp_measurable lebesgue (IsLp := r)) (lp_measurable lebesgue (IsLp := i)))
             ms
             (fourier_transform_minus p q
                (IsCIntegrable0 := cintegrable_lift p ca (HasTrChoice0 := cl ch))
                (IsCIntegrable1 := cintegrable_lift q cb (HasTrChoice0 := cl ch)))).
  Qed.

  (** * 3. The extension *)

  Local Lemma iscomplete_l2c `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} : IsComplete d2.
  Proof. exact (hilbert_complete (IsHilbert := ishilbert_l2c lebesgue)). Qed.

  Local Lemma ismetric_d2 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} : IsMetric d2.
  Proof. exact _. Qed.

  Definition fourier_l2_map `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} : L2 -> L2
    := isometric_extension_map d2 d2 l1l2_class (l1l2_fourier (ch := cl ch))
         (fourier_part_iso (ch := cl ch)) (l1_l2_dense (HasTrChoice0 := cl ch))
         (IsMetric0 := ismetric_d2 (HasTrChoice0 := cl ch))
         (IsMetric1 := ismetric_d2 (HasTrChoice0 := cl ch))
         (HasTrChoice0 := cl ch) (IsComplete0 := iscomplete_l2c (HasTrChoice0 := cl ch)).

  Theorem fourier_l2_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (a : L1L2)
    : fourier_l2_map (ch := ch) (l1l2_class a) = l1l2_fourier a (ch := cl ch).
  Proof. exact (isometric_extension_at _ _ _ _ _ _ _). Qed.

  Theorem fourier_l2_iso `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (u v : L2)
    : let _ : HasTrChoice 0 nat := cl ch in
      d2 (fourier_l2_map (ch := ch) u) (fourier_l2_map (ch := ch) v) = d2 u v.
  Proof. intros c. exact (isometric_extension_iso _ _ _ _ _ _ _ _). Qed.

  (** The zero function is a point of the part, with transform zero. *)
  Local Definition l1l2_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} : L1L2
    := ((fun _ => (0 : C)) ; (Build_IsCIntegrable lebesgue (fun _ => (0 : C))
                                (integrable_zero lebesgue) (integrable_zero lebesgue) ;
                              (islp_zero lebesgue 2 ; islp_zero lebesgue 2))).

  Local Lemma class_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} : l1l2_class l1l2_zero = 0.
  Proof.
    apply (inner_self_zero ip). unfold l1l2_class.
    refine (l2c_self_inner _ _ _ @ _).
    refine (_ @ integral_zero lebesgue).
    apply ap, path_forall. intros x. unfold C_norm_sq. cbn. cring_paths.
  Qed.

  Local Lemma fourier_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} : l1l2_fourier l1l2_zero = 0.
  Proof.
    apply (inner_self_zero ip). unfold l1l2_fourier.
    refine (l2c_self_inner _ _ _ @ _).
    refine (plancherel (ch := cl ch) (fun _ => 0)
              (I := l1l2_zero.2.1) (r := islp_zero lebesgue 2) (i := islp_zero lebesgue 2) @ _).
    refine (_ @ integral_zero lebesgue).
    apply ap, path_forall. intros x. unfold C_norm_sq. cbn. cring_paths.
  Qed.

  Local Lemma minus_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (u : L2) : u - 0 = u.
  Proof.
    pose proof (isleftmodule_l2c lebesgue) as m.
    assert (n : - (0 : L2) = 0).
    { refine ((monoid_unit_r _)^ @ group_inv_l _). }
    rewrite n. exact (monoid_unit_r u).
  Qed.

  Local Lemma fourier_l2_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat}
    : let _ : HasTrChoice 0 nat := cl ch in fourier_l2_map (ch := ch) 0 = 0.
  Proof.
    intros c0.
    exact (ap (fourier_l2_map (ch := ch)) class_zero^ @ fourier_l2_at (ch := ch) _ @ fourier_zero).
  Qed.

  (** The map keeps the norm. *)
  Theorem fourier_l2_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (u : L2)
    : let _ : HasTrChoice 0 nat := cl ch in
      ip (fourier_l2_map (ch := ch) u) (fourier_l2_map (ch := ch) u) = ip u u.
  Proof.
    intros c0.
    pose proof (fourier_l2_iso (ch := ch) u 0) as e.
    cbn zeta in e. rewrite fourier_l2_zero in e. unfold inner_dist in e. rewrite !minus_zero in e.
    rewrite <- (inner_norm_square ip (fourier_l2_map (ch := ch) u)),
            <- (inner_norm_square ip u), e.
    reflexivity.
  Qed.

  (** The Fourier transform on [L²(R)] agrees with [f̂] on [L¹ ∩ L²]. *)
  Theorem fourier_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (g : R -> C) (c : IsCIntegrable lebesgue g)
    (r : IsLp lebesgue 2 (fun x => Re (g x))) (i : IsLp lebesgue 2 (fun x => Im (g x)))
    : fourier_l2_map (ch := ch) (l2c_of lebesgue g r i)
      = l2c_of lebesgue (fourier_transform g) (fourier_part_re g c r i (ch := cl ch))
          (fourier_part_im g c r i (ch := cl ch)).
  Proof. exact (fourier_l2_at (ch := ch) (g; (c; (r; i)))). Qed.

  (** * 4. Examples *)

  Example l1l2_class_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : L1L2) : l1l2_class a = l2c_of lebesgue a.1 a.2.2.1 a.2.2.2
    := idpath.

  Example cut_part_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (f1 f2 : R -> R) (n m : nat) (x : R)
    : Re (cut_part f1 f2 n m x) = cutoff f1 n x
    := idpath.

  Example l1l2_fourier_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (a : L1L2)
    : l1l2_fourier a
      = l2c_of lebesgue (fourier_transform a.1) (fourier_part_re a.1 a.2.1 a.2.2.1 a.2.2.2)
          (fourier_part_im a.1 a.2.1 a.2.2.1 a.2.2.2)
    := idpath.

  Example fourier_l2_map_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (u : L2)
    : fourier_l2_map (ch := ch) u
      = isometric_extension_map d2 d2 l1l2_class (l1l2_fourier (ch := cl ch))
          (fourier_part_iso (ch := cl ch)) (l1_l2_dense (HasTrChoice0 := cl ch))
          (IsMetric0 := ismetric_d2 (HasTrChoice0 := cl ch))
          (IsMetric1 := ismetric_d2 (HasTrChoice0 := cl ch))
          (HasTrChoice0 := cl ch) (IsComplete0 := iscomplete_l2c (HasTrChoice0 := cl ch)) u
    := idpath.

End PlancherelL2.
