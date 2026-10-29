(** Measurable functions into the reals. A function [f : X -> R] on a
    σ-algebra is measurable for the Borel σ-algebra [measurable_R] as
    soon as every set [f x ≤ t] is measurable: an open subset of [R] is
    the union of the grid intervals inside it (RealGrid), and the
    preimage of an open interval is an intersection of two such sets
    and their complements. Constants are measurable, as are continuous
    functions of a measurable one; sums by the grid points between two
    reals (RealDense), so partial sums of a sequence, and products, as
    [f g = ((f + g)^2 - (f - g)^2) / 4]; and maxima and minima.
    Pointwise limits are in Measure/MeasurableLimit.

    Original; Folland, *Real Analysis*, section 2.1 (Propositions 2.3,
    2.6 and 2.7 for real-valued functions), for the statements.

    Contents:
    1. The ray criterion
    2. Constants, continuous images, maxima and minima
    3. Sums and products
    4. Constants into any σ-algebra, and finite sums

    Layer: Measure.
    Dependencies: SigmaAlgebra, SigmaGenerated, Borel, MeasurableMap,
    IntervalLength, RealGrid, RealDense; Topology Space, RealMetric;
    Analysis Sequences, Continuity; Numbers Linarith; Reals Axioms, Derived,
    Ring, Order, Inequalities, Archimedean, Dist, MinMax; Hierarchy
    Operations, Notations, Orders, RangeSum, HPropLattice,
    CompleteLattice, Subsets, Fin; Combinatorics ListSum; HoTT Basics, Types, Truncations,
    Spaces.Nat.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum
 HPropLattice CompleteLattice Subsets Fin.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean Dist MinMax.
From Quince.Analysis Require Import Sequences Continuity.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space RealMetric.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated Borel MeasurableMap
  IntervalLength RealGrid RealDense.

Local Open Scope hierarchy_scope.

#[local] Existing Instance open_R.
#[local] Existing Instance measurable_R.

Section Real.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}.

  (** * 1. The ray criterion *)

  Definition level_gt (f : X -> R) (t : R) : X -> HProp := fun x => Build_HProp (t < f x).

  Definition level_lt (f : X -> R) (t : R) : X -> HProp := fun x => Build_HProp (f x < t).

  Example level_gt_at (f : X -> R) (t : R) (x : X) : level_gt f t x = Build_HProp (t < f x)
    := idpath.

  Example level_lt_at (f : X -> R) (t : R) (x : X) : level_lt f t x = Build_HProp (f x < t)
    := idpath.

  Lemma measurable_gt_of_le (f : X -> R) (h : forall t, is_measurable (preimage f (ray_le t)))
    (t : R) : is_measurable (level_gt f t).
  Proof.
    refine (measurable_complement_of _ _ (h t) _). intros x; split.
    - intros lt le. exact (Rlt_not_le _ _ lt le).
    - intros n. destruct (Rle_lt_dec (f x) t) as [l | l]; [exact (Empty_rec (n l)) | exact l].
  Qed.

  Lemma measurable_le_of_gt (f : X -> R) (h : forall t, is_measurable (level_gt f t))
    (t : R) : is_measurable (preimage f (ray_le t)).
  Proof.
    refine (measurable_complement_of _ _ (h t) _). intros x; split.
    - intros le lt. exact (Rlt_not_le _ _ lt le).
    - intros n. destruct (Rle_lt_dec (f x) t) as [l | l]; [exact l | exact (Empty_rec (n l))].
  Qed.

  Lemma measurable_lt_of_le (f : X -> R) (h : forall t, is_measurable (preimage f (ray_le t)))
    (t : R) : is_measurable (level_lt f t).
  Proof.
    refine (measurable_ext (sup (fun n => preimage f (ray_le (t - / INR (S n))))) _ _ _
              (measurable_sup _ (fun n => h _))).
    - intros x w. strip_truncations. destruct w as [n le].
      change (f x ≤ t - / INR (S n)) in le.
      pose proof (Rinv_pos _ (INR_S_pos n)). change (f x < t). linarith.
    - intros x lt. change (f x < t) in lt.
      assert (pt : 0 < t - f x) by linarith.
      pose proof (archimedes_inv (t - f x) pt) as an. strip_truncations. destruct an as [n hn].
      refine (tr (n; _)). change (f x ≤ t - / INR (S n)). linarith.
  Qed.

  Theorem measurable_real_of_le (f : X -> R)
    (h : forall t, is_measurable (preimage f (ray_le t))) : IsMeasurableMap f.
  Proof.
    refine (measurable_into_generated f is_open _). intros V oV.
    refine (measurable_ext (sup (fun i => preimage f (grid_piece V i))) _ _ _ _).
    - intros x w. strip_truncations. destruct w as [i [g s]]. exact (s _ g).
    - intros x v. exact (open_sup_grid_piece V oV (f x) v).
    - apply measurable_sup. intros i.
      destruct (LEM (subset (grid_interval i) V) _) as [s | ns].
      + refine (measurable_ext (level_gt f (fst (grid i)) ⊓ level_lt f (snd (grid i)))
                  (preimage f (grid_piece V i)) _ _ _).
        * intros x w. exact ((fst w, snd w), s).
        * intros x w. exact (fst (fst w), snd (fst w)).
        * exact (measurable_meet _ _ (measurable_gt_of_le f h _) (measurable_lt_of_le f h _)).
      + refine (measurable_ext ⊥ (preimage f (grid_piece V i)) _ _ measurable_bot).
        * intros x e. exact (Empty_rec e).
        * intros x w. exact (Empty_rec (ns (snd w))).
  Qed.

  Section Measurable.

    Context (f : X -> R) `{!IsMeasurableMap f}.

    Lemma measurable_real_le (t : R) : is_measurable (preimage f (ray_le t)).
    Proof. exact (measurable_preimage _ (borel_ray_le t)). Qed.

    Lemma measurable_real_gt (t : R) : is_measurable (level_gt f t).
    Proof. exact (measurable_gt_of_le f measurable_real_le t). Qed.

    Lemma measurable_real_lt (t : R) : is_measurable (level_lt f t).
    Proof. exact (measurable_lt_of_le f measurable_real_le t). Qed.

  End Measurable.

  Corollary measurable_real_of_gt (f : X -> R) (h : forall t, is_measurable (level_gt f t))
    : IsMeasurableMap f.
  Proof. exact (measurable_real_of_le f (measurable_le_of_gt f h)). Qed.

  (** * 2. Constants, continuous images, maxima and minima *)

  Global Instance measurable_real_const (c : R) : IsMeasurableMap (fun _ : X => c).
  Proof.
    apply measurable_real_of_le. intros t. destruct (Rle_lt_dec c t) as [l | l].
    - exact (measurable_ext ⊤ _ (fun _ _ => l) (fun _ _ => tt) measurable_top).
    - refine (measurable_ext ⊥ _ (fun _ e => Empty_rec e) _ measurable_bot).
      intros x le. exact (Rlt_not_le _ _ l le).
  Qed.

  (** By closed preimages of rays: [borel_continuous_R] puts its target's Borel sets a
      universe above its source's, so composites with it cannot share [f]'s universes.
      The instances below keep the priority they had before this proof used LEM. *)
  Lemma measurable_real_continuous (f : X -> R) `{!IsMeasurableMap f} (g : R -> R)
    `{!IsContinuous g} : IsMeasurableMap (fun x => g (f x)).
  Proof.
    apply measurable_real_of_le. intros t.
    exact (measurable_preimage (f := f) (preimage g (ray_le t))
             (borel_closed _ (@continuous_preimage R R open_R open_R g _ _ (closed_ray_le t)))).
  Qed.

  Lemma iscontinuous_of_pt (g : R -> R) (h : forall x, continuity_pt g x) : IsContinuous g.
  Proof. exact (fst (continuity_iff g) h). Qed.

  Global Instance measurable_real_scal (c : R) (f : X -> R) `{!IsMeasurableMap f}
    : IsMeasurableMap (fun x => c * f x) | 2.
  Proof.
    refine (@measurable_real_continuous f _ (fun y => c * y) _).
    exact (iscontinuous_of_pt _ (fun x0 => continuity_pt_scal c _ x0 (continuity_pt_id x0))).
  Qed.

  Global Instance measurable_real_opp (f : X -> R) `{!IsMeasurableMap f}
    : IsMeasurableMap (fun x => - f x) | 2.
  Proof.
    refine (@measurable_real_continuous f _ (fun y => - y) _).
    exact (iscontinuous_of_pt _ (fun x0 => continuity_pt_opp _ x0 (continuity_pt_id x0))).
  Qed.

  Global Instance measurable_real_square (f : X -> R) `{!IsMeasurableMap f}
    : IsMeasurableMap (fun x => f x * f x) | 2.
  Proof.
    refine (@measurable_real_continuous f _ (fun y => y * y) _).
    exact (iscontinuous_of_pt _ (fun x0 => continuity_pt_mult _ _ x0 (continuity_pt_id x0)
                                              (continuity_pt_id x0))).
  Qed.

  Global Instance measurable_real_max (f g : X -> R) `{!IsMeasurableMap f} `{!IsMeasurableMap g}
    : IsMeasurableMap (fun x => Rmax (f x) (g x)).
  Proof.
    apply measurable_real_of_le. intros t.
    refine (measurable_ext (preimage f (ray_le t) ⊓ preimage g (ray_le t)) _ _ _
              (measurable_meet _ _ (measurable_real_le f t) (measurable_real_le g t))).
    - intros x w. exact (Rmax_lub _ _ _ (fst w) (snd w)).
    - intros x m. change (Rmax (f x) (g x) ≤ t) in m.
      exact (Rle_trans _ _ _ (Rmax_l _ _) m, Rle_trans _ _ _ (Rmax_r _ _) m).
  Qed.

  Global Instance measurable_real_min (f g : X -> R) `{!IsMeasurableMap f} `{!IsMeasurableMap g}
    : IsMeasurableMap (fun x => Rmin (f x) (g x)).
  Proof.
    apply measurable_real_of_gt. intros t.
    refine (measurable_ext (level_gt f t ⊓ level_gt g t) _ _ _
              (measurable_meet _ _ (measurable_real_gt f t) (measurable_real_gt g t))).
    - intros x w. exact (Rmin_glb_lt _ _ _ (fst w) (snd w)).
    - intros x m. change (t < Rmin (f x) (g x)) in m.
      exact (Rlt_le_trans _ _ _ m (Rmin_l _ _), Rlt_le_trans _ _ _ m (Rmin_r _ _)).
  Qed.

  (** * 3. Sums and products *)

  Global Instance measurable_real_plus (f g : X -> R) `{!IsMeasurableMap f} `{!IsMeasurableMap g}
    : IsMeasurableMap (fun x => f x + g x).
  Proof.
    apply measurable_real_of_gt. intros t.
    refine (measurable_ext (sup (fun i => level_gt f (grid_point i)
                                         ⊓ level_gt g (t - grid_point i))) _ _ _ _).
    - intros x w. strip_truncations. destruct w as [i [a b]].
      change (grid_point i < f x) in a. change (t - grid_point i < g x) in b.
      change (t < f x + g x). linarith.
    - intros x lt. change (t < f x + g x) in lt.
      assert (p : t - g x < f x) by linarith.
      pose proof (grid_point_between _ _ p) as q. strip_truncations. destruct q as [i [a b]].
      refine (tr (i; (b, _))). change (t - grid_point i < g x). linarith.
    - apply measurable_sup. intros i.
      exact (measurable_meet _ _ (measurable_real_gt f _) (measurable_real_gt g _)).
  Qed.

  (** The quarter, inverse to [INR 4]. *)
  Lemma Rinv_four_mult : / INR 4 * INR 4 = 1.
  Proof.
    refine (_ @ Rinv_INR_S_mult 3). exact (Rmult_comm _ _).
  Qed.

  Global Instance measurable_real_mult (f g : X -> R) `{!IsMeasurableMap f} `{!IsMeasurableMap g}
    : IsMeasurableMap (fun x => f x * g x).
  Proof.
    pose (h := fun x => / INR 4 * ((f x + g x) * (f x + g x)
                                   + - ((f x + - g x) * (f x + - g x)))).
    assert (e : h = fun x => f x * g x).
    { apply path_forall. intros x. unfold h.
      refine (ap (fun s => / INR 4 * s) (_ : _ = INR 4 * (f x * g x)) @ _).
      - change (INR 4) with (1 + (1 + (1 + (1 + 0)))). ring_paths.
      - refine (Rmult_assoc _ _ _ @ _). rewrite Rinv_four_mult. ring_paths. }
    rewrite <- e. unfold h. exact _.
  Qed.

  Lemma measurable_sum_range (h : nat -> X -> R) (hm : forall k, IsMeasurableMap (h k))
    (n : nat)
    : IsMeasurableMap (fun x => sum_range (fun k => h k x) n).
  Proof.
    induction n as [| n IH]; [exact (measurable_real_const 0) |].
    pose proof (hm n). exact (measurable_real_plus _ (h n)).
  Qed.

End Real.

(** * 4. Constants into any σ-algebra, and finite sums

    Outside the section, so that each lemma has its own universes: a
    constant into [R] for a generated σ-algebra on the source takes
    [measurable_const_map], since [measurable_real_const]'s Borel
    universes clash with those of a map into sequences
    (Probability/DoobProcess, DoobMartingale). *)

(** A constant map is measurable for any σ-algebra on its source. *)
Lemma measurable_const_map `{Univalence} `{ExcludedMiddle} {X Y : Type} `{IsSigmaAlgebra X}
  `{Measurable Y} (c : Y)
  : IsMeasurableMap (fun _ : X => c).
Proof.
  intros V _. destruct (LEM (V c) _) as [h|h].
  - exact (measurable_ext ⊤ _ (fun _ _ => h) (fun _ _ => tt) measurable_top).
  - exact (measurable_ext ⊥ _ (fun _ w => Empty_rec w) (fun _ w => h w) measurable_bot).
Qed.

(** A finite sum of measurable real maps is measurable, by induction on
    the number of terms over one source. *)
Lemma measurable_sum_fin_real `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
  (n : nat) (h : Fin n -> X -> R) (mh : forall l, IsMeasurableMap (h l))
  : IsMeasurableMap (fun x => sum_fin n (fun l => h l x)).
Proof.
  induction n as [|n IH].
  - exact (measurable_const_map 0).
  - pose proof (IH (fun l => h (inl l)) (fun l => mh (inl l))). pose proof (mh (inr tt)).
    exact (measurable_real_plus (fun x => sum_fin n (fun l => h (inl l) x)) (h (inr tt))).
Qed.
