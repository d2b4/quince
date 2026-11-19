(** Intervals of [R] are connected, and so are path-connected
    subsets. A subset of [R] is an interval when it holds at every
    point between two of its points. Suppose opens [U] and [V] cover
    [[x, y]], no point of it lies in both, [x] lies in [U] and [y] in
    [V]. Then each point of [[x, y]] lies in exactly one of them, so
    the indicator of [V], read through the clamp onto [[x, y]], is a
    function [R -> R] with values [0] and [1]; near each point of
    [[x, y]] it is constant, as [U] and [V] are open and the clamp does
    not increase distances. Section 5's intermediate value theorem
    gives a point where it is [1/2], which is impossible. So every
    interval is preconnected, closed bounded intervals and [R] are
    connected. A path in a subset [S] is a continuous map [R -> X]
    sending [[0, 1]] into [S]; a subset any two of whose points are
    joined by a path is connected, its splitting pulled back to
    [[0, 1]]. Intervals are path-connected, by a clamped segment.
    Original over Connected, RealMetric, CompactInterval's closed
    intervals and Analysis IntermediateValue; the statement shapes are
    Mathlib's [Set.OrdConnected.isPreconnected], [isPreconnected_Icc]
    and [IsPathConnected.isConnected] (Mathlib, commit
    56a005855ea17e0b0958f73ec801ae140b0a1679,
    [Topology.Order.IntermediateValue] and
    [Topology.Connected.PathConnected]).
    Contents:
    1. A split interval
    2. Intervals
    3. Path-connected subsets
    Layer: Topology.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived MinMax Dist.
From Quince.Analysis Require Import Continuity ExtremeValue IntermediateValue.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Metric RealMetric CompactInterval Connected.

Local Open Scope hierarchy_scope.

#[local] Existing Instance open_R.

(** * 1. A split interval *)

Section Split.

  Definition split_side `{lem : ExcludedMiddle} `{ua : Univalence}
      (U V : R -> HProp) (x y : R) (hxy : x ≤ y) (cov : forall t, x ≤ t -> t ≤ y -> (U ⊔ V) t)
      (disj : forall t, x ≤ t -> t ≤ y -> U t -> V t -> Empty)
      (t : R) : U (clamp x y t) + V (clamp x y t).
  Proof.
    pose proof (cov _ (clamp_lo x y t) (clamp_hi x y t hxy)) as w.
    pose proof (ishprop_sum _ _ (disj _ (clamp_lo x y t) (clamp_hi x y t hxy))).
    strip_truncations. exact w.
  Defined. (* data: the indicator below matches on it *)

  Definition split_ind `{lem : ExcludedMiddle} `{ua : Univalence}
      (U V : R -> HProp) (x y : R) (hxy : x ≤ y) (cov : forall t, x ≤ t -> t ≤ y -> (U ⊔ V) t)
      (disj : forall t, x ≤ t -> t ≤ y -> U t -> V t -> Empty)
      (t : R) : R := match (split_side U V x y hxy cov disj) t with inl _ => 0 | inr _ => 1 end.

  Lemma split_ind_U `{lem : ExcludedMiddle} `{ua : Univalence}
      (U V : R -> HProp) (x y : R) (hxy : x ≤ y) (cov : forall t, x ≤ t -> t ≤ y -> (U ⊔ V) t)
      (disj : forall t, x ≤ t -> t ≤ y -> U t -> V t -> Empty)
      (t : R) (u : U (clamp x y t)) : split_ind U V x y hxy cov disj t = 0.
  Proof.
    unfold split_ind. destruct (split_side U V x y hxy cov disj t) as [_ | v]; [reflexivity |].
    elim (disj _ (clamp_lo x y t) (clamp_hi x y t hxy) u v).
  Qed.

  Lemma split_ind_V `{lem : ExcludedMiddle} `{ua : Univalence}
      (U V : R -> HProp) (x y : R) (hxy : x ≤ y) (cov : forall t, x ≤ t -> t ≤ y -> (U ⊔ V) t)
      (disj : forall t, x ≤ t -> t ≤ y -> U t -> V t -> Empty)
      (t : R) (v : V (clamp x y t)) : split_ind U V x y hxy cov disj t = 1.
  Proof.
    unfold split_ind. destruct (split_side U V x y hxy cov disj t) as [u | _]; [| reflexivity].
    elim (disj _ (clamp_lo x y t) (clamp_hi x y t hxy) u v).
  Qed.

  (** Where the clamp lands in an open on which the indicator is
      constant, the indicator is continuous. *)
  Lemma split_ind_locally `{lem : ExcludedMiddle} `{ua : Univalence}
      (U V : R -> HProp) (x y : R) (hxy : x ≤ y) (cov : forall t, x ≤ t -> t ≤ y -> (U ⊔ V) t)
      (disj : forall t, x ≤ t -> t ≤ y -> U t -> V t -> Empty)
      (W : R -> HProp) (oW : is_open W) (t : R) (w : W (clamp x y t))
    (hW : forall s, W (clamp x y s) -> (split_ind U V x y hxy cov disj) s = (split_ind U V x y hxy cov disj) t)
    : continuity_pt (split_ind U V x y hxy cov disj) t.
  Proof.
    intros eps peps.
    pose proof (fst (open_metric_iff Rdist W) oW _ w) as b. strip_truncations.
    destruct b as [e [pe sub]].
    refine (tr (e; (pe, fun s _ ds => _))).
    pose proof (transport (fun r => r < e) (Rdist_sym s t) ds) as ds'.
    rewrite (hW s (sub _ (Rle_lt_trans _ _ _ (clamp_dist x y t s) ds'))), Rdist_eq.
    exact peps.
  Qed.

  Lemma split_ind_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (U V : R -> HProp) (oU : is_open U) (oV : is_open V) (x y : R) (hxy : x ≤ y)
      (cov : forall t, x ≤ t -> t ≤ y -> (U ⊔ V) t)
      (disj : forall t, x ≤ t -> t ≤ y -> U t -> V t -> Empty)
      : continuous_on (split_ind U V x y hxy cov disj) x y.
  Proof.
    intros t _ _. destruct (split_side U V x y hxy cov disj t) as [u | v].
    - apply (split_ind_locally U V x y hxy cov disj U oU t u). intros s us.
      exact (split_ind_U U V x y hxy cov disj s us @ (split_ind_U U V x y hxy cov disj t u)^).
    - apply (split_ind_locally U V x y hxy cov disj V oV t v). intros s vs.
      exact (split_ind_V U V x y hxy cov disj s vs @ (split_ind_V U V x y hxy cov disj t v)^).
  Qed.

  Theorem split_interval_empty `{lem : ExcludedMiddle} `{ua : Univalence}
      (U V : R -> HProp) (oU : is_open U) (oV : is_open V) (x y : R) (hxy : x ≤ y)
      (cov : forall t, x ≤ t -> t ≤ y -> (U ⊔ V) t)
      (disj : forall t, x ≤ t -> t ≤ y -> U t -> V t -> Empty) (u : U x) (v : V y) : Empty.
  Proof.
    assert (e0 : split_ind U V x y hxy cov disj x = 0).
    { apply (split_ind_U U V x y hxy cov disj). exact (transport U (clamp_id x y x (Rle_refl x) hxy)^ u). }
    assert (e1 : split_ind U V x y hxy cov disj y = 1).
    { apply (split_ind_V U V x y hxy cov disj). exact (transport V (clamp_id x y y hxy (Rle_refl y))^ v). }
    assert (h0 : split_ind U V x y hxy cov disj x ≤ 1 / 2) by (rewrite e0; linarith).
    assert (h1 : 1 / 2 ≤ (split_ind U V x y hxy cov disj) y) by (rewrite e1; linarith).
    destruct (ivt_value (split_ind U V x y hxy cov disj) x y (1 / 2) hxy (split_ind_continuous U V oU oV x y hxy cov disj) h0 h1) as [c [_ e]].
    revert e. unfold split_ind. destruct (split_side U V x y hxy cov disj c); intro e.
    - refine (Rlt_irrefl 0 _). linarith.
    - refine (Rlt_irrefl 0 _). linarith.
  Qed.

End Split.

(** * 2. Intervals *)

Definition is_interval (S : R -> HProp) : Type
  := forall x y z, S x -> S y -> x ≤ z -> z ≤ y -> S z.

Example is_interval_closed `{ua : Univalence} (a b : R) : is_interval (closed_interval a b)
  := fun x y z sx sy p q => (Rle_trans _ _ _ (fst sx) p, Rle_trans _ _ _ q (snd sy)).

Theorem interval_preconnected `{lem : ExcludedMiddle} `{ua : Univalence}
    (S : R -> HProp) (hS : is_interval S) : IsPreconnected S.
Proof.
  intros U V oU oV cov disj x y sx sy u v.
  destruct (Rle_lt_dec x y) as [h | h].
  - exact (split_interval_empty U V oU oV x y h (fun t a b => cov t (hS x y t sx sy a b))
             (fun t a b => disj t (hS x y t sx sy a b)) u v).
  - exact (split_interval_empty V U oV oU y x (Rlt_le_incl _ _ h)
             (fun t a b => hprop_or_swap _ _ (cov t (hS y x t sy sx a b)))
             (fun t a b q p => disj t (hS y x t sy sx a b) p q) v u).
Qed.

Corollary closed_interval_connected `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : R) (hab : a ≤ b)
  : IsConnectedSubset (closed_interval a b).
Proof.
  exact (tr (a; (Rle_refl a, hab)), interval_preconnected _ (is_interval_closed a b)).
Qed.

Corollary real_line_connected `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsConnectedSubset (⊤ : R -> HProp).
Proof. exact (tr (0; tt), interval_preconnected ⊤ (fun _ _ _ _ _ _ _ => tt)). Qed.

(** * 3. Path-connected subsets *)

Section PathConnected.

  Definition is_path `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Open X} (S : X -> HProp) (x y : X) (g : R -> X) : Type
    := IsContinuous g * (g 0 = x) * (g 1 = y) * (forall t, 0 ≤ t -> t ≤ 1 -> S (g t)).

  Definition IsPathConnected `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Open X} (S : X -> HProp) : Type
    := merely {x : X & S x}
       * (forall x y, S x -> S y -> merely {g : R -> X & is_path S x y g}).

  Theorem path_connected_connected `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Open X} (S : X -> HProp) (p : IsPathConnected S) : IsConnectedSubset S.
  Proof.
    refine (fst p, _). intros U V oU oV cov disj x y sx sy u v.
    pose proof (snd p x y sx sy) as g. strip_truncations.
    destruct g as [g [[[cg g0] g1] gS]].
    assert (h01 : (0 : R) ≤ 1) by linarith.
    exact (interval_preconnected (closed_interval 0 1) (is_interval_closed 0 1)
             (preimage g U) (preimage g V) (cg U oU) (cg V oV)
             (fun t st => cov (g t) (gS t (fst st) (snd st)))
             (fun t st => disj (g t) (gS t (fst st) (snd st))) 0 1
             (Rle_refl 0, h01) (h01, Rle_refl 1)
             (transport U g0^ u) (transport V g1^ v)).
  Qed.

End PathConnected.

(** The clamped segment from [x] to [y]. *)
Definition real_segment `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (t : R) : R := clamp (Rmin x y) (Rmax x y) (x + t * (y - x)).

Example real_segment_zero `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R)
  : real_segment x y 0 = clamp (Rmin x y) (Rmax x y) (x + 0 * (y - x))
  := idpath.

Theorem interval_path_connected `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (S : R -> HProp) (hS : is_interval S)
  (i : merely {x : R & S x})
  : IsPathConnected S.
Proof.
  refine (i, fun x y sx sy => tr (real_segment x y; _)).
  assert (le : Rmin x y ≤ Rmax x y).
  { exact (Rle_trans _ _ _ (Rmin_l x y) (Rmax_l x y)). }
  refine (((_, _), _), _).
  - apply (fst (continuity_iff _)). intro t. unfold real_segment.
    refine (continuity_pt_comp (fun t => x + t * (y - x)) (clamp _ _) t _
              (continuity_pt_clamp _ _ _)).
    exact (continuity_pt_plus _ _ t (continuity_pt_const x t)
             (continuity_pt_mult _ _ t (continuity_pt_id t) (continuity_pt_const _ t))).
  - unfold real_segment. refine (ap (clamp _ _) (_ : x + 0 * (y - x) = x) @ _); [linarith |].
    apply clamp_id; [exact (Rmin_l x y) | exact (Rmax_l x y)].
  - unfold real_segment. refine (ap (clamp _ _) (_ : x + 1 * (y - x) = y) @ _); [linarith |].
    apply clamp_id; [exact (Rmin_r x y) | exact (Rmax_r x y)].
  - intros t _ _. unfold real_segment.
    exact (hS _ _ _ (Rmin_case S x y sx sy) (Rmax_case S x y sx sy)
             (clamp_lo _ _ _) (clamp_hi _ _ _ le)).
Qed.
