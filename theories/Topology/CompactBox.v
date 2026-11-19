(** The Heine-Borel theorem in [R]ⁿ. Points of [R]ⁿ are vectors
    [Fin n -> R] with SupMetric's [sup_dist], the largest coordinate
    distance. A closed box [vec_box a b], the vectors [x] with
    [a i ≤ x i ≤ b i] for each [i], is compact ([compact_box]), and a
    subset of [R]ⁿ is compact exactly when it is closed and bounded
    ([heine_borel]).

    The vec_box is compact by induction on [n]: [Fin n.+1] is [Fin n + Unit],
    so a vector of [R]ⁿ⁺¹ is a vector of [R]ⁿ and a last coordinate
    ([vec_snoc]), and the vec_box in [R]ⁿ⁺¹ is the image of the product of a
    vec_box in [R]ⁿ and a closed interval, compact by CompactProduct's tube
    lemma and CompactInterval, under [vec_snoc], which is continuous
    from the max metric since it does not increase distances. A
    bounded subset lies in a box, and a closed part of a compact subset
    is compact; conversely MetricCompact gives every compact subset of
    a metric space closed and bounded. The vec_box and the theorem are
    under [ExcludedMiddle], which CompactInterval and
    [compact_meet_closed] use.

    Original over Compact, MetricCompact, CompactInterval, SupMetric
    and CompactProduct; Lebl, Basic Analysis I, version 6.3, Theorem
    7.4.14 (page 284) for the direction closed and bounded gives
    compact, which Lebl proves through sequential compactness for
    [n ≤ 2], leaving [n] to Exercise 7.4.5 (page 285); the converse,
    in any metric space, is his Proposition 7.4.9 (page 280). The sup
    metric gives the same open sets as
    the Euclidean one, which this file does not prove.

    Contents:
    1. Compactness along equal subsets
    2. Boxes and the last coordinate
    3. Boxes are compact
    4. Heine-Borel
    5. Examples

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets FinSnoc Notations Subsets.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived MinMax Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Metric MetricLimit RealMetric Compact MetricCompact
  CompactInterval SupMetric ProductTopology CompactProduct.

Local Open Scope hierarchy_scope.

(** * 1. Compactness along equal subsets *)

Lemma compact_ext {X : Type} `{Open X} (K L : X -> HProp) (cK : IsCompact K)
  (p : subset K L) (q : subset L K)
  : IsCompact L.
Proof.
  intros I U oU c. refine (Trunc_functor (-1) _ (cK I U oU (fun x k => c x (p x k)))).
  intros [l hl]. exact (l; fun x k => hl x (q x k)).
Qed.

(** * 2. Boxes and the last coordinate *)

Section Box.

  Context `{Funext}.

  #[local] Existing Instance open_R.
  #[local] Instance open_vec `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : Open (Fin n -> R) := open_metric sup_dist.
  #[local] Instance open_vec_R `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : Open ((Fin n -> R) * R)
    := open_metric (max_dist sup_dist Rdist).

  Definition vec_box `{ua : Univalence} {n : nat} (a b : Fin n -> R) : (Fin n -> R) -> HProp
    := fun x => Build_HProp (forall i, (a i ≤ x i) * (x i ≤ b i)).

  Definition vec_snoc {n : nat} (p : (Fin n -> R) * R) : Fin n.+1 -> R
    := fin_snoc (fst p) (snd p).

  Lemma sup_dist_snoc `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (p q : (Fin n -> R) * R)
    : sup_dist (vec_snoc p) (vec_snoc q) ≤ max_dist sup_dist Rdist p q.
  Proof.
    apply sup_dist_le.
    - exact (Rle_trans _ _ _ (Rdist_pos (snd p) (snd q)) (Rmax_r _ _)).
    - intros [i | []].
      + exact (Rle_trans _ _ _ (coord_le_sup_dist (fst p) (fst q) i) (Rmax_l _ _)).
      + exact (Rmax_r _ _).
  Qed.

  Global Instance continuous_vec_snoc `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : IsContinuous (@vec_snoc n).
  Proof.
    apply (continuous_of_continuous_at (max_dist sup_dist Rdist)). intro p.
    apply (snd (continuous_at_metric_iff (max_dist sup_dist Rdist) sup_dist _ p)).
    intros e pe. refine (tr (e; (pe, fun q hq => _))).
    exact (Rle_lt_trans _ _ _ (sup_dist_snoc p q) hq).
  Qed.

  (** * 3. Boxes are compact *)

  Theorem compact_box `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (a b : Fin n -> R) : IsCompact (vec_box a b).
  Proof.
    induction n as [| n IH].
    - refine (compact_ext _ _ (compact_point (fun i : Fin 0 => Empty_rec i)) _ _).
      + intros x _ [].
      + intros x _. exact (tr (path_forall _ _ (fun i : Fin 0 => Empty_rec i))).
    - pose (K := prod_subset (vec_box (fun i => a (inl i)) (fun i => b (inl i)))
                   (closed_interval (a (inr tt)) (b (inr tt)))).
      refine (compact_ext _ _ (compact_image vec_snoc K
                                 (compact_prod sup_dist Rdist _ _ (IH _ _) (compact_interval _ _)))
                _ _).
      + intros x k. strip_truncations. destruct k as [[y t] [[ky kt] p]]. destruct p.
        intros [i | []]; [exact (ky i) | exact kt].
      + intros x k. refine (tr ((fun i => x (inl i), x (inr tt)); ((fun i => k (inl i), k (inr tt)), _))).
        apply path_forall. intros [i | []]; reflexivity.
  Qed.

  (** * 4. Heine-Borel *)

  Definition vec_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (K : (Fin n -> R) -> HProp) : Type
    := merely {M : R & subset K (ball sup_dist (fun _ => 0) M)}.

  Lemma vec_box_of_ball `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (M : R)
    : subset (ball sup_dist (fun _ : Fin n => 0) M) (vec_box (fun _ => - M) (fun _ => M)).
  Proof.
    intros x h i. pose proof (Rle_lt_trans _ _ _ (coord_le_sup_dist (fun _ => 0) x i) h) as hi.
    destruct (Rdist_lt_bounds _ _ _ hi). split; linarith.
  Qed.

  Theorem heine_borel `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (K : (Fin n -> R) -> HProp)
    : IsCompact K <-> closed K * vec_bounded K.
  Proof.
    split.
    - intro cK. exact (compact_closed sup_dist K cK, compact_bounded sup_dist K cK _).
    - intros [cl bd]. strip_truncations. destruct bd as [M sM].
      exact (compact_ext _ _ (compact_meet_closed _ K (compact_box n (fun _ => - M) (fun _ => M)) cl)
               (fun x k => snd k) (fun x k => (vec_box_of_ball M x (sM x k), k))).
  Qed.

End Box.

(** * 5. Examples *)

Example vec_box_at `{ua : Univalence} `{Funext} (n : nat) (a b x : Fin n -> R)
  : vec_box a b x = Build_HProp (forall i, (a i ≤ x i) * (x i ≤ b i))
  := idpath.

Example vec_snoc_last `{Funext} (n : nat) (x : Fin n -> R) (t : R)
  : vec_snoc (x, t) (inr tt) = t
  := idpath.

Example vec_snoc_init `{Funext} (n : nat) (x : Fin n -> R) (t : R) (i : Fin n)
  : vec_snoc (x, t) (inl i) = x i
  := idpath.
