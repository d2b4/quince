(** Compact subsets of a metric space. A compact subset of a metric
    space lies in a ball around any given point, so it is bounded, and
    its complement is open, so it is closed. The first covers the
    subset by the balls of natural-number radius around the point and
    takes the largest radius of a finite subcover; the second covers it
    by balls around its own points, each of half the distance to a
    point outside, and takes the least such radius of a finite
    subcover. Both covers are indexed by small types, so, unlike the
    closedness of compact subsets of a general Hausdorff space, neither
    needs resizing.

    Original over Metric and Compact; textbook statements (Munkres,
    Topology, sections 26 and 27), with Mathlib's (commit 56a00585)
    Topology.MetricSpace.Bounded ([IsCompact.isBounded]) and
    Topology.Separation.Hausdorff ([IsCompact.isClosed], for Hausdorff
    spaces) read for the statement shapes.

    Contents:
    1. Extremes of finite lists
    2. Compact subsets are bounded
    3. Compact subsets are closed

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Notations Subsets.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax Archimedean.
From Quince.Analysis Require Import Sequences.
From Quince.Topology Require Import Space Metric Compact.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Extremes of finite lists

    The largest natural number in a list, and the least of finitely
    many positive reals, taken as [1] for the empty list. *)

Fixpoint list_max (l : list nat) : nat
  := match l with
     | nil => O
     | n :: l => nat_max n (list_max l)
     end.

Example list_max_example : list_max [2%nat, 5%nat, 3%nat] = 5%nat := idpath.

Lemma inlist_le_max (n : nat) (l : list nat) : InList n l -> (n <= list_max l)%nat.
Proof.
  induction l as [| m l IH]; cbn.
  - intros [].
  - intros [p | h].
    + destruct p. exact (leq_nat_max_l _ _).
    + exact (leq_trans (IH h) (leq_nat_max_r _ _)).
Qed.

Fixpoint list_rmin `{lem : ExcludedMiddle} `{ua : Univalence}
    {A : Type} (r : A -> R) (l : list A) : R
  := match l with
     | nil => 1
     | a :: l => Rmin (r a) (list_rmin r l)
     end.

Example list_rmin_nil `{lem : ExcludedMiddle} `{ua : Univalence}
    {A : Type} (r : A -> R) : list_rmin r nil = 1 := idpath.

Example list_rmin_cons `{lem : ExcludedMiddle} `{ua : Univalence} {A : Type} (r : A -> R) (a : A)
  : list_rmin r [a] = Rmin (r a) 1 := idpath.

Lemma list_rmin_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    {A : Type} (r : A -> R) (p : forall a, 0 < r a) (l : list A)
  : 0 < list_rmin r l.
Proof.
  induction l as [| a l IH].
  - exact Rlt_0_1.
  - exact (Rmin_pos _ _ (p a) IH).
Qed.

Lemma list_rmin_le `{lem : ExcludedMiddle} `{ua : Univalence}
    {A : Type} (r : A -> R) (a : A) (l : list A)
  : InList a l -> list_rmin r l ≤ r a.
Proof.
  induction l as [| b l IH]; cbn.
  - intros [].
  - intros [p | h].
    + destruct p. exact (Rmin_l _ _).
    + exact (Rle_trans _ _ _ (Rmin_r _ _) (IH h)).
Qed.

Section MetricCompact.

  Context {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.

  (** * 2. Compact subsets are bounded *)

  Theorem compact_bounded `{ua : Univalence} (K : X -> HProp) (cK : IsCompact K) (x0 : X)
    : merely {M : R & subset K (ball d x0 M)}.
  Proof.
    pose proof (cK nat (fun n => ball d x0 (INR n)) (fun n => open_ball d x0 (INR n))
                  (fun x _ => archimedes (d x0 x))) as a.
    strip_truncations. destruct a as [l a].
    refine (tr (INR (list_max l); fun x k => _)).
    pose proof (a x k) as e. strip_truncations. destruct e as [n [h b]].
    exact (Rlt_le_trans _ _ _ b (INR_le _ _ (inlist_le_max n l h))).
  Qed.

  (** * 3. Compact subsets are closed

      A point [x] outside [K] is at positive distance from each point
      [y] of [K], and the balls around the points of [K] of half that
      distance cover [K]; the least radius of a finite subcover gives a
      ball around [x] that misses [K]. *)

  Theorem compact_closed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{Funext} (K : X -> HProp) (cK : IsCompact K) : closed K.
  Proof.
    apply (snd (open_metric_iff d (complement K))). intros x nk.
    assert (ne : forall j : {y : X & K y}, x <> j.1).
    { intros [y k] p. exact (nk (transport K p^ k)). }
    pose (r := fun j : {y : X & K y} => d x j.1 / 2).
    assert (pr : forall j, 0 < r j) by exact (fun j => Rhalf_pos _ (dist_pos d x j.1 (ne j))).
    pose proof (cK {y : X & K y} (fun j => ball d j.1 (r j)) (fun j => open_ball d j.1 (r j))
                  (fun y k => tr ((y; k); ball_center d y _ (pr (y; k))))) as a.
    strip_truncations. destruct a as [l a].
    refine (tr (list_rmin r l; (list_rmin_pos r pr l, _))). intros z b k.
    pose proof (a z k) as e. strip_truncations. destruct e as [j [h u]].
    refine (Rlt_irrefl (d x j.1) (Rle_lt_trans _ _ _ (dist_tri x z j.1) _)).
    refine (Rlt_rewrite_r (Rhalf_sum _) (Rplus_lt_compat _ _ _ _ _ _)).
    - exact (Rlt_le_trans _ _ _ b (list_rmin_le r j l h)).
    - exact (Rlt_rewrite_l (dist_sym j.1 z) u).
  Qed.

End MetricCompact.
