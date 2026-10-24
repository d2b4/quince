(** The step of Tietze's extension theorem (Badzioch's Lemma 11.7). In
    a normal space [X] with a closed subset [A], a continuous
    [g : A -> R] bounded by [c > 0] has a continuous [h : X -> R]
    bounded by [c / 3] with [g - h] bounded by [2c / 3] on [A]
    ([tietze_step]). The subsets of [A] where [g ≤ -c/3] and where
    [c/3 ≤ g] are closed in [A], so closed in [X]
    ([closed_level_le], [closed_level_ge]), and disjoint; Urysohn's
    lemma gives [φ], [0] on the first and [1] on the second, and
    [h = 2 (c/3) φ - c/3].

    Original, following Badzioch, MTH 427/527 Introduction to Topology I
    (lecture notes, University at Buffalo, dated 2018-08-07): Lemma 11.7
    (p. 72).

    Contents:
    1. Closed level sets of a function on [A]
    2. The step

    Layer: Topology.
    Dependencies: Space, Compact, RealMetric, Normal, UrysohnStages,
    Urysohn, RealSpace, Subspace; Numbers Linarith; Reals Axioms,
    Derived, Ring, Order, Inequalities, Abs, AbsTriangle; Hierarchy
    Operations, Notations, Subsets, DependentChoice, Smallness; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets DependentChoice Smallness.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Compact RealMetric Normal UrysohnStages Urysohn
  RealSpace Subspace.

Local Open Scope hierarchy_scope.

(** [|x| ≤ c] as two bounds. *)
Lemma Rabs_le_bounds (x c : R) (h : Rabs x ≤ c) : ((- c ≤ x) * (x ≤ c))%type.
Proof. pose proof (Rle_abs x). pose proof (Rabs_opp_le x). split; linarith. Qed.

(** A multiple of [t] in [[0, 1]] by [c ≥ 0] lies in [[0, c]]. *)
Lemma mult_unit_bounds (c t : R) (hc : 0 ≤ c) (t0 : 0 ≤ t) (t1 : t ≤ 1)
  : ((0 ≤ c * t) * (c * t ≤ c))%type.
Proof.
  split; [exact (Rmult_le_pos _ _ hc t0) |].
  pose proof (Rmult_le_compat_l _ _ _ hc t1) as l.
  assert (e : c * 1 = c) by ring_paths. rewrite e in l. exact l.
Qed.

Section TietzeStep.

  Context `{PropResizing} `{Univalence} `{ExcludedMiddle} {X : Type} `{IsTopology X}
    (A : X -> HProp) (cA : closed A).

  #[local] Instance open_A : Open {x : X & A x} := open_sub A.
  #[local] Instance istopology_A : IsTopology {x : X & A x} := istopology_sub A.
  #[local] Existing Instance open_R.

  (** * 1. Closed level sets of a function on [A] *)

  Lemma closed_level_le (g : {x : X & A x} -> R) (cg : IsContinuous g) (r : R)
    : closed (fun x => merely {a : A x & g (x; a) ≤ r}).
  Proof.
    refine (closed_of_closed_sub A cA (fun p => Build_HProp (g p ≤ r)) _).
    refine (open_ext _ _ (fun p l => _) (fun p n => _) (open_level_gt g cg r)); cbn in *.
    - intros le. exact (Rlt_not_le _ _ l le).
    - destruct (Rle_lt_dec (g p) r) as [le | lt]; [elim (n le) | exact lt].
  Qed.

  Lemma closed_level_ge (g : {x : X & A x} -> R) (cg : IsContinuous g) (r : R)
    : closed (fun x => merely {a : A x & r ≤ g (x; a)}).
  Proof.
    refine (closed_of_closed_sub A cA (fun p => Build_HProp (r ≤ g p)) _).
    refine (open_ext _ _ (fun p l => _) (fun p n => _) (open_level_lt g cg r)); cbn in *.
    - intros le. exact (Rlt_not_le _ _ l le).
    - destruct (Rle_lt_dec r (g p)) as [le | lt]; [elim (n le) | exact lt].
  Qed.

  (** * 2. The step *)

  Context `{!IsNormal X} `{HasDependentChoice (nat * dyadic_stage X)}.

  (** Badzioch's Lemma 11.7. *)
  Lemma tietze_step (g : {x : X & A x} -> R) (cg : IsContinuous g) (c : R) (hc : 0 < c)
    (hg : forall p, Rabs (g p) ≤ c)
    : merely {h : X -> R & IsContinuous h * (forall x, Rabs (h x) ≤ c / 3)
                           * (forall p, Rabs (g p - h p.1) ≤ 2 * c / 3)}%type.
  Proof.
    pose (A1 := fun x => merely {a : A x & g (x; a) ≤ - (c / 3)}).
    pose (B1 := fun x => merely {a : A x & c / 3 ≤ g (x; a)}).
    assert (disj : forall x, A1 x -> B1 x -> Empty).
    { intros x a1 b1. strip_truncations. destruct a1 as [a l1], b1 as [b l2].
      rewrite (path_ishprop b a) in l2. linarith. }
    pose proof (urysohn A1 B1 (closed_level_le g cg _) (closed_level_ge g cg _) disj) as hf.
    strip_truncations. destruct hf as [phi [[[cphi bphi] phi0] phi1]].
    assert (hc3 : 0 ≤ c / 3) by linarith.
    pose (h := (fun x => 2 * (c / 3 * phi x) - c / 3) : X -> R).
    refine (tr (h; ((_, fun x => _), fun p => _))); unfold h.
    - exact (continuous_space_minus (fun x => 2 * (c / 3 * phi x)) (fun _ => c / 3)
               (continuous_space_scal _ _ (continuous_space_scal _ _ cphi))
               (continuous_space_const _)).
    - destruct (mult_unit_bounds _ _ hc3 (fst (bphi x)) (snd (bphi x))) as [t0 t1].
      apply Rabs_le; linarith.
    - destruct p as [x a]. cbn. destruct (Rabs_le_bounds _ _ (hg (x; a))) as [g0 g1].
      destruct (Rle_lt_dec (g (x; a)) (- (c / 3))) as [l | l].
      + rewrite (phi0 x (tr (a; l))). assert (e : c / 3 * 0 = 0) by ring_paths. rewrite e.
        apply Rabs_le; linarith.
      + destruct (Rle_lt_dec (c / 3) (g (x; a))) as [l' | l'].
        * rewrite (phi1 x (tr (a; l'))). assert (e : c / 3 * 1 = c / 3) by ring_paths.
          rewrite e. apply Rabs_le; linarith.
        * destruct (mult_unit_bounds _ _ hc3 (fst (bphi x)) (snd (bphi x))) as [t0 t1].
          apply Rabs_le; linarith.
  Qed.

End TietzeStep.

Example mult_unit_bounds_half : ((0 ≤ 2 * (1 / 2)) * (2 * (1 / 2) ≤ 2))%type.
Proof. apply mult_unit_bounds; linarith. Qed.
