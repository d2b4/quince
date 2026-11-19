(** Open subsets of [R]ⁿ are measurable, and so are continuous maps.
    [vec_index n] lists every index vector [Fin n -> nat] along
    [diag_pair], one coordinate at a time. A grid box is the product of
    RealGrid's open intervals at an index vector, measurable as a meet
    of [n] cylinders. An open subset [U] of the sup metric is the union
    of the grid boxes inside it: a point of [U] has a ball of radius [ε]
    inside [U], each coordinate lies in a grid interval within [ε / 2] of
    it ([grid_near]), and the box of those intervals lies in the ball.
    So [U] is measurable, and so is an open set of Analysis/OpenVec
    ([measurable_vec_isopen]); a continuous map into [R] is measurable,
    the preimage of an open subset being open. This is the inclusion of
    the Borel σ-algebra of the sup metric in the cylinder σ-algebra.

    Original over RealGrid, as RealGrid's [open_sup_grid_piece] is in
    one dimension; Tao, *An Introduction to Measure Theory* (2011),
    Exercise 1.7.19 (iv), p. 195 of the preliminary version, for one
    inclusion: there the product of the Borel σ-algebras of [R^d] and
    [R^d'] is the Borel σ-algebra; here every open set of [n] factors
    [R] lies in the cylinder σ-algebra (the converse is
    Measure/VecOpenSigma).

    Contents:
    1. Listing index vectors
    2. Grid boxes
    3. Open subsets
    4. Continuous maps
    5. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin Operations Notations Orders HPropLattice Subsets
  DiagonalSum.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Hierarchy Require Import FinQuotient.
From Quince.Reals Require Import Axioms Derived Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.Analysis Require Import OpenVec.
From Quince.Topology Require Import Space Metric RealMetric SupMetric EuclideanCompact.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap Borel IntervalLength
  LebesgueInterval RealGrid VecSigma.

Local Open Scope hierarchy_scope.

#[local] Existing Instance open_R.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Instance open_vec `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) : Open (Fin n -> R) := open_metric sup_dist.

(** * 1. Listing index vectors *)

Fixpoint vec_index (n : nat) : nat -> Fin n -> nat
  := match n with
     | O => fun _ i => Empty_rec i
     | S n => fun m i => match i with
                         | inl i => vec_index n (fst (diag_pair m)) i
                         | inr _ => snd (diag_pair m)
                         end
     end.

Lemma vec_index_onto (n : nat) (j : Fin n -> nat) : {m : nat & forall i, vec_index n m i = j i}.
Proof.
  induction n as [| n IH].
  - exact (0%nat; fun i => Empty_rec i).
  - destruct (IH (fun i => j (inl i))) as [a ha].
    exists (nat_add a (tri (nat_add a (j (inr tt))))).
    pose proof (diag_pair_surjective a (j (inr tt))) as e.
    intros [i | []]; cbn; rewrite e; [exact (ha i) | reflexivity].
Qed.

Section VecGrid.

  (** * 2. Grid boxes *)

  Definition vec_grid_box `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (j : Fin n -> nat) : (Fin n -> R) -> HProp
    := fun x => Build_HProp (forall i, grid_interval (j i) (x i)).

  Lemma measurable_vec_grid_box `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (j : Fin n -> nat) : is_measurable (vec_grid_box j).
  Proof.
    pose proof (istopology_metric Rdist).
    exact (measurable_fin_meet n (fun i x => grid_interval (j i) (x i))
             (fun i => measurable_vec_coord n i _ (borel_open _ (open_open_interval _ _)))).
  Qed.

  (** The [m]-th grid box when it lies inside [U], else empty. *)
  Definition vec_grid_piece `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : (Fin n -> R) -> HProp) (m : nat)
    : (Fin n -> R) -> HProp
    := fun x => Build_HProp (vec_grid_box (vec_index n m) x
                             * subset (vec_grid_box (vec_index n m)) U)%type.

  Lemma measurable_vec_grid_piece `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (U : (Fin n -> R) -> HProp) (m : nat)
    : is_measurable (vec_grid_piece U m).
  Proof.
    destruct (LEM (subset (vec_grid_box (vec_index n m)) U) _) as [s | ns].
    - exact (measurable_ext _ _ (fun x b => (b, s)) (fun x => fst)
               (measurable_vec_grid_box n (vec_index n m))).
    - exact (measurable_ext ⊥ _ (fun _ e => Empty_rec e) (fun x h => ns (snd h)) measurable_bot).
  Qed.

  (** * 3. Open subsets *)

  Lemma subset_sup_vec_grid_piece `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (U : (Fin n -> R) -> HProp)
    : subset (sup (vec_grid_piece U)) U.
  Proof. intros x w. strip_truncations. destruct w as [m [g s]]. exact (s x g). Qed.

  Theorem open_sup_vec_grid_piece `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (U : (Fin n -> R) -> HProp) (oU : is_open U)
    : subset U (sup (vec_grid_piece U)).
  Proof.
    intros x u. pose proof (fst (open_metric_iff sup_dist U) oU x u) as b.
    strip_truncations. destruct b as [eps [pe sb]].
    assert (pe2 : 0 < eps / 2) by linarith.
    pose proof (fin_merely_choice n
                  (fun i => {k : nat & grid_interval k (x i)
                                       * subset (grid_interval k) (ball Rdist (x i) (eps / 2))})%type
                  (fun i => grid_near (x i) (eps / 2) pe2)) as c.
    strip_truncations. pose (j := fun i => (c i).1). pose (hj := fun i => (c i).2). destruct (vec_index_onto n j) as [m hm].
    refine (tr (m; (_, _))).
    - intros i. rewrite (hm i). exact (fst (hj i)).
    - intros y hy. apply sb.
      assert (le : sup_dist x y ≤ eps / 2).
      { apply sup_dist_le; [exact (Rlt_le_incl _ _ pe2) |]. intros i.
        pose proof (hy i) as hi. rewrite (hm i) in hi.
        exact (Rlt_le_incl _ _ (snd (hj i) (y i) hi)). }
      change (sup_dist x y < eps). linarith.
  Qed.

  Theorem measurable_vec_open `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (U : (Fin n -> R) -> HProp) (oU : is_open U)
    : is_measurable U.
  Proof.
    exact (measurable_ext _ _ (subset_sup_vec_grid_piece n U) (open_sup_vec_grid_piece n U oU)
             (measurable_sup _ (measurable_vec_grid_piece n U))).
  Qed.

  (** The same for Analysis/OpenVec's open sets, through
      Topology/EuclideanCompact's comparison. *)
  Lemma measurable_vec_isopen `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
    : is_measurable W.
  Proof.
    exact (measurable_vec_open n W (snd (open_sup_iff_inner W) (fst (isopenvec_iff_open W) oW))).
  Qed.

  (** * 4. Continuous maps *)

  Theorem measurable_vec_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (f : (Fin n -> R) -> R) `{!IsContinuous f}
    : IsMeasurableMap f.
  Proof.
    refine (measurable_into_generated _ _ _). intros V oV.
    exact (measurable_vec_open n _ (continuous_preimage V oV)).
  Qed.

End VecGrid.

(** * 5. Examples *)

Example vec_index_last (n m : nat) : vec_index n.+1 m (inr tt) = snd (diag_pair m) := idpath.

Example vec_grid_box_at `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (j : Fin n -> nat) (x : Fin n -> R)
  : vec_grid_box j x = Build_HProp (forall i, grid_interval (j i) (x i)) := idpath.
