(** Open subsets of [R]ⁿ (Analysis/OpenVec's [IsOpenVec]) form a
    π-system ([ispisystem_isopenvec]) that generates the measurable sets
    of [R]ⁿ ([generated_isopenvec]). The complement of a closed box is
    open ([isopenvec_box_compl]): a point outside the box lies strictly
    beyond one face, and a ball of that radius stays beyond it. So every
    box lies in the σ-algebra the open sets generate
    ([generated_isopenvec_box]), and Measure/VecBoxUnique's
    [generated_vec_box] carries every measurable set there. With
    Measure/VecGrid's [measurable_vec_isopen] the two σ-algebras are
    equal. Measure/SigmaFiniteUnique's [restrict_unique] then compares
    measures through their values on open sets
    (Differential/DiffeoMeasurableEq). Going through boxes, not through
    Borel cylinders, keeps the generated σ-algebra at a universe that
    the measures' π-λ argument accepts. Example: the empty set lies in
    the σ-algebra the open sets generate.

    Original; Tao, *An Introduction to Measure Theory* (2011),
    Exercise 1.7.19 (iv), for the statement, as in Measure/VecGrid.

    Contents:
    1. The π-system of open sets
    2. Boxes
    3. Generation
    4. Examples

    Layer: Measure.
    Dependencies: VecSigma, VecGrid, VecBoxUnique, SigmaAlgebra,
    SigmaGenerated, PiLambda; Topology CompactBox; Analysis OpenVec,
    OpenSubsets, VectorBounds; LinearAlgebra DotProduct; Algebra
    FreeModule; Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities; Hierarchy Fin, Operations, Notations, Orders, Subsets,
    HPropLattice; HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations Orders Subsets HPropLattice.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import OpenVec OpenSubsets VectorBounds.
From Quince.Topology Require Import CompactBox.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated PiLambda VecSigma VecGrid
  VecBoxUnique.

Local Open Scope hierarchy_scope.

(** * 1. The π-system of open sets *)

Global Instance ispisystem_isopenvec {n : nat} : IsPiSystem (IsOpenVec (n := n)).
Proof. intros U V oU oV. exact (isopenvec_meet U V oU oV). Qed.

(** * 2. Boxes *)

(** [k² < d²] with [0 < d] puts [k] above [-d] and below [d]. *)
Lemma coord_bound_of_sq_lt (k d : R) (pd : 0 < d) (q : k * k < d * d) : (- d < k) * (k < d).
Proof.
  split.
  - destruct (Rle_lt_dec k (- d)) as [l | l]; [| exact l]. apply Empty_rec.
    assert (l' : d ≤ - k) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pd) l') as k1.
    pose proof (Rmult_le_compat_r _ _ _ (Rle_trans _ _ _ (Rlt_le_incl _ _ pd) l') l') as k2.
    assert (e : - k * - k = k * k) by ring_paths. rewrite e in k2. linarith.
  - destruct (Rle_lt_dec d k) as [l | l]; [| exact l]. apply Empty_rec.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pd) l) as k1.
    pose proof (Rmult_le_compat_r _ _ _ (Rle_trans _ _ _ (Rlt_le_incl _ _ pd) l) l) as k2.
    linarith.
Qed.

Section Boxes.

  Context `{Univalence} `{ExcludedMiddle} {n : nat}.

  (** The complement of a closed box is open. *)
  Lemma isopenvec_box_compl (a b : Fin n -> R)
    : IsOpenVec (fun x : fvec (R := R) n => Build_HProp (~ vec_box a b x)).
  Proof.
    intros y ny.
    assert (e : merely {i : Fin n & sum (y i < a i) (b i < y i)}).
    { destruct (LEM (merely {i : Fin n & sum (y i < a i) (b i < y i)}) _) as [m | nm];
        [exact m |].
      refine (Empty_rec (ny _)). intros i. split.
      - destruct (Rle_lt_dec (a i) (y i)) as [l | l]; [exact l |].
        apply Empty_rec, nm, tr. exact (i; inl l).
      - destruct (Rle_lt_dec (y i) (b i)) as [l | l]; [exact l |].
        apply Empty_rec, nm, tr. exact (i; inr l). }
    strip_truncations. destruct e as [i [l | l]].
    - assert (pd : 0 < a i - y i) by linarith.
      apply tr. exists ((a i - y i) * (a i - y i)).
      split; [exact (Rmult_lt_0_compat _ _ pd pd) |].
      intros k hk w. pose proof (Rle_lt_trans _ _ _ (coord_sq_le k i) hk) as q.
      pose proof (snd (coord_bound_of_sq_lt _ _ pd q)) as c.
      pose proof (fst (w i)) as w'. change (a i ≤ y i + k i) in w'. linarith.
    - assert (pd : 0 < y i - b i) by linarith.
      apply tr. exists ((y i - b i) * (y i - b i)).
      split; [exact (Rmult_lt_0_compat _ _ pd pd) |].
      intros k hk w. pose proof (Rle_lt_trans _ _ _ (coord_sq_le k i) hk) as q.
      pose proof (fst (coord_bound_of_sq_lt _ _ pd q)) as c.
      pose proof (snd (w i)) as w'. change (y i + k i ≤ b i) in w'. linarith.
  Qed.

  (** Every box lies in the σ-algebra the open sets generate. *)
  Lemma generated_isopenvec_box (B : fvec (R := R) n -> HProp) (hB : is_vec_box B)
    : measurable_generated (IsOpenVec (n := n)) B.
  Proof.
    pose proof (issigmaalgebra_generated (IsOpenVec (n := n))).
    destruct hB as [[a [b [_ p]]] | p].
    - destruct p. refine (measurable_complement_of _ _ (generated_base _ _ (isopenvec_box_compl a b)) _).
      intros x; split.
      + intros w nw. exact (nw w).
      + intros nn. destruct (LEM (vec_box a b x) _) as [w | nw]; [exact w | destruct (nn nw)].
    - destruct p^. exact (@measurable_bot _ (measurable_generated IsOpenVec) _).
  Qed.

End Boxes.

(** * 3. Generation *)

(** Every measurable subset of [R]ⁿ lies in the σ-algebra the open sets
    generate. *)
Theorem generated_isopenvec `{Univalence} `{ExcludedMiddle} (n : nat)
  (E : fvec (R := R) n -> HProp) (mE : is_measurable E)
  : measurable_generated (IsOpenVec (n := n)) E.
Proof.
  pose proof (generated_vec_box n E (fst (measurable_vec_iff n E) mE)) as g.
  pose proof (issigmaalgebra_generated (IsOpenVec (n := n))).
  refine (@generated_least _ _ (measurable_generated IsOpenVec) _ _ E g).
  exact generated_isopenvec_box.
Qed.

(** * 4. Examples *)

Example generated_isopenvec_bot `{Univalence} `{ExcludedMiddle} (n : nat)
  : measurable_generated (IsOpenVec (n := n)) ⊥
  := generated_isopenvec_box ⊥ (inr idpath).
