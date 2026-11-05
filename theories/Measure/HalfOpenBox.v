(** Half-open boxes [Π [aᵢ, bᵢ)] in [R]ⁿ. A half-open box is the meet
    of [n] cylinders over Measure/LebesgueIntervals' [ico], so it is
    measurable ([measurable_vec_ico_box]); along the last coordinate it
    is a rectangle, so Lebesgue measure gives it the product of its side
    lengths ([lebesgue_vec_ico_box]), as Measure/LebesgueVec's
    [lebesgue_vec_box] does for a closed box. Half-open boxes of one mesh
    are disjoint and cover; Differential/DiffeoGrid uses them as grid
    cubes. Example: a half-open box unfolds to its bounds.

    Original, following LebesgueVec's [lebesgue_vec_box].

    Contents:
    1. Half-open boxes
    2. Their measure
    3. Examples

    Layer: Measure.
    Dependencies: LebesgueVec, LebesgueIntervals, VecSigma, ProductMeasure,
    ProductSigmaFinite, LebesgueBorel, Measure, ExtendedArith,
    ExtendedSeries, ExtendedReal, ProductSigma, Borel, SigmaAlgebra;
    Topology CompactBox; LinearAlgebra PermSum; Reals Axioms, Derived,
    Inequalities; Hierarchy Fin, Operations, Notations, Orders,
    HPropLattice, Subsets, OrderedSquares, Projective; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations Orders HPropLattice Subsets
  OrderedSquares Projective.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Topology Require Import CompactBox.
From Quince.Measure Require Import SigmaAlgebra Borel ProductSigma ExtendedReal ExtendedSeries
  ExtendedArith Measure ProductMeasure ProductSigmaFinite LebesgueBorel LebesgueIntervals VecSigma
  LebesgueVec.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

(** * 1. Half-open boxes *)

Section Boxes.

  Context `{Funext}.

  Definition vec_ico_box {n : nat} (a b : Fin n -> R) : (Fin n -> R) -> HProp
    := fun x => Build_HProp (forall i, (a i ≤ x i) * (x i < b i)).

  Lemma vec_ico_box_sub {n : nat} (a b : Fin n -> R) : subset (vec_ico_box a b) (vec_box a b).
  Proof. intros x h i. exact (fst (h i), Rlt_le_incl _ _ (snd (h i))). Qed.

End Boxes.

Section HalfOpenBox.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Lemma vec_ico_box_snoc (n : nat) (a b : Fin n.+1 -> R)
    : preimage vec_snoc (vec_ico_box a b)
      = rect (vec_ico_box (vec_init a) (vec_init b)) (ico (a (inr tt)) (b (inr tt))).
  Proof.
    apply path_subset.
    - intros [y t] h. exact ((fun i => h (inl i)), h (inr tt)).
    - intros [y t] [h k] [i | []]; [exact (h i) | exact k].
  Qed.

  Theorem measurable_vec_ico_box (n : nat) (a b : Fin n -> R)
    : is_measurable (vec_ico_box a b).
  Proof.
    exact (measurable_fin_meet n (fun i x => ico (a i) (b i) (x i))
             (fun i => measurable_vec_coord n i _ (measurable_ico (a i) (b i)))).
  Qed.

  (** * 2. Their measure *)

  (** A half-open box has the product of its side lengths. *)
  Theorem lebesgue_vec_ico_box (n : nat) (a b : Fin n -> R) (hab : forall i, a i ≤ b i)
    : lebesgue_vec n (vec_ico_box a b) = of_real (prod_fin n (fun i => b i - a i)).
  Proof.
    induction n as [| n IH].
    - change (vec_point_mass (vec_ico_box a b) = of_real 1).
      rewrite (vec_point_mass_in _ (fun i => Empty_rec i)).
      rewrite (of_real_fin _ (Rlt_le_incl _ _ Rlt_0_1)). apply path_fin. reflexivity.
    - change (prod_measure (lebesgue_vec n) lebesgue (preimage vec_snoc (vec_ico_box a b))
              = of_real (prod_fin n (fun i => b (inl i) - a (inl i)) * (b (inr tt) - a (inr tt)))).
      rewrite vec_ico_box_snoc.
      rewrite (prod_measure_rect_sf (lebesgue_vec n) lebesgue exhaustion_lebesgue _ _
                 (measurable_vec_ico_box n _ _) (measurable_ico _ _)).
      rewrite (IH _ _ (fun i => hab (inl i))), (lebesgue_ico _ _ (hab (inr tt))).
      apply of_real_mult_nonneg.
      apply prod_fin_nonneg. intros i. exact (sub_nonneg_of_le _ _ (hab (inl i))).
  Qed.

  (** A half-open box and its closure have the same measure. *)
  Corollary lebesgue_vec_ico_box_closure (n : nat) (a b : Fin n -> R) (hab : forall i, a i ≤ b i)
    : lebesgue_vec n (vec_ico_box a b) = lebesgue_vec n (vec_box a b).
  Proof. rewrite (lebesgue_vec_ico_box n a b hab), (lebesgue_vec_box n a b hab). reflexivity. Qed.

End HalfOpenBox.

(** * 3. Examples *)

Example vec_ico_box_at `{Funext} {n : nat} (a b x : Fin n -> R)
  : vec_ico_box a b x = Build_HProp (forall i, (a i ≤ x i) * (x i < b i)) := idpath.
