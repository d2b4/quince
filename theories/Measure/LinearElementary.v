(** Lebesgue measure under an invertible matrix:
    [λⁿ(A⁻¹ E) = |det A|⁻¹ λⁿ(E)] for measurable [E], and so
    [λⁿ(A E) = |det A| λⁿ(E)], [A E] the preimage under the inverse.
    LinearAlgebra/ElementaryFactor's [invertible_factor] writes [A] as a
    product of row switches and clearings times an upper triangular [U]
    with a nonzero diagonal, which Measure/LinearUpper handles. A switch
    permutes the coordinates. A clearing [x ↦ x - xₖ c] with [cₖ = 0] is,
    after swapping the coordinates [k] and [n], the clearing of the last
    column: upper triangular, with ones on the diagonal. Both have
    [|det| = 1]. Permutation invariance is Measure/
    LebesgueVecInvariant's [lebesgue_vec_permute] proved again with the
    map's measurability read through LinearChange's
    [measurable_vec_map_change], so that it holds with both sides at one
    universe instance, as the induction over the factors needs.
    Example: a switch of a coordinate with itself is the identity.

    Original; Tao, *An Introduction to Measure Theory* (2011, preliminary
    version), Exercise 1.2.21, p. 41, for the statement, and Exercise
    1.1.11, for the route through elementary matrices.

    Contents:
    1. Permutations and switches
    2. Clearings
    3. Products of switches and clearings
    4. Invertible matrices

    Layer: Measure.
    Dependencies: ExtendedArith, LinearUpper, LinearChange, MeasureScale,
    LebesgueVecInvariant, VecBoxUnique, LebesgueVec, VecSigma, Measure,
    MeasurableMap, ExtendedSeries, ExtendedReal, SigmaAlgebra; Topology
    CompactBox; LinearAlgebra ElementaryFactor, ElementaryDet, ClearColumn,
    RowSwitch, DetMult, LinearMap, BackSubstitution, Determinant, PermSum;
    Algebra SymmetricGroup, FreeModule, Matrix, MatrixRing; Reals Axioms,
    Derived, Ring, Order, Inequalities, Abs, AbsTriangle; Hierarchy Fin,
    FinNat, Operations, Notations, Subsets, Projective, List; HoTT Basics,
    Types, ExcludedMiddle, Spaces.Nat.Core; Stdlib Setoid, Morphisms, Ring,
    Field (for [field_paths]).

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin FinNat Operations Notations Subsets Projective List.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Algebra Require Import SymmetricGroup FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import PermSum Determinant BackSubstitution RowSwitch ClearColumn
  ElementaryDet ElementaryFactor DetMult LinearMap.
From Quince.Topology Require Import CompactBox.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap ExtendedReal
  ExtendedSeries Measure ChangeOfVariables VecSigma LebesgueVec VecBoxUnique
  LebesgueVecInvariant MeasureScale LinearChange LinearUpper.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

(** * 1. Permutations and switches *)

(** Measure/LebesgueVecInvariant's [lebesgue_vec_permute], with both
    sides at one universe instance. *)
Theorem lebesgue_vec_permute_inst `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (n : nat)
  (e : Fin n <~> Fin n) (E : (Fin n -> R) -> HProp) (mE : is_measurable E)
  : lebesgue_vec n (preimage (fun x : Fin n -> R => fun i => x (e i)) E) = lebesgue_vec n E.
Proof.
  refine (measure_vec_unique n (epushforward (fun x : Fin n -> R => fun i => x (e i))
                                  (lebesgue_vec n)) (IsMeasure0 := ismeasure_epushforward (fun x : Fin n -> R => fun i => x (e i)) (lebesgue_vec n)
        (IsMeasure0 := ismeasure_lebesgue_vec n)
        (IsMeasurableMap0 := measurable_vec_map_change _ _ _ (measurable_vec_permute n e))) _ E mE).
  intros a b hab. unfold epushforward. rewrite vec_permute_box.
  rewrite (lebesgue_vec_box n _ _ (fun j => hab (e^-1 j))), (lebesgue_vec_box n _ _ hab).
  apply ap. exact (prod_fin_equiv n e^-1 (fun i => b i - a i)).
Qed.

Lemma switch_row_matrix_refl `{Funext} (n : nat) (r : Fin n)
  : switch_row_matrix (R := R) r r = identity_matrix n.
Proof.
  rewrite switch_row_matrix_swap. apply path_forall; intros i. apply ap.
  destruct (dec_paths i r) as [p | p].
  - destruct p. exact (swap_l i i).
  - exact (swap_other r r i p p).
Qed.

Example switch_row_matrix_refl_zero `{Funext} : switch_row_matrix (R := R) (fin_zero : Fin 1) fin_zero = identity_matrix 1
  := switch_row_matrix_refl 1 fin_zero.

Theorem lebesgue_vec_switch `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (n : nat)
  (r1 r2 : Fin n) (E : (Fin n -> R) -> HProp) (mE : is_measurable E)
  : lebesgue_vec n (preimage (matrix_apply (switch_row_matrix r1 r2)) E) = lebesgue_vec n E.
Proof.
  assert (p : (fun x : Fin n -> R => matrix_apply (switch_row_matrix r1 r2) x)
              = (fun x : Fin n -> R => fun i => x (swap r1 r2 i))).
  { apply path_forall; intros x. rewrite switch_row_matrix_swap. apply path_forall; intros i.
    exact (ap10 (matrix_apply_identity x) (swap r1 r2 i)). }
  change (lebesgue_vec n (preimage (fun x : Fin n -> R => matrix_apply (switch_row_matrix r1 r2) x) E)
          = lebesgue_vec n E).
  rewrite p. exact (lebesgue_vec_permute_inst n (swap r1 r2) E mE).
Qed.

(** * 2. Clearings *)

Lemma matrix_apply_clear `{Funext} {m : nat} (c : Fin m -> R) (k : Fin m) (v : Fin m -> R)
  : matrix_apply (clear_matrix c k) v = clear_map c k v.
Proof. exact (matrix_of_hom_apply (clear_map c k) v)^. Qed.

Lemma clear_last_upper `{Funext} (n : nat) (c : Fin n.+1 -> R) (h : c fin_last = 0)
  : is_upper_triangular (clear_matrix c fin_last) * diagonal_nonzero (clear_matrix c fin_last).
Proof.
  split.
  - intros i j q. change (kronecker n.+1 i j - c i * kronecker n.+1 fin_last j = 0).
    assert (ij : i <> j) by (intros p; destruct p; exact (lt_irrefl _ q)).
    assert (lj : fin_last <> j).
    { intros p; destruct p. rewrite path_nat_fin_last in q.
      exact (lt_irrefl _ (leq_trans q (leq_pred' (is_bounded_fin_to_nat i)))). }
    rewrite (kronecker_neq _ _ _ ij), (kronecker_neq _ _ _ lj). ring_paths.
  - intros i. change (kronecker n.+1 i i - c i * kronecker n.+1 fin_last i <> 0).
    rewrite kronecker_refl.
    destruct (dec_paths fin_last i) as [p | p].
    + destruct p. rewrite h. intros e. apply R1_neq_R0. refine (_ @ e). ring_paths.
    + rewrite (kronecker_neq _ _ _ p). intros e. apply R1_neq_R0. refine (_ @ e). ring_paths.
Qed.

Theorem lebesgue_vec_clear `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (n : nat)
  (c : Fin n -> R) (k : Fin n) (h : c k = 0) (E : (Fin n -> R) -> HProp) (mE : is_measurable E)
  : lebesgue_vec n (preimage (matrix_apply (clear_matrix c k)) E) = lebesgue_vec n E.
Proof.
  destruct n as [|n]; [destruct k |].
  set (t := swap k fin_last).
  set (Q := fun x : Fin n.+1 -> R => fun i => x (t i)).
  assert (hc : (fun i => c (t i)) fin_last = 0) by (unfold t; rewrite swap_r; exact h).
  destruct (clear_last_upper n (fun i => c (t i)) hc) as [uC dC].
  assert (p : (fun x : Fin n.+1 -> R => matrix_apply (clear_matrix c k) x)
              = (fun x => Q (matrix_apply (clear_matrix (fun i => c (t i)) fin_last) (Q x)))).
  { apply path_forall; intros x. rewrite !matrix_apply_clear. apply path_forall; intros i.
    unfold Q, clear_map. unfold t. rewrite swap_invol, swap_r. reflexivity. }
  change (lebesgue_vec n.+1 (preimage (fun x : Fin n.+1 -> R => matrix_apply (clear_matrix c k) x) E)
          = lebesgue_vec n.+1 E).
  rewrite p.
  pose proof (measurable_vec_permute n.+1 t _ mE) as m1.
  pose proof (measurable_vec_map_change _ _ _ (measurable_matrix_apply n.+1 (clear_matrix (fun i => c (t i)) fin_last)) _ m1) as m2.
  refine (lebesgue_vec_permute_inst n.+1 t _ m2 @ _).
  refine (lebesgue_vec_upper n.+1 _ uC dC _ m1 @ _).
  rewrite (det_clear_matrix _ _ hc), (Rabs_pos_eq 1 (Rlt_le_incl _ _ Rlt_0_1)).
  assert (e1 : @paths R (/ 1) 1) by (field_paths; exact (neq_not_Req _ _ R1_neq_R0)).
  rewrite e1, of_real_one, ennreal_mult_one_l.
  exact (lebesgue_vec_permute_inst n.+1 t E mE).
Qed.

(** * 3. Products of switches and clearings *)

Lemma abs_det_switch_or_clear `{Funext} (n : nat) (M : matrix (R := R) n n) (a : is_switch_or_clear M)
  : Rabs (det M) = 1.
Proof.
  destruct a as [[r1 [r2 q]] | [c [k [hc q]]]]; destruct q^.
  - destruct (dec_paths r1 r2) as [p | p].
    + destruct p. rewrite switch_row_matrix_refl, det_identity. exact Rabs_R1.
    + rewrite (det_switch_row_matrix r1 r2 p), Rabs_Ropp. exact Rabs_R1.
  - rewrite (det_clear_matrix c k hc). exact Rabs_R1.
Qed.

Lemma abs_det_product `{Funext} (n : nat) (l : list (matrix (R := R) n n)) (al : all_switch_or_clear l)
  : Rabs (det (matrix_product l)) = 1.
Proof.
  induction l as [|M l IH].
  - rewrite det_identity. exact Rabs_R1.
  - destruct al as [aM al]. change (Rabs (det (matrix_mult M (matrix_product l))) = 1).
    rewrite det_mult, Rabs_mult, (abs_det_switch_or_clear n M aM), (IH al). ring_paths.
Qed.

Theorem lebesgue_vec_product `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (n : nat)
  (l : list (matrix (R := R) n n)) (al : all_switch_or_clear l)
  (E : (Fin n -> R) -> HProp) (mE : is_measurable E)
  : lebesgue_vec n (preimage (matrix_apply (matrix_product l)) E) = lebesgue_vec n E.
Proof.
  revert E mE. induction l as [|M l IH]; intros E mE.
  - change (lebesgue_vec n (preimage (fun x : Fin n -> R => matrix_apply (identity_matrix n) x) E)
            = lebesgue_vec n E).
    assert (p : (fun x : Fin n -> R => matrix_apply (identity_matrix n) x) = idmap)
      by (apply path_forall; intros x; exact (matrix_apply_identity x)).
    rewrite p. reflexivity.
  - destruct al as [aM al].
    change (lebesgue_vec n (preimage (fun x : Fin n -> R => matrix_apply (matrix_mult M (matrix_product l)) x) E)
            = lebesgue_vec n E).
    assert (p : (fun x : Fin n -> R => matrix_apply (matrix_mult M (matrix_product l)) x)
                = (fun x => matrix_apply M (matrix_apply (matrix_product l) x)))
      by (apply path_forall; intros x; exact (matrix_apply_mult M _ x)).
    rewrite p.
    refine (IH al _ (measurable_vec_map_change _ _ _ (measurable_matrix_apply n M) _ mE) @ _).
    destruct aM as [[r1 [r2 q]] | [c [k [hc q]]]]; destruct q^.
    + exact (lebesgue_vec_switch n r1 r2 E mE).
    + exact (lebesgue_vec_clear n c k hc E mE).
Qed.

(** * 4. Invertible matrices *)

Theorem lebesgue_vec_linear `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (n : nat)
  (A B : matrix (R := R) n n) (inv : matrix_inverse A B)
  (E : (Fin n -> R) -> HProp) (mE : is_measurable E)
  : lebesgue_vec n (preimage (matrix_apply A) E) = of_real (/ Rabs (det A)) * lebesgue_vec n E.
Proof.
  destruct (invertible_factor (DecidablePaths0 := R_decpaths) A B inv) as [l [al [U [[uU dU] e]]]].
  destruct e^.
  change (lebesgue_vec n (preimage (fun x : Fin n -> R => matrix_apply (matrix_mult (matrix_product l) U) x) E)
          = of_real (/ Rabs (det (matrix_mult (matrix_product l) U))) * lebesgue_vec n E).
  assert (p : (fun x : Fin n -> R => matrix_apply (matrix_mult (matrix_product l) U) x)
              = (fun x => matrix_apply (matrix_product l) (matrix_apply U x)))
    by (apply path_forall; intros x; exact (matrix_apply_mult _ U x)).
  rewrite p, det_mult, Rabs_mult, (abs_det_product n l al), Rmult_1_l.
  refine (lebesgue_vec_upper n U uU dU _ (measurable_vec_map_change _ _ _
            (measurable_matrix_apply n (matrix_product l)) _ (measurable_vec_change _ _ mE)) @ _).
  apply ap. exact (lebesgue_vec_product n l al E (measurable_vec_change _ _ mE)).
Qed.

(** [λⁿ(A E) = |det A| λⁿ(E)]: the image [A E] is the preimage under the
    inverse [B]. *)
Corollary lebesgue_vec_linear_image `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (n : nat)
  (A B : matrix (R := R) n n) (inv : matrix_inverse A B)
  (E : (Fin n -> R) -> HProp) (mE : is_measurable E)
  : lebesgue_vec n (preimage (matrix_apply B) E) = of_real (Rabs (det A)) * lebesgue_vec n E.
Proof.
  refine (lebesgue_vec_linear n B A (snd inv, fst inv) E mE @ _).
  assert (p : Rabs (det A) * Rabs (det B) = 1).
  { rewrite <- Rabs_mult, <- det_mult, (fst inv), det_identity. exact Rabs_R1. }
  assert (hB : Rabs (det B) <> 0).
  { intros q. rewrite q in p. apply R1_neq_R0. refine (p^ @ _). ring_paths. }
  apply (ap (fun r => of_real r * _)).
  transitivity (/ Rabs (det B) * (Rabs (det A) * Rabs (det B))).
  - rewrite p. ring_paths.
  - field_paths. exact (neq_not_Req _ _ hB).
Qed.
