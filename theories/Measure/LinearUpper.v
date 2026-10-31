(** Lebesgue measure under an upper triangular matrix [U] with a nonzero
    diagonal: [λⁿ(U⁻¹ E) = |det U|⁻¹ λⁿ(E)] for measurable [E]. By
    induction on [n]. Write [U (y, t) = (U' y + t u, δ t)], [U'] its top
    left block ([matrix_top]), [δ] its last diagonal entry. The section
    at [t] of the preimage of a box [B × [α, β]] is empty unless
    [δ t ∈ [α, β]], and is then [U'⁻¹] of [B] moved by [- t u], of
    measure [|det U'|⁻¹ λⁿ(B)] by the hypothesis. So the integral over
    [t] of the sections' measures is that constant times the length of
    [{t | δ t ∈ [α, β]}], [|δ|⁻¹ (β - α)] by [epushforward_dilate]; with
    [det U = det U' ⬝ δ] the scaled image of [λⁿ⁺¹] under [U] gives each
    box its volume, and is [λⁿ⁺¹] by [measure_vec_unique]. Each section
    is read pointwise, so the measures of the sections need not be
    measurable as a function of [t]: proved so, at the universes where
    [lebesgue_vec] is a measure, they are not (docs/process/pitfalls.md,
    Universes). Example: the last row of [U] applied to [(y, t)].

    Original; Tao, *An Introduction to Measure Theory* (2011, preliminary
    version), Exercise 1.2.21, p. 41, for the statement, and Exercise
    1.1.11, for the route through elementary matrices.

    Contents:
    1. Upper triangular matrices on [(y, t)]
    2. Boxes
    3. The theorem

    Layer: Measure.
    Dependencies: ExtendedArith, LinearChange, MeasureScale, VecBoxUnique,
    LebesgueVec, VecSigma, ProductSigma, MeasurableExtended, IntegralDilate,
    SimpleIntegral, Integral, ChangeOfVariables, LebesgueBorel, Measure,
    MeasurableMap, Borel, ExtendedToReal, ExtendedSeries, ExtendedReal,
    SigmaAlgebra; Topology CompactBox, CompactInterval; LinearAlgebra
    BackSubstitution, DetInvertible, Determinant, PermSum; Algebra
    FreeModule, Matrix, MatrixRing; Combinatorics ListSum; Numbers Linarith;
    Reals Axioms, Derived, Ring, Order, Inequalities, Abs, AbsTriangle;
    Hierarchy Fin, FinSnoc, Operations, Notations, Subsets, Projective, List; HoTT
    Basics, Types, ExcludedMiddle; Stdlib Setoid, Morphisms, Ring, Field
    (for [field_paths]).

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Fin FinSnoc Operations Notations Subsets Projective List.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import PermSum Determinant BackSubstitution DetInvertible.
From Quince.Topology Require Import CompactInterval CompactBox.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries ExtendedToReal Measure SimpleIntegral Integral
  ChangeOfVariables LebesgueBorel IntegralDilate MeasurableExtended VecSigma ProductSigma
  LebesgueVec VecBoxUnique MeasureScale LinearChange.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

(** * 1. Upper triangular matrices on [(y, t)] *)

Lemma upper_apply_snoc `{Funext} (n : nat) (U : matrix (R := R) n.+1 n.+1)
  (u : is_upper_triangular U) (y : Fin n -> R) (t : R)
  : matrix_apply U (vec_snoc (y, t))
    = vec_snoc (fun i => matrix_apply (matrix_top U) y i + U (inl i) (inr tt) * t,
                U (inr tt) (inr tt) * t).
Proof.
  apply path_forall; intros [i|[]].
  - reflexivity.
  - exact (upper_triangular_last U u _).
Qed.

Example upper_apply_snoc_last `{Funext} (n : nat) (U : matrix (R := R) n.+1 n.+1)
  (u : is_upper_triangular U) (y : Fin n -> R) (t : R)
  : matrix_apply U (vec_snoc (y, t)) (inr tt) = U (inr tt) (inr tt) * t
  := ap10 (upper_apply_snoc n U u y t) (inr tt).

Lemma det_upper_snoc `{Funext} (n : nat) (U : matrix (R := R) n.+1 n.+1) (u : is_upper_triangular U)
  : det U = det (matrix_top U) * U (inr tt) (inr tt).
Proof.
  rewrite (det_upper_triangular U u), (det_upper_triangular _ (is_upper_triangular_top U u)).
  reflexivity.
Qed.

(** * 2. Boxes *)

(** The scaled image of [λⁿ⁺¹] under [U] gives a box its volume, given
    the theorem for the top left block. *)
Lemma upper_box `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (n : nat)
  (U : matrix (R := R) n.+1 n.+1) (u : is_upper_triangular U) (d : diagonal_nonzero U)
  (IH : forall E, is_measurable E
        -> lebesgue_vec n (preimage (matrix_apply (matrix_top U)) E)
           = of_real (/ Rabs (det (matrix_top U))) * lebesgue_vec n E)
  (a b : Fin n.+1 -> R) (hab : forall i, a i ≤ b i)
  : of_real (Rabs (det U)) * lebesgue_vec n.+1 (preimage (matrix_apply U) (vec_box a b))
    = lebesgue_vec n.+1 (vec_box a b).
Proof.
  assert (hdl : U (inr tt) (inr tt) <> 0) by exact (d (inr tt)).
  assert (hU' : det (matrix_top U) <> 0).
  { rewrite (det_upper_triangular (matrix_top U) (is_upper_triangular_top U u)).
    exact (prod_fin_neq_0 n _ (fun i => d (inl i))). }
  pose proof (measurable_matrix_apply n.+1 U _ (measurable_vec_box _ a b)) as mP.
  rewrite (lebesgue_vec_sections n _ mP).
  set (C := / Rabs (det (matrix_top U)) * prod_fin n (fun i => b (inl i) - a (inl i))).
  assert (hC : 0 ≤ C).
  { apply Rmult_le_pos.
    - apply Rlt_le_incl, Rinv_pos, Rabs_pos_lt, hU'.
    - apply prod_fin_nonneg. intros i. pose proof (hab (inl i)). linarith. }
  set (I := preimage (fun t => U (inr tt) (inr tt) * t) (closed_interval (a (inr tt)) (b (inr tt)))).
  assert (e : (fun t => lebesgue_vec n (fun y => preimage (matrix_apply U) (vec_box a b) (vec_snoc (y, t))))
              = srep_value (cons ((C; hC), I) nil)).
  { apply path_forall; intros t. cbn beta. unfold srep_value, indicator.
    destruct (LEM (I t) _) as [h | h].
    - transitivity (lebesgue_vec n (preimage (matrix_apply (matrix_top U))
                      (vec_box (fun i => a (inl i) - U (inl i) (inr tt) * t) (fun i => b (inl i) - U (inl i) (inr tt) * t)))).
      { apply ap. apply path_subset; intros y q.
        - unfold preimage in q |- *. rewrite (upper_apply_snoc n U u) in q.
          intros i. destruct (q (inl i)) as [l r]. cbn [fst snd vec_snoc fin_snoc] in l, r. split; linarith.
        - unfold preimage in q |- *. rewrite (upper_apply_snoc n U u).
          intros [i|[]].
          + destruct (q i) as [l r]. cbn [fst snd vec_snoc fin_snoc]. split; linarith.
          + exact h. }
      rewrite (IH _ (measurable_vec_box _ _ _)).
      assert (hab' : forall i, a (inl i) - U (inl i) (inr tt) * t ≤ b (inl i) - U (inl i) (inr tt) * t).
      { intros i. pose proof (hab (inl i)). linarith. }
      rewrite (lebesgue_vec_box n _ _ hab').
      refine (of_real_mult_nonneg _ _ (Rlt_le_incl _ _ (Rinv_pos _ (Rabs_pos_lt _ hU'))) @ _).
      refine (_ @ (ennreal_plus_comm _ _ @ ennreal_plus_zero_l _)^).
      refine (_ @ (ennreal_mult_comm _ _ @ ennreal_mult_one_l _)^).
      refine (_ @ of_real_fin C hC). unfold C. apply (ap (fun z => of_real (_ * z))), prod_fin_ext. intros i. linarith.
    - pose proof (ismeasure_lebesgue_vec n).
      transitivity (lebesgue_vec n ⊥).
      { apply ap. apply path_subset; intros y q; [| exact (Empty_rec q)].
        apply h. unfold preimage in q. rewrite (upper_apply_snoc n U u) in q. exact (q (inr tt)). }
      rewrite emeasure_bot.
      refine (_ @ (ennreal_plus_comm _ _ @ ennreal_plus_zero_l _)^).
      exact (ennreal_mult_comm _ _ @ ennreal_mult_zero_l _)^. }
  rewrite e.
  pose proof (measurable_scale (U (inr tt) (inr tt)) _ (borel_closed_interval (a (inr tt)) (b (inr tt)))) as mI.
  rewrite (lintegral_indicator lebesgue (C; hC) I mI).
  pose proof (ap10 (epushforward_dilate _ hdl) (closed_interval (a (inr tt)) (b (inr tt)))) as eI.
  change (lebesgue I = fin (Rabs (/ U (inr tt) (inr tt))) (Rabs_pos _)
                       * lebesgue (closed_interval (a (inr tt)) (b (inr tt)))) in eI.
  rewrite eI, (lebesgue_closed_interval _ _ (hab (inr tt))), (lebesgue_vec_box n.+1 a b hab).
  change (inl (C; hC)) with (fin C hC).
  rewrite <- (of_real_fin C hC), <- (of_real_fin _ (Rabs_pos (/ U (inr tt) (inr tt)))).
  pose proof (Rabs_pos (/ U (inr tt) (inr tt))) as hr.
  assert (hba : 0 ≤ b (inr tt) - a (inr tt)) by (pose proof (hab (inr tt)); linarith).
  rewrite (of_real_mult_nonneg _ _ hr), (of_real_mult_nonneg _ _ hC),
    (of_real_mult_nonneg _ _ (Rabs_pos _)).
  apply ap. change (prod_fin n.+1 (fun i => b i - a i))
    with (prod_fin n (fun i => b (inl i) - a (inl i)) * (b (inr tt) - a (inr tt))).
  unfold C. rewrite (det_upper_snoc n U u), Rabs_mult, (Rabs_inv _ hdl).
  pose proof (Rabs_pos_lt _ hU'). pose proof (Rabs_pos_lt _ hdl).
  field_paths. exact (Logic.conj (neq_not_Req _ _ (Rlt_neq _ (Rabs_pos_lt _ hdl))) (neq_not_Req _ _ (Rlt_neq _ (Rabs_pos_lt _ hU')))).
Qed.

(** * 3. The theorem *)

Theorem lebesgue_vec_upper `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (n : nat)
  (U : matrix (R := R) n n) (u : is_upper_triangular U) (d : diagonal_nonzero U)
  (E : (Fin n -> R) -> HProp) (mE : is_measurable E)
  : lebesgue_vec n (preimage (matrix_apply U) E) = of_real (/ Rabs (det U)) * lebesgue_vec n E.
Proof.
  assert (hU : det U <> 0).
  { rewrite (det_upper_triangular U u). exact (prod_fin_neq_0 n _ d). }
  pose proof (Rabs_pos_lt _ hU) as hk.
  refine ((of_real_inv_cancel _ hk _)^ @ ap _ _).
  revert U u d E mE hU hk. induction n as [|n IH]; intros U u d E mE hU hk.
  - assert (p : det U = 1) by exact (det_upper_triangular U u).
    rewrite p, (Rabs_pos_eq 1 (Rlt_le_incl _ _ Rlt_0_1)), of_real_one, ennreal_mult_one_l.
    apply ap. apply path_forall; intros x. unfold preimage. apply ap.
    apply path_forall; intros [].
  - refine (measure_vec_unique n.+1 (fun A => of_real (Rabs (det U))
               * epushforward (fun x : Fin n.+1 -> R => (matrix_apply U x : Fin n.+1 -> R)) (lebesgue_vec n.+1) A) _ E mE).

    1: exact (ismeasure_scale _ _ (of_real_ne_infty _) (IsMeasure0 := ismeasure_epushforward
        (fun x : Fin n.+1 -> R => (matrix_apply U x : Fin n.+1 -> R)) (lebesgue_vec n.+1)
        (IsMeasure0 := ismeasure_lebesgue_vec n.+1)
        (IsMeasurableMap0 := measurable_vec_map_change _ _ _ (measurable_matrix_apply n.+1 U)))).
    intros a b hab.
    apply (upper_box n U u d); [| exact hab].
    intros F mF.
    assert (hU' : det (matrix_top U) <> 0).
    { rewrite (det_upper_triangular _ (is_upper_triangular_top U u)).
      exact (prod_fin_neq_0 n _ (fun i => d (inl i))). }
    pose proof (Rabs_pos_lt _ hU') as hk'.
    refine ((of_real_inv_cancel _ hk' _)^ @ ap _ _).
    exact (IH (matrix_top U) (is_upper_triangular_top U u) (diagonal_nonzero_top U d) F mF hU' hk').
Qed.
