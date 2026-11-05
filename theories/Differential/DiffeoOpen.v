(** The image of an open set under a C¹ diffeomorphism
    ([Differential/C1Diffeo]'s [IsC1DiffeoOn U V g h Dg Dh]) has measure
    at most the integral of [|det Dg|] over it:
    [λ(V ⊓ preimage h W) ≤ ∫ 1_W |det Dg|] for open [W ⊆ U]
    ([lebesgue_vec_open_le]). The points of [W] in a good cell at every
    level from [m] on ([good_from]) increase to [W]
    (Differential/DiffeoGood's [grid_good_eventually]), and each such set
    lies in the union of the good cells of level [m], bounded by
    Differential/DiffeoCells' [good_union_image_le]; continuity from below
    gives the bound with the factor [(1 + η n)ⁿ (1 + ε)]
    ([open_image_le_factor]). With [ε = x] and [η = x / (n + 1)] the
    factor is at most [(1 + x)ⁿ⁺¹ ≤ 1 + x 3ⁿ⁺¹] ([pow_one_plus_le]), so it
    tends to [1] ([ennreal_le_of_factor]). Example: [good_from]
    unfolded.

    Original, following Lebl, *Basic Analysis II*, version 6.3, section
    10.7, the proof of Theorem 10.7.2 (pp. 135–136), there for the
    Riemann integral over a compact set.

    Contents:
    1. The factor tends to one
    2. Open sets
    3. Examples

    Layer: Differential.
    Dependencies: C1Diffeo, DiffeoMeasurable, DiffeoGrid, DiffeoGood,
    DiffeoCells; Measure SigmaAlgebra, ExtendedReal, ExtendedSeries,
    ExtendedArith, ExtendedSup, Measure, MeasureLimits, SimpleIntegral,
    Integral, VecSigma, VecGrid, LebesgueVec; Analysis OpenVec;
    LinearAlgebra Determinant; Algebra FreeModule, Matrix; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs, Pow,
    MinMax; Hierarchy Fin, Operations, Notations, Orders, OrderedRing,
    OrderedField, Subsets, HPropLattice, CompleteLattice, Projective; HoTT
    Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin Operations Notations Orders OrderedRing OrderedField
  Subsets HPropLattice CompleteLattice Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Pow MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import Determinant.
From Quince.Analysis Require Import OpenVec.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal ExtendedSeries ExtendedArith
  ExtendedSup Measure MeasureLimits SimpleIntegral Integral VecSigma VecGrid LebesgueVec.
From Quince.Differential Require Import C1Diffeo DiffeoMeasurable DiffeoGrid DiffeoGood
  DiffeoCells.

Local Open Scope hierarchy_scope.

(** * 1. The factor tends to one *)

(** [(1 + x)ᵏ ≤ 1 + x 3ᵏ] for [0 ≤ x ≤ 1]. *)
Lemma pow_one_plus_le (x : R) (p0 : 0 ≤ x) (p1 : x ≤ 1) (k : nat)
  : pow (1 + x) k ≤ 1 + x * pow (1 + 1 + 1) k.
Proof.
  induction k as [| k IH].
  - change (1 ≤ 1 + x * 1). assert (e : x * 1 = x) by ring_paths. rewrite e. linarith.
  - change (pow (1 + x) (S k)) with ((1 + x) * pow (1 + x) k).
    change (pow (1 + 1 + 1) (S k)) with ((1 + 1 + 1) * pow (1 + 1 + 1) k).
    pose proof (pow_R1_Rle (1 + 1 + 1) k ltac:(pose proof Rlt_0_1; linarith)) as t1.
    pose (T := pow (1 + 1 + 1) k). fold T in IH, t1 |- *.
    assert (q : 0 ≤ 1 + x) by linarith. assert (pT : 0 ≤ T) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ q IH) as a.
    assert (b : x * (x * T) ≤ 1 * (x * T))
      by exact (Rmult_le_compat_r _ _ _ (Rmult_le_pos _ _ p0 pT) p1).
    assert (c : x * 1 ≤ x * T) by exact (Rmult_le_compat_l _ _ _ p0 t1).
    assert (e1 : (1 + x) * (1 + x * T) = 1 + x * 1 + x * T + x * (x * T)) by ring_paths.
    assert (e2 : 1 + x * ((1 + 1 + 1) * T) = 1 + x * T + x * T + 1 * (x * T)) by ring_paths.
    rewrite e1 in a. rewrite e2. linarith.
Qed.

(** What every factor [1 + x C] with [0 < x ≤ 1] keeps above, [b] stays
    above. *)
Lemma ennreal_le_of_factor `{Funext} (a b : ennreal) (C : R) (pC : 0 ≤ C)
  (h : forall x, 0 < x -> x ≤ 1 -> a ≤ of_real (1 + x * C) * b)
  : a ≤ b.
Proof.
  destruct b as [[B pB] | []]; [| exact (le_infty _)].
  apply (ennreal_le_of_le_plus_eps _ _ (fun e => inl_ne_inr _ _ e)). intros d pd.
  assert (pCB : 0 < C * B + 1) by (pose proof (Rmult_le_pos _ _ pC pB); pose proof Rlt_0_1; linarith).
  pose (x := Rmin 1 (d / (C * B + 1))).
  assert (px : 0 < x) by exact (Rmin_pos _ _ Rlt_0_1 (Rdiv_pos _ _ pd pCB)).
  assert (x1 : x ≤ 1) by exact (Rmin_l _ _).
  refine (transitivity (h x px x1) _).
  change (inl (B; pB)) with (fin B pB). rewrite <- (of_real_fin B pB).
  assert (p1 : 0 ≤ 1 + x * C) by (pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ px) pC); linarith).
  rewrite (of_real_mult_nonneg _ _ p1), <- (of_real_plus _ _ pB (Rlt_le_incl _ _ pd)).
  apply of_real_le.
  assert (xd : x * (C * B + 1) ≤ d / (C * B + 1) * (C * B + 1))
    by exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pCB) (Rmin_r _ _)).
  assert (e1 : d / (C * B + 1) * (C * B + 1) = d)
    by (field_paths; exact (Rlt_Req_neq' _ pCB)).
  assert (e2 : (1 + x * C) * B = B + (x * (C * B + 1) - x)) by ring_paths.
  rewrite e2. linarith.
Qed.

Section Open.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {n : nat}
    (U V : fvec (R := R) n -> HProp) (g h : fvec (R := R) n -> fvec n)
    (Dg Dh : fvec (R := R) n -> matrix (R := R) n n) `{!IsC1DiffeoOn U V g h Dg Dh}.

  (** * 2. Open sets *)

  (** The points of [W] in a good cell at every level from [m] on. *)
  Definition good_from (W : fvec (R := R) n -> HProp) (eta eps : R) (m : nat)
    : fvec (R := R) n -> HProp
    := fun y => Build_HProp (W y * forall m', (m <= m')%nat -> sup (good_cell g Dg Dh W eta eps m') y)%type.

  Lemma measurable_good_from (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W) (eta eps : R)
    (m : nat)
    : is_measurable (good_from W eta eps m).
  Proof.
    pose (F := fun m' y => Build_HProp ((m <= m')%nat -> sup (good_cell g Dg Dh W eta eps m') y)).
    assert (mF : forall m', is_measurable (F m')).
    { intros m'. destruct (dec (m <= m')%nat) as [l | nl].
      - refine (measurable_ext _ _ _ _
                  (measurable_sup _ (fun j => measurable_good_cell g Dg Dh W eta eps m' j))).
        + intros y hy _. exact hy.
        + intros y hy. exact (hy l).
      - refine (measurable_ext ⊤ _ _ _ measurable_top).
        + intros y _ l. destruct (nl l).
        + intros y _. exact tt. }
    refine (measurable_ext _ _ _ _ (measurable_meet _ _ (measurable_vec_isopen W oW)
                                      (measurable_inf_seq F mF))).
    - intros y [w hy]. exact (w, hy).
    - intros y [w hy]. exact (w, hy).
  Qed.

  (** Lebl's bound on an open set, with the factor [(1 + η n)ⁿ (1 + ε)]. *)
  Theorem open_image_le_factor (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
    (hW : subset W U) (eta eps : R) (he : 0 < eta) (pe : 0 < eps)
    : lebesgue_vec n (V ⊓ preimage h W)
      ≤ of_real (pow (1 + eta * of_nat n) n * (1 + eps))
        * lintegral (lebesgue_vec n) (fun y => indicator W y * of_real (Rabs (det (Dg y)))).
  Proof.
    pose proof (Rlt_le_incl _ _ he) as he'. pose proof (Rlt_le_incl _ _ pe) as pe'.
    pose (Hs := fun m => V ⊓ preimage h (good_from W eta eps m)).
    assert (mH : forall m, is_measurable (Hs m))
      by (intros m; exact (measurable_diffeo_image U V g h Dg Dh _
                             (measurable_good_from W oW eta eps m))).
    assert (inc : forall m, subset (Hs m) (Hs (S m))).
    { intros m y [v [w hy]]. refine (v, (w, _)). intros m' l.
      exact (hy m' (leq_trans (leq_succ_r (leq_refl m)) l)). }
    assert (cover : subset (V ⊓ preimage h W) (sup Hs)).
    { intros y [v w].
      pose proof (grid_good_eventually U V g h Dg Dh W oW hW eta eps he pe (h y) w) as e.
      strip_truncations. destruct e as [m0 e]. apply tr. exists m0.
      refine (v, (w, _)). intros m' l. destruct (e m' l) as [hx gd].
      pose (k := cell_index m' (h y)). pose proof (vec_index_cell_code k) as p.
      apply tr. exists (cell_code k). refine ((_, _), _).
      - rewrite p. exact (grid_cell_index m' (h y) hx).
      - exact (ap cell_code p).
      - rewrite p. exact (tr gd). }
    refine (transitivity (emeasure_mono (lebesgue_vec n) _ _
                            (measurable_diffeo_image U V g h Dg Dh _ (measurable_vec_isopen W oW))
                            (measurable_sup _ mH) cover) _).
    rewrite (emeasure_continuous_below_sup (lebesgue_vec n) Hs mH inc).
    apply sup_seq_le. intros m.
    refine (transitivity _ (good_union_image_le U V g h Dg Dh W hW eta eps he' pe' m)).
    refine (emeasure_mono (lebesgue_vec n) _ _ (mH m)
              (measurable_diffeo_image U V g h Dg Dh _
                 (measurable_sup _ (fun j => measurable_good_cell g Dg Dh W eta eps m j))) _).
    intros y [v [_ hy]]. exact (v, hy m (leq_refl m)).
  Qed.

  (** Lebl's bound on an open set: [λ(g(W)) ≤ ∫_W |det Dg|]. *)
  Theorem lebesgue_vec_open_le (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
    (hW : subset W U)
    : lebesgue_vec n (V ⊓ preimage h W)
      ≤ lintegral (lebesgue_vec n) (fun y => indicator W y * of_real (Rabs (det (Dg y)))).
  Proof.
    pose proof (of_nat_nonneg (A := R) n) as pn.
    assert (p3 : 0 ≤ pow (1 + 1 + 1) (S n)) by (apply pow_le; pose proof Rlt_0_1; linarith).
    apply (ennreal_le_of_factor _ _ _ p3). intros x px x1.
    assert (pn1 : 0 < of_nat (A := R) n + 1) by (pose proof Rlt_0_1; linarith).
    pose (eta := x / (of_nat n + 1)).
    assert (pe : 0 < eta) by exact (Rdiv_pos _ _ px pn1).
    refine (transitivity (open_image_le_factor W oW hW eta x pe px) _).
    apply ennreal_mult_le_compat_r. apply of_real_le.
    assert (en : eta * of_nat n ≤ x).
    { assert (e : x - eta * of_nat n = eta) by (unfold eta; field_paths; exact (Rlt_Req_neq' _ pn1)).
      pose proof (Rlt_le_incl _ _ pe). linarith. }
    assert (q0 : 0 ≤ 1 + eta * of_nat n)
      by (pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ pe) pn); linarith).
    pose proof (pow_incr _ (1 + x) n q0 ltac:(linarith)) as a.
    pose proof (pow_one_plus_le x (Rlt_le_incl _ _ px) x1 (S n)) as b.
    change (pow (1 + x) (S n)) with ((1 + x) * pow (1 + x) n) in b.
    assert (q1 : 0 ≤ 1 + x) by (pose proof (Rlt_le_incl _ _ px); linarith).
    pose proof (Rmult_le_compat_r _ _ _ q1 a) as c.
    assert (e : pow (1 + x) n * (1 + x) = (1 + x) * pow (1 + x) n) by ring_paths.
    linarith.
  Qed.

End Open.

(** * 3. Examples *)

Example good_from_at `{Univalence} {n : nat} (g : fvec (R := R) n -> fvec n)
  (Dg Dh : fvec (R := R) n -> matrix (R := R) n n) (W : fvec (R := R) n -> HProp)
  (eta eps : R) (m : nat) (y : fvec (R := R) n)
  : good_from g Dg Dh W eta eps m y
    = Build_HProp (W y * forall m', (m <= m')%nat -> sup (good_cell g Dg Dh W eta eps m') y)%type
  := idpath.
