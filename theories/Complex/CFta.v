(** The fundamental theorem of algebra, by Cauchy's estimate ([fta_estimate]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Theorem 5.3.2 (p. 85), read in
    the authors' PDF on the rendered page. Beck uses the integral formula at the
    centre on large circles; so does this proof, through [cauchy_estimate] at
    [k = 0]. It needs no bound on the inner disc, so no compactness; Liouville's
    theorem itself would need [1 / P] bounded on a closed disc. A root that
    exists only through the contradiction needs [ExcludedMiddle], which the
    constructive proof of the map's next rows does without.

    Contents:
    1. The reciprocal of a polynomial with no root
    2. The theorem

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Monoid Ring Field Power
  CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Polynomial PolyEval PolyDegree.
From Quince.Analysis Require Import Pi Complex ComplexModulus ComplexSeries.
From Quince.Complex Require Import CDerivative CDerivativeRational CPath CPathIntegral CCircle
  CIntegral CCoefficient CWinding CIntegralFormula CPolyBound.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Section Fta.
  Context `{Funext}.

  (** * 1. The reciprocal of a polynomial with no root *)

  Lemma C_inv_eval_derivable (P : poly (R := C)) (nz : forall z, eval P z <> 0)
    : {f' : C -> C & forall z, C_derivable_pt_lim (fun w => / eval P w) z (f' z)}.
  Proof.
    refine (fun z => - ((C_derivable_eval P z).1 * / (eval P z * eval P z)); fun z => _).
    exact (C_derivable_pt_lim_inv (eval P) z _ (nz z) (C_derivable_eval P z).2).
  Qed.

  Lemma inv_small (K v r A : R) (hK : 0 < K) (hv : 0 < v) (hr : / (K * v) < r) (hrA : r ≤ A)
    : / (K * A) < v.
  Proof.
    pose proof (Rmult_lt_0_compat _ _ hK hv) as Q.
    pose proof (Rmult_lt_compat_l _ _ _ Q hr) as L.
    rewrite (Rinv_l _ (Rlt_neq _ Q)) in L.
    assert (r0 : 0 < r) by (pose proof (Rinv_pos _ Q); linarith).
    assert (A0 : 0 < A) by linarith.
    pose proof (Rmult_lt_0_compat _ _ hK A0) as Q2.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ Q) hrA) as M.
    assert (e : K * v * A = v * (K * A)) by cring_paths.
    rewrite e in M.
    pose proof (Rmult_lt_compat_l _ _ _ (Rinv_pos _ Q2) (Rlt_le_trans _ _ _ L M)) as F.
    rewrite Rmult_1_r in F.
    assert (e2 : / (K * A) * (v * (K * A)) = v * ((K * A) / (K * A))) by cring_paths.
    rewrite e2, (Rinv_l _ (Rlt_neq _ Q2)), Rmult_1_r in F. exact F.
  Qed.

  (** * 2. The theorem *)

  (** Beck's Theorem 5.3.2. *)
  Theorem fta_estimate (P : poly (R := C)) (n : nat) (hd : deg_lt P (S (S n)))
    (hc : pcoeff P (S n) <> 0)
    : merely {z : C & eval P z = 0}.
  Proof.
    destruct (LEM (merely {z : C & eval P z = 0}) _) as [y | no]; [exact y | apply Empty_rec].
    assert (nz : forall z, eval P z <> 0) by exact (fun z e => no (tr (z; e))).
    pose proof (poly_bounds P (S n) hd hc) as Bd. strip_truncations.
    destruct Bd as [R0 [h0 B]].
    destruct (C_inv_eval_derivable P nz) as [f' hf].
    set (f := fun w => / eval P w) in *.
    pose proof (Rdiv_pos _ 2 (Cmod_pos _ hc) Rlt_0_2) as hK.
    set (K := Cmod (pcoeff P (S n)) / 2) in *.
    assert (hv : 0 < Cmod (f 0)).
    { unfold f. rewrite (Cmod_inv _ (nz 0)). exact (Rinv_pos _ (Cmod_pos _ (nz 0))). }
    set (v := Cmod (f 0)) in *.
    pose proof (Rinv_pos _ (Rmult_lt_0_compat _ _ hK hv)) as Hi.
    pose proof Rlt_0_1 as ho.
    set (r := R0 + 1 + / (K * v)).
    assert (r1 : 1 ≤ r) by (unfold r; linarith).
    assert (rR : R0 ≤ r) by (unfold r; linarith).
    assert (ri : / (K * v) < r) by (unfold r; linarith).
    assert (hr : 0 < r) by linarith.
    pose proof (cauchy_integral_formula_center f f' 0 (r + 1) r hr ltac:(linarith)
                  (fun z _ => hf z)) as I.
    assert (ha : has_path_integral (fun z => f z / npow (z - 0) (S 0)) (Ccircle 0 r)
                   (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * f 0)).
    { refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) I).
      assert (e : npow (Ccircle 0 r t - 0) (S 0) = Ccircle 0 r t - 0)
        by (rewrite npow_succ, npow_zero; cring_paths).
      rewrite e. reflexivity. }
    assert (hrA : r ≤ pow r (S n)).
    { rewrite pow_S. pose proof (pow_R1_Rle _ n r1) as G.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hr) G) as L.
      rewrite Rmult_1_r in L. exact L. }
    assert (rp : 0 < pow r (S n)) by linarith.
    pose proof (Rmult_lt_0_compat _ _ hK rp) as Q.
    assert (hM : forall t, 0 ≤ t -> t ≤ 2 * pi -> Cmod (f (Ccircle 0 r t)) ≤ / (K * pow r (S n))).
    { intros t _ _. unfold f. rewrite (Cmod_inv _ (nz _)).
      pose proof (Ccircle_dist 0 r t (Rlt_le_incl _ _ hr)) as D.
      assert (e : Ccircle 0 r t - 0 = Ccircle 0 r t) by cring_paths.
      rewrite e in D.
      pose proof (fst (B (Ccircle 0 r t) (Rle_rewrite_r D^ rR))) as L.
      rewrite D in L.
      exact (Rinv_le_contravar _ _ Q L). }
    pose proof (cauchy_estimate f 0 r _ hr 0 (f 0) ha hM) as E.
    assert (p0 : / (K * pow r (S n)) / pow r 0 = / (K * pow r (S n))).
    { assert (u : forall a : R, a / 1 = a)
        by (intro a; cfield_paths; exact (Rlt_neq _ Rlt_0_1)).
      exact (u _). }
    rewrite p0 in E.
    pose proof (inv_small K v r _ hK hv ri hrA) as S.
    exact (Rlt_irrefl _ (Rle_lt_trans _ _ _ E S)).
  Qed.
End Fta.

End Classical.
