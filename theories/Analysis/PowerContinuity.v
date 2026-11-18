(** Continuity of the real power [b ↦ power b e] for a positive
    exponent [e]: at a positive point it agrees nearby with
    [exp (e * ln b)]; at a negative point it is zero nearby; at zero,
    [b < ε^(1/e)] gives [power b e < ε].

    Re-proved from FormalML utils/RealAdd ([derivable_pt_lim_power'],
    used upstream for continuity; the module names no author; IBM's
    FormalML project).
    Changes: proved directly from the [ε]-[δ] form, through the
    continuity of [exp] and [ln], rather than from derivatives; zero is
    a point of continuity, which upstream's derivative does not cover.
    Upstream's lemma is the derivative [y * power x (y - 1)] at
    [0 < x] for every exponent [y]; here continuity only, and for a
    positive exponent.

    Layer: Analysis.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Rpower FunctionLimits Continuity ExpDerivative
  LnDerivative RealPower.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Lemma continuity_power (e : R) (he : 0 < e) (x : R) : continuity_pt (fun b => power b e) x.
Proof.
  apply continuity_pt_of_full. intros eps heps.
  destruct (Rlt_trichotomy 0 x) as [[hx | hx] | hx].
  - pose (g := fun b => exp (e * ln b)).
    assert (cg : continuity_pt g x).
    { refine (continuity_pt_comp ln (fun t => exp (e * t)) x (continuity_ln x hx) _).
      refine (continuity_pt_comp (fun t => e * t) exp (ln x) _ (continuity_exp _)).
      exact (continuity_pt_scal e _ _ (continuity_pt_id _)). }
    refine (Trunc_rec _ (continuity_pt_full g x cg eps heps)). intros [d [hd H]].
    apply tr. exists (Rmin d x). refine (Rmin_pos _ _ hd hx, _). intros b hb.
    assert (hb0 : 0 < b).
    { destruct (Rabs_def2 _ _ (Rlt_le_trans _ _ _ hb (Rmin_r d x))) as [_ h2]. linarith. }
    rewrite (power_pos_base b e hb0), (power_pos_base x e hx).
    exact (H b (Rlt_le_trans _ _ _ hb (Rmin_l d x))).
  - destruct hx. apply tr. exists (power eps (/ e)).
    refine (power_pos _ _ heps, _). intros b hb.
    rewrite (power_nonpos_base 0 e (Rle_refl 0)).
    assert (hlt : power b e < eps).
    { destruct (Rle_lt_dec b 0) as [l | l].
      - rewrite (power_nonpos_base b e l). exact heps.
      - assert (hb' : b < power eps (/ e)).
        { refine (Rle_lt_trans _ _ _ _ hb). pose proof (Rle_abs (b - 0)). unfold Rdist. linarith. }
        refine (Rlt_rewrite_r (power_cancel_inv eps e (Rlt_le_incl _ _ heps) he) _).
        exact (power_lt_base b _ e (Rlt_le_incl _ _ l) hb' he). }
    pose proof (power_nonneg b e). unfold Rdist. apply Rabs_def1; linarith.
  - apply tr. exists (- x). refine (Ropp_lt_0 x hx, _). intros b hb.
    assert (hb0 : b ≤ 0).
    { destruct (Rabs_def2 _ _ hb) as [h1 _]. linarith. }
    rewrite (power_nonpos_base b e hb0), (power_nonpos_base x e (Rlt_le_incl _ _ hx)).
    rewrite Rdist_eq. exact heps.
Qed.

Example continuity_power_one (x : R) : continuity_pt (fun b => power b 1) x.
Proof. exact (continuity_power 1 Rlt_0_1 x). Qed.

End Classical.
