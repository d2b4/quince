(** The rational rules of the complex derivative: reciprocals, quotients,
    powers; and so every polynomial's evaluation is differentiable.

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First
    Course in Complex Analysis, edition 1.6 (August 2025), Proposition
    2.2.5 (p. 27), read on the rendered page: (c), and (d) only for
    positive [n], as [(wⁿ⁺¹)' = (n + 1) wⁿ]; (d) for negative [n] is not
    stated.

    Contents:
    1. Reciprocals and quotients
    2. Powers and polynomials

    Layer: Complex.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import List Notations Field DecField Power
  CRingTactic.
From Quince.Reals Require Import Axioms Inequalities.
From Quince.Algebra Require Import Polynomial PolyEval.
From Quince.Analysis Require Import Sequences Complex ComplexModulus.
From Quince.Complex Require Import CLimit CLimitAlgebra CDerivative.
Local Open Scope hierarchy_scope.

(** * 1. Reciprocals and quotients *)

Lemma C_derivable_pt_lim_inv_id `{lem : ExcludedMiddle} `{ua : Univalence} (w0 : C) (ne : w0 <> 0)
  : C_derivable_pt_lim (fun w => / w) w0 (- (/ w0 * / w0)).
Proof.
  pose proof (C_limit_shift _ _ _ (C_limit_id w0)) as c.
  refine (C_limit_near_ext (fun h => - (/ (w0 + h) * / w0)) _ _ _ _
            (C_limit_neg _ _ _ (C_limit_mult _ _ _ _ _ (C_limit_inv _ _ _ ne c)
                                  (C_limit_const _ _)))).
  refine (Cnear_mono _ _ _ (fun h H => _)
            (Cnear_and _ _ _ (Cnear_off 0) (C_limit_away _ _ _ ne c))).
  destruct H as [n H].
  assert (nw : w0 + h <> 0).
  { intro p. cbn beta in H. rewrite p, Cmod_0 in H.
    exact (Rlt_asym _ _ (Rhalf_pos _ (Cmod_pos w0 ne)) H). }
  rewrite (Cinv_diff _ _ nw ne).
  assert (e : w0 + h - w0 = h) by cring_paths.
  rewrite e.
  transitivity (- (/ (w0 + h) * / w0) * (h * / h)).
  - rewrite (decfield_mult_inv h n). cring_paths.
  - cring_paths.
Qed.

Lemma C_derivable_pt_lim_inv `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (z l : C) (hz : f z <> 0)
  : C_derivable_pt_lim f z l
    -> C_derivable_pt_lim (fun w => / f w) z (- (l / (f z * f z))).
Proof.
  intro hf.
  refine (C_limit_value _ _ _ _ _
            (C_derivable_pt_lim_comp f (fun w => / w) z l _ hf
               (C_derivable_pt_lim_inv_id (f z) hz))).
  rewrite (decfield_inv_mult _ _ hz hz). cring_paths.
Qed.

Lemma C_derivable_pt_lim_div `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : C -> C) (z l m : C) (hz : g z <> 0)
  : C_derivable_pt_lim f z l -> C_derivable_pt_lim g z m
    -> C_derivable_pt_lim (fun w => f w / g w) z ((l * g z - f z * m) / (g z * g z)).
Proof.
  intros hf hg.
  refine (C_limit_value _ _ _ _ _
            (C_derivable_pt_lim_mult _ _ _ _ _ hf (C_derivable_pt_lim_inv g z m hz hg))).
  rewrite (decfield_inv_mult _ _ hz hz).
  pose proof (decfield_mult_inv (g z) hz) as e.
  transitivity (l * (g z * / g z) * / g z - f z * m * (/ g z * / g z)).
  - rewrite e. cring_paths.
  - cring_paths.
Qed.

(** * 2. Powers and polynomials *)

Lemma C_of_R_INR_S `{ua : Univalence} (n : nat) : C_of_R (INR (S n)) = 1 + C_of_R (INR n).
Proof.
  apply path_C; cbn.
  - reflexivity.
  - cring_paths.
Qed.

Theorem C_derivable_pt_lim_npow `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (z : C)
  : C_derivable_pt_lim (fun w => npow w (S n)) z (C_of_R (INR (S n)) * npow z n).
Proof.
  induction n as [| n IH].
  - refine (C_derivable_pt_lim_ext (fun w => w) _ _ _ _ _).
    { intro w. cbn. cring_paths. }
    refine (C_limit_value _ _ _ _ _ (C_derivable_pt_lim_id z)).
    rewrite C_of_R_INR_S. cbn. apply path_C; cbn; cring_paths.
  - refine (C_limit_value _ _ _ _ _
              (C_derivable_pt_lim_mult (fun w => w) _ _ _ _ (C_derivable_pt_lim_id z) IH)).
    rewrite (C_of_R_INR_S (S n)). cbn [npow]. cring_paths.
Qed.

(** By recursion on the coefficients: Horner's rule is built from the rules. *)
Lemma C_derivable_leval `{lem : ExcludedMiddle} `{ua : Univalence} (p : list C) (z : C)
  : {l : C & C_derivable_pt_lim (fun x => leval idmap x p) z l}.
Proof.
  induction p as [| a p [l IH]].
  - exact (0; C_derivable_pt_lim_const 0 z).
  - exact (_; C_derivable_pt_lim_plus _ _ _ _ _ (C_derivable_pt_lim_const a z)
                (C_derivable_pt_lim_mult (fun w => w) _ _ _ _ (C_derivable_pt_lim_id z) IH)).
Qed.

Section Polynomials.
  Context `{Funext}.

  Local Instance ishprop_C_derivable `{lem : ExcludedMiddle} `{ua : Univalence} (f : C -> C) (z : C)
    : IsHProp {l : C & C_derivable_pt_lim f z l}.
  Proof.
    apply hprop_allpath. intros [l hl] [m hm].
    srapply path_sigma_hprop.
    exact (C_derivable_pt_lim_unique f z l m hl hm).
  Qed.

  Theorem C_derivable_eval `{lem : ExcludedMiddle} `{ua : Univalence} (P : poly (R := C)) (z : C)
    : {l : C & C_derivable_pt_lim (eval P) z l}.
  Proof.
    revert P. srapply Quotient_ind_hprop. intro p. exact (C_derivable_leval p z).
  Qed.
End Polynomials.
