(** The complex exponential [Cexp z = Σ zᵏ / k!], which converges
    absolutely for every [z] by Abel's lemma against the real
    exponential series. On the reals it is the real series [exps], so
    [Cexp 0 = 1]. Since the powers of [Ci] run through [1, i, -1, -i],
    whose parts are the signs [cos_sign] and [sin_sign] of the series
    of [cos] and [sin], Euler's formula
    [Cexp (Ci t) = cos t + Ci sin t] holds termwise in the parts, with
    no excluded middle. With [cos π = -1] and [sin π = 0] from Tan,
    under excluded middle as there, [Cexp (Ci π) = -1].

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First
    Course in Complex Analysis, edition 1.6 (2025), Definition 3.4.1
    (p. 47), [exp (x + iy) = eˣ (cos y + i sin y)], which its footnote
    remarks could be the power series instead; here the series is the
    definition and the formula on the imaginary axis is the theorem.

    Contents:
    1. The series
    2. On the reals
    3. Euler's formula
    4. [exp (i π) = -1]

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power CRingTactic.
From Quince.Reals Require Import Axioms Order Inequalities Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Series Radius ExpSeries TrigSeries Pi Tan
  Complex ComplexModulus ComplexSeries ComplexPowerSeries.
Local Open Scope hierarchy_scope.

(** * 1. The series *)

Definition Cexp_coef `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) : C := C_of_R (exp_coef k).

Definition Cexp_term `{lem : ExcludedMiddle} `{ua : Univalence}
  (z : C) (k : nat) : C := C_ps_term Cexp_coef z k.

Lemma Cexp_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
  (r : R) (r0 : 0 < r) : ps_bounded (fun k => Cmod (Cexp_coef k)) r.
Proof.
  refine (Trunc_functor (-1) _ (exp_bounded r r0)). intros [M hM]. exists M. intro n.
  unfold Cexp_coef. rewrite Cmod_C_of_R, Rabs_Rabsolu. exact (hM n).
Qed.

Lemma Cexp_abs `{lem : ExcludedMiddle} `{ua : Univalence}
  (z : C) : {s : R & infinite_sum (fun k => Cmod (Cexp_term z k)) s}.
Proof.
  pose proof (Cmod_nonneg z).
  refine (C_abel_abs Cexp_coef (Cmod z + 1) z (Cexp_bounded _ _) _); linarith.
Qed.

Definition Cexp_spec `{lem : ExcludedMiddle} `{ua : Univalence}
  (z : C) : {l : C & C_infinite_sum (Cexp_term z) l}
  := C_sum_cv_abs _ _ (Cexp_abs z).2.

Definition Cexp `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) : C := (Cexp_spec z).1.

Definition Cexp_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  (z : C) : C_infinite_sum (Cexp_term z) (Cexp z) := (Cexp_spec z).2.

Lemma Cexp_unique `{lem : ExcludedMiddle} `{ua : Univalence}
  (z l : C) (h : C_infinite_sum (Cexp_term z) l) : Cexp z = l.
Proof. exact (C_infinite_sum_unique _ _ _ (Cexp_sum z) h). Qed.

(** * 2. On the reals *)

Lemma npow_C_of_R `{ua : Univalence} (x : R) (n : nat) : npow (C_of_R x) n = C_of_R (pow x n).
Proof. symmetry. exact (npow_map C_of_R C_of_R_mult idpath x n). Qed.

Theorem Cexp_C_of_R `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : Cexp (C_of_R x) = C_of_R (exps x).
Proof.
  apply Cexp_unique, C_infinite_sum_of_parts.
  - refine (infinite_sum_ext _ _ _ _ (exps_sum x)). intro k.
    unfold Cexp_term, C_ps_term, Cexp_coef. rewrite npow_C_of_R. cbn.
    unfold exp_term. cring_paths.
  - refine (infinite_sum_ext _ _ _ _ infinite_sum_zero). intro k.
    unfold Cexp_term, C_ps_term, Cexp_coef. rewrite npow_C_of_R. cbn. cring_paths.
Qed.

Example Cexp_0 `{lem : ExcludedMiddle} `{ua : Univalence} : Cexp 0 = 1.
Proof. exact (Cexp_C_of_R 0 @ ap C_of_R exps_0). Qed.

(** * 3. Euler's formula *)

(** [Ciᵏ] has parts [cos_sign k] and [sin_sign k]. *)
Lemma npow_Ci `{ua : Univalence} (k : nat) : npow Ci k = Build_C (cos_sign k) (sin_sign k).
Proof.
  induction k as [| k IH]; [reflexivity |].
  change (npow Ci (S k)) with (Ci * npow Ci k). rewrite IH.
  apply path_C; [refine (_ @ (cos_sign_S k)^) | refine (_ @ (sin_sign_S k)^)]; cbn; cring_paths.
Qed.

Local Instance C_mult_commonoid `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsCommutativeMonoid (A := C) mult one
  := iscommutativemonoid_mult_iscommutativering.

Theorem Cexp_Ci `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) : Cexp (Ci * C_of_R t) = Build_C (cos t) (sin t).
Proof.
  apply Cexp_unique, C_infinite_sum_of_parts.
  - refine (infinite_sum_ext _ _ _ _ (cos_sum t)). intro k.
    unfold Cexp_term, C_ps_term, Cexp_coef.
    rewrite npow_mult_distrib, npow_Ci, npow_C_of_R. cbn. unfold cos_coef. cring_paths.
  - refine (infinite_sum_ext _ _ _ _ (sin_sum t)). intro k.
    unfold Cexp_term, C_ps_term, Cexp_coef.
    rewrite npow_mult_distrib, npow_Ci, npow_C_of_R. cbn. unfold sin_coef. cring_paths.
Qed.

(** * 4. [exp (i π) = -1] *)

Section EulerIdentity.

  Theorem Cexp_Ci_pi `{lem : ExcludedMiddle} `{ua : Univalence} : Cexp (Ci * C_of_R pi) = - (1 : C).
  Proof. rewrite Cexp_Ci, cos_pi, sin_pi. apply path_C; cbn; cring_paths. Qed.

End EulerIdentity.
