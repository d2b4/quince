(** The laws of the vector conditional expectation (CondExpVector). The
    conditional expectation on [L¹] is a homomorphism of [R]-modules, so
    it commutes with every finite linear combination with constant
    coefficients: for a constant matrix [A], conditioning [A u] is [A]
    applied to the conditioned vector, on vectors of classes and on
    functions [x ↦ A f(x)]. Componentwise it is linear, keeps
    non-negativity and so is monotone, keeps the vector of integrals,
    fixes constant vectors, satisfies the tower law and does not
    increase the [L¹] norm of any component.

    Re-proved from FormalML ProbTheory/VectorConditionalExpectation
    ([vector_FiniteCondexp_nneg], [vector_FiniteCondexp_const],
    [vector_FiniteCondexp_Expectation], [vector_FiniteCondexp_ale],
    [vector_FiniteCondexp_scale], [vector_FiniteCondexp_opp],
    [vector_FiniteCondexp_plus], [vector_FiniteCondexp_minus],
    [vector_FiniteCondexp_tower]; the module names no author; IBM's
    FormalML project).
    Changes: on vectors of classes of the quotient [L¹]; the commutation
    with constant matrices is new, from the universal property of
    section 9's free module; the factor-out and Jensen laws are not
    ported, as the [L¹] laws they rest on are not yet proved.

    Contents:
    1. A module homomorphism, and constant matrices
    2. Linearity
    3. Non-negativity, monotonicity, the integral and the norm
    4. Constants and the tower law

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/VectorConditionalExpectation
    (`vector_FiniteCondexp_nneg`, `vector_FiniteCondexp_const`,
    `vector_FiniteCondexp_Expectation`, `vector_FiniteCondexp_ale`,
    `vector_FiniteCondexp_scale`, `vector_FiniteCondexp_opp`,
    `vector_FiniteCondexp_plus`, `vector_FiniteCondexp_minus`,
    `vector_FiniteCondexp_tower`, lines 160-390 and 634-739 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 739 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders
  HPropLattice Subsets Projective.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Algebra Require Import Module ModuleHom FreeModule FreeModuleRec Matrix MatrixRing.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal AlmostEverywhere Integrable LpIntegrable IndicatorReal LpSpace LpModule
  CondExpSets CondExpL1 CondExpL1Laws CondExpVector.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section CondExpVectorLaws.

  Context `{HasTrChoice 0 nat} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) (hfin : forall U, mu U <> infty) (G : (X -> HProp) -> Type)
    (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U).

  #[local] Instance zero_l1 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} : Zero (Lp mu 1) := zero_lp mu 1.
  #[local] Instance neg_l1 `{lem : ExcludedMiddle} `{ua : Univalence}
      : Neg (Lp mu 1) := neg_lp mu 1.
  #[local] Instance scalar_l1 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} : Scalar R (Lp mu 1) := scalar_lp mu 1.
  #[local] Instance plus_l1 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} : Plus (Lp mu 1) := plus_lp mu 1 (Rle_refl 1).
  #[local] Instance isleftmodule_l1 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} : IsLeftModule R (Lp mu 1) := isleftmodule_lp mu 1 (Rle_refl 1).

  Local Notation E := (cond_exp1 mu hfin G sG sub).
  Local Notation VE := (vcond_exp1 mu hfin G sG sub _).

  (** * 1. A module homomorphism, and constant matrices *)

  Global Instance ismodulehom_cond_exp1 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} : IsModuleHom (R := R) E.
  Proof.
    constructor.
    - exact (cond_exp1_plus mu hfin G sG sub).
    - exact (cond_exp1_scal mu hfin G sG sub).
  Qed.

  Definition lvec_apply `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {m n : nat} (A : matrix (R := R) m n) (u : Fin n -> Lp mu 1)
    : Fin m -> Lp mu 1
    := fun i => fvec_rec n u (A i).

  Example lvec_apply_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      {m n : nat} (A : matrix (R := R) m n) (u : Fin n -> Lp mu 1) (i : Fin m)
    : lvec_apply A u i = fvec_rec n u (A i) := idpath.

  Theorem cond_exp1_fvec_rec `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {n : nat} (u : Fin n -> Lp mu 1) (c : fvec (R := R) n)
    : E (fvec_rec n u c) = fvec_rec n (fun j => E (u j)) c.
  Proof.
    refine (fvec_rec_unique n (fun j => E (u j)) (E o fvec_rec n u) _ c). intros j.
    exact (ap E (fvec_rec_basis n u j)).
  Qed.

  Theorem vcond_exp1_matrix `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {m n : nat} (A : matrix (R := R) m n) (u : Fin n -> Lp mu 1)
    : VE (lvec_apply A u) = lvec_apply A (VE u).
  Proof. apply path_forall. intros i. exact (cond_exp1_fvec_rec u (A i)). Qed.

  Global Instance integrable_fvec_rec `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {n : nat} (f : X -> fvec (R := R) n)
    (hf : vec_integrable mu n f) (c : fvec (R := R) n)
    : IsIntegrable mu (fun x => fvec_rec n (f x) c).
  Proof.
    induction n as [| n IH].
    - exact (integrable_zero mu).
    - change (IsIntegrable mu (fun x => fvec_rec n (fun j => f x (inl j)) (fun j => c (inl j))
                                       + c (inr tt) * f x (inr tt))).
      pose proof (IH (fun x j => f x (inl j)) (fun j => hf (inl j)) (fun j => c (inl j))).
      pose proof (hf (inr tt)). exact _.
  Defined. (* data: an instance whose fields are computed with *)

  Theorem vl1_class_fvec_rec `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      {n : nat} (f : X -> fvec (R := R) n) (hf : vec_integrable mu n f)
    (c : fvec (R := R) n)
    : lp_class mu 1 (Build_LpFun mu 1 (fun x => fvec_rec n (f x) c)
                       (islp_one_of_integrable mu _ (IsIntegrable0 := integrable_fvec_rec f hf c)))
      = fvec_rec n (vl1_class mu n f hf) c.
  Proof.
    induction n as [| n IH].
    - apply (lp_class_eq mu 1). exact (ae_of_all mu _ (fun x => idpath)).
    - pose proof (IH (fun x j => f x (inl j)) (fun j => hf (inl j)) (fun j => c (inl j))) as e.
      refine (_ @ ap (fun w => w + scalar (c (inr tt)) (vl1_class mu (S n) f hf (inr tt))) e).
      apply (lp_class_eq mu 1). exact (ae_of_all mu _ (fun x => idpath)).
  Qed.

  Definition vec_integrable_matrix `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {m n : nat} (A : matrix (R := R) m n) (f : X -> fvec (R := R) n)
    (hf : vec_integrable mu n f) : vec_integrable mu m (fun x => matrix_apply A (f x))
    := fun i => integrable_fvec_rec f hf (A i).

  Example vec_integrable_matrix_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {m n : nat} (A : matrix (R := R) m n)
    (f : X -> fvec (R := R) n) (hf : vec_integrable mu n f) (i : Fin m)
    : vec_integrable_matrix A f hf i = integrable_fvec_rec f hf (A i) := idpath.

  Theorem vl1_class_matrix `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {m n : nat} (A : matrix (R := R) m n) (f : X -> fvec (R := R) n)
    (hf : vec_integrable mu n f)
    : vl1_class mu m (fun x => matrix_apply A (f x)) (vec_integrable_matrix A f hf)
      = lvec_apply A (vl1_class mu n f hf).
  Proof. apply path_forall. intros i. exact (vl1_class_fvec_rec f hf (A i)). Qed.

  Theorem vcond_exp1_matrix_fun `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {m n : nat} (A : matrix (R := R) m n) (f : X -> fvec (R := R) n)
    (hf : vec_integrable mu n f)
    : VE (vl1_class mu m (fun x => matrix_apply A (f x)) (vec_integrable_matrix A f hf))
      = lvec_apply A (VE (vl1_class mu n f hf)).
  Proof. rewrite vl1_class_matrix. exact (vcond_exp1_matrix A _). Qed.

  (** * 2. Linearity *)

  Theorem vcond_exp1_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {n : nat} (u v : Fin n -> Lp mu 1)
    : VE (fun i => u i + v i) = fun i => VE u i + VE v i.
  Proof. apply path_forall. intros i. exact (cond_exp1_plus mu hfin G sG sub (u i) (v i)). Qed.

  Theorem vcond_exp1_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {n : nat} (c : R) (u : Fin n -> Lp mu 1)
    : VE (fun i => scalar c (u i)) = fun i => scalar c (VE u i).
  Proof. apply path_forall. intros i. exact (cond_exp1_scal mu hfin G sG sub c (u i)). Qed.

  Theorem vcond_exp1_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {n : nat} (u : Fin n -> Lp mu 1)
    : VE (fun i => - u i) = fun i => - VE u i.
  Proof. apply path_forall. intros i. exact (cond_exp1_neg mu hfin G sG sub (u i)). Qed.

  Theorem vcond_exp1_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {n : nat} (u v : Fin n -> Lp mu 1)
    : VE (fun i => u i + - v i) = fun i => VE u i + - VE v i.
  Proof.
    apply path_forall. intros i. change (E (u i + - v i) = E (u i) + - E (v i)).
    rewrite (cond_exp1_plus mu hfin G sG sub).
    exact (ap (fun w => E (u i) + w) (cond_exp1_neg mu hfin G sG sub (v i))).
  Qed.

  (** * 3. Non-negativity, monotonicity, the integral and the norm *)

  Definition vl1_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (u : Fin n -> Lp mu 1) : Type := forall i, l1_nonneg mu (u i).

  Example vl1_nonneg_class `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      {n : nat} (f : X -> fvec (R := R) n) (hf : vec_integrable mu n f)
    (h : forall x i, 0 ≤ f x i) : vl1_nonneg (vl1_class mu n f hf)
    := fun i => l1_nonneg_class mu (Build_LpFun mu 1 (fun x => f x i)
                                     (islp_one_of_integrable mu _ (IsIntegrable0 := hf i)))
                  (fun x => h x i).

  Theorem vcond_exp1_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      {n : nat} (u : Fin n -> Lp mu 1) (h : vl1_nonneg u) : vl1_nonneg (VE u).
  Proof. intros i. exact (cond_exp1_nonneg mu hfin G sG sub (u i) (h i)). Qed.

  Theorem vcond_exp1_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      {n : nat} (u v : Fin n -> Lp mu 1) (h : vl1_nonneg (fun i => v i + - u i))
    : vl1_nonneg (fun i => VE v i + - VE u i).
  Proof. intros i. exact (cond_exp1_mono mu hfin G sG sub (u i) (v i) (h i)). Qed.

  Theorem vcond_exp1_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {n : nat} (u : Fin n -> Lp mu 1)
    : vset_int mu n ⊤ (VE u) = vset_int mu n ⊤ u.
  Proof. exact (vcond_exp1_sets mu hfin G sG sub n u ⊤ (@measurable_top X G sG)). Qed.

  Theorem vcond_exp1_integral_fun `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {n : nat} (f g : X -> fvec (R := R) n)
    (hf : vec_integrable mu n f) (h : is_vcond_exp mu G n f g) (i : Fin n)
    : integral mu (fun x => g x i) = integral mu (fun x => f x i).
  Proof.
    pose proof (fst (fst h) i). pose proof (hf i).
    exact (cond_exp1_integral mu hfin G sG sub (Build_LpFun mu 1 (fun x => f x i) _)
             (Build_LpFun mu 1 (fun x => g x i) _) (apD10 (vcond_exp1_rep mu hfin G sG sub n f g hf h)^ i)).
  Qed.

  Theorem vcond_exp1_norm_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {n : nat} (u : Fin n -> Lp mu 1) (i : Fin n)
    : lp_qnorm mu 1 (VE u i) ≤ lp_qnorm mu 1 (u i).
  Proof. exact (cond_exp1_norm_le mu hfin G sG sub (u i)). Qed.

  (** * 4. Constants and the tower law *)

  Definition vec_integrable_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {n : nat} (c : fvec (R := R) n)
    : vec_integrable mu n (fun _ => c)
    := fun i => integrable_l2 mu hfin (fun _ => c i) (IsLp0 := islp_const mu hfin (c i)).

  Example vec_integrable_const_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {n : nat} (c : fvec (R := R) n) (i : Fin n)
    : vec_integrable_const c i = integrable_l2 mu hfin (fun _ => c i) (IsLp0 := islp_const mu hfin (c i)) := idpath.

  Theorem vcond_exp1_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {n : nat} (c : fvec (R := R) n)
    : VE (vl1_class mu n (fun _ => c) (vec_integrable_const c))
      = vl1_class mu n (fun _ => c) (vec_integrable_const c).
  Proof.
    apply vcond_exp1_of_sub.
    exact (vl1_sub_class mu G n _ _ (fun i => measurable_real_const (H := G) (c i))).
  Qed.

  Context (K : (X -> HProp) -> Type) (sK : @IsSigmaAlgebra X K) (subK : forall U, K U -> is_measurable U)
    (KG : forall U, K U -> G U).

  Theorem vcond_exp1_tower `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {n : nat} (u : Fin n -> Lp mu 1)
    : vcond_exp1 mu hfin K sK subK n (VE u) = vcond_exp1 mu hfin K sK subK n u.
  Proof.
    apply path_forall. intros i. exact (cond_exp1_tower mu hfin G sG sub K sK subK KG (u i)).
  Qed.

  Theorem vcond_exp1_tower_inner `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} {n : nat} (u : Fin n -> Lp mu 1)
    : VE (vcond_exp1 mu hfin K sK subK n u) = vcond_exp1 mu hfin K sK subK n u.
  Proof.
    apply path_forall. intros i. exact (cond_exp1_tower_inner mu hfin G sG sub K sK subK KG (u i)).
  Qed.

End CondExpVectorLaws.
