(** The conditional expectation of a vector-valued integrable random
    variable, componentwise. A vector of [L¹] classes is a function
    [Fin n -> Lp mu 1]; a function [f : X -> Rⁿ] with integrable
    components gives one, [vl1_class f]. A vector [v] is a conditional
    expectation of [u] when each component of [v] is one of the matching
    component of [u] (CondExpL1), which is to say that [v] has
    [G]-measurable components and the same vector of integrals as [u]
    over each set of [G]. Componentwise [cond_exp1] is the unique such
    vector. On functions, a [G]-measurable [g : X -> Rⁿ] with the same
    vector integrals over the sets of [G] as [f] merely exists, by the
    finite axiom of choice over the components, and any two are equal
    almost everywhere.

    Re-proved from FormalML ProbTheory/VectorConditionalExpectation
    ([vector_FiniteConditionalExpectation],
    [vector_FiniteConditionalExpectation_nth], [vector_FiniteCondexp_rv],
    [vector_FiniteCondexp_cond_exp], [vector_FiniteCondexp_id],
    [vector_FiniteCondexp_proper]; the module names no author; IBM's
    FormalML project).
    Changes: vectors are section 9's [fvec] and vectors of classes of the
    quotient [L¹], not length-indexed lists of functions; measurability
    and integrability componentwise, with no Borel σ-algebra on [Rⁿ];
    over a measure with every set of finite measure, not only a
    probability.

    Contents:
    1. Vectors of [L¹] classes
    2. The conditional expectation
    3. On functions: existence and uniqueness almost everywhere

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/VectorConditionalExpectation
    (`vector_FiniteConditionalExpectation`,
    `vector_FiniteConditionalExpectation_nth`, `vector_FiniteCondexp_rv`,
    `vector_FiniteCondexp_cond_exp`, `vector_FiniteCondexp_id`,
    `vector_FiniteCondexp_proper`, lines 1-160 and 175-275 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 739 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Projective.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal AlmostEverywhere Integrable LpIntegrable IndicatorReal LpSpace
  IntegrableSets CondExpL1Exists CondExpL1.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section CondExpVector.

  (** * 1. Vectors of [L¹] classes *)

  Definition vec_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (n : nat)
      (f : X -> fvec (R := R) n) : Type
    := forall i, IsIntegrable mu (fun x => f x i).

  Definition vl1_class `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (n : nat)
      (f : X -> fvec (R := R) n) (hf : vec_integrable mu n f) : Fin n -> Lp mu 1
    := fun i => lp_class mu 1 (Build_LpFun mu 1 (fun x => f x i)
                                 (islp_one_of_integrable mu _ (IsIntegrable0 := hf i))).

  Example vl1_class_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (n : nat)
      (f : X -> fvec (R := R) n) (hf : vec_integrable mu n f) (i : Fin n)
    : vl1_class mu n f hf i
      = lp_class mu 1 (Build_LpFun mu 1 (fun x => f x i)
                         (islp_one_of_integrable mu _ (IsIntegrable0 := hf i)))
    := idpath.

  Definition vset_int `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (n : nat)
      (A : X -> HProp) (u : Fin n -> Lp mu 1) : fvec (R := R) n
    := fun i => set_int mu A (u i).

  Example vset_int_class `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (n : nat)
      (A : X -> HProp) (f : X -> fvec (R := R) n) (hf : vec_integrable mu n f)
    (i : Fin n) : vset_int mu n A (vl1_class mu n f hf) i = integral mu (fun x => f x i * rind A x)
    := idpath.

  Definition vl1_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (G : (X -> HProp) -> Type)
      (n : nat) (u : Fin n -> Lp mu 1) : Type := forall i, l1_sub mu G (u i).

  Example vl1_sub_class `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (G : (X -> HProp) -> Type) (n : nat)
      (f : X -> fvec (R := R) n) (hf : vec_integrable mu n f)
    (mf : forall i, @IsMeasurableMap X R G _ (fun x => f x i)) : vl1_sub mu G n (vl1_class mu n f hf)
    := fun i => tr (Build_LpFun mu 1 (fun x => f x i)
                     (islp_one_of_integrable mu _ (IsIntegrable0 := hf i)); (mf i, idpath)).

  (** * 2. The conditional expectation *)

  Definition is_vcond_exp1 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (n : nat) (u v : Fin n -> Lp mu 1) : Type
    := forall i, is_cond_exp1 mu G (u i) (v i).

  Global Instance ishprop_is_vcond_exp1 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (n : nat) (u v : Fin n -> Lp mu 1) : IsHProp (is_vcond_exp1 mu G n u v).
  Proof. unfold is_vcond_exp1. exact _. Qed.

  Theorem is_vcond_exp1_iff `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (n : nat) (u v : Fin n -> Lp mu 1)
    : is_vcond_exp1 mu G n u v <-> (vl1_sub mu G n) v * forall A, G A -> (vset_int mu n) A v = (vset_int mu n) A u.
  Proof.
    split.
    - intros h. exact (fun i => fst (h i), fun A gA => path_forall _ _ (fun i => snd (h i) A gA)).
    - intros [s p] i. exact (s i, fun A gA => apD10 (p A gA) i).
  Qed.

  Definition vcond_exp1 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {X : Type} `{H : Measurable X}
      `{IsSigmaAlgebra0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
      `{IsMeasure0 : !IsMeasure mu} (hfin : forall U, mu U <> infty) (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U) (n : nat)
      (u : Fin n -> Lp mu 1) : Fin n -> Lp mu 1
    := fun i => cond_exp1 mu hfin G sG sub (u i).

  Example vcond_exp1_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {X : Type} `{H : Measurable X}
      `{IsSigmaAlgebra0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
      `{IsMeasure0 : !IsMeasure mu} (hfin : forall U, mu U <> infty) (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U) (n : nat)
      (u : Fin n -> Lp mu 1) (i : Fin n)
    : vcond_exp1 mu hfin G sG sub n u i = cond_exp1 mu hfin G sG sub (u i) := idpath.

  Theorem vcond_exp1_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {X : Type} `{H : Measurable X}
      `{IsSigmaAlgebra0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
      `{IsMeasure0 : !IsMeasure mu} (hfin : forall U, mu U <> infty) (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U) (n : nat)
      (u : Fin n -> Lp mu 1) : is_vcond_exp1 mu G n u (vcond_exp1 mu hfin G sG sub n u).
  Proof. exact (fun i => cond_exp1_spec mu hfin G sG sub (u i)). Qed.

  Theorem is_vcond_exp1_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U) (n : nat)
      (u v w : Fin n -> Lp mu 1) (hv : is_vcond_exp1 mu G n u v)
    (hw : is_vcond_exp1 mu G n u w) : v = w.
  Proof.
    apply path_forall. intros i. exact (is_cond_exp1_unique mu G sG sub (u i) _ _ (hv i) (hw i)).
  Qed.

  Theorem vcond_exp1_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {X : Type} `{H : Measurable X}
      `{IsSigmaAlgebra0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
      `{IsMeasure0 : !IsMeasure mu} (hfin : forall U, mu U <> infty) (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U) (n : nat)
      (u v : Fin n -> Lp mu 1) (h : is_vcond_exp1 mu G n u v) : vcond_exp1 mu hfin G sG sub n u = v.
  Proof. exact (is_vcond_exp1_unique mu G sG sub n u _ v (vcond_exp1_spec mu hfin G sG sub n u) h). Qed.

  Theorem vcond_exp1_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {X : Type} `{H : Measurable X}
      `{IsSigmaAlgebra0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
      `{IsMeasure0 : !IsMeasure mu} (hfin : forall U, mu U <> infty) (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U) (n : nat)
      (u : Fin n -> Lp mu 1) (A : X -> HProp) (gA : G A)
    : vset_int mu n A (vcond_exp1 mu hfin G sG sub n u) = (vset_int mu n) A u.
  Proof. exact (snd (fst (is_vcond_exp1_iff mu G n u _) (vcond_exp1_spec mu hfin G sG sub n u)) A gA). Qed.

  Theorem vcond_exp1_of_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {X : Type} `{H : Measurable X}
      `{IsSigmaAlgebra0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
      `{IsMeasure0 : !IsMeasure mu} (hfin : forall U, mu U <> infty) (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U) (n : nat)
      (u : Fin n -> Lp mu 1) (h : vl1_sub mu G n u) : vcond_exp1 mu hfin G sG sub n u = u.
  Proof. apply path_forall. intros i. exact (cond_exp1_of_sub mu hfin G sG sub (u i) (h i)). Qed.

  (** * 3. On functions: existence and uniqueness almost everywhere *)

  Definition vset_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (n : nat)
      (A : X -> HProp) (f : X -> fvec (R := R) n) : fvec (R := R) n
    := fun i => integral mu (fun x => f x i * rind A x).

  Example vset_integral_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (n : nat)
      (A : X -> HProp) (f : X -> fvec (R := R) n) (i : Fin n)
    : vset_integral mu n A f i = integral mu (fun x => f x i * rind A x) := idpath.

  Definition is_vcond_exp `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (G : (X -> HProp) -> Type)
      (n : nat) (f g : X -> fvec (R := R) n) : Type
    := vec_integrable mu n g * (forall i, @IsMeasurableMap X R G _ (fun x => g x i))
       * forall A, G A -> (vset_integral mu n) A g = (vset_integral mu n) A f.

  Theorem is_vcond_exp_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {X : Type} `{H : Measurable X}
      `{IsSigmaAlgebra0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
      `{IsMeasure0 : !IsMeasure mu} (hfin : forall U, mu U <> infty) (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U) (n : nat)
      (f : X -> fvec (R := R) n) (hf : vec_integrable mu n f)
    : merely {g : X -> fvec (R := R) n & (is_vcond_exp mu G n) f g}.
  Proof.
    pose proof (finite_choice _ (fun i => tt) (fun i => cond_exp_l1_exists mu hfin G sG sub (fun x => f x i)
                                            (IsIntegrable0 := hf i))) as c.
    strip_truncations. refine (tr (fun x i => (c i).1 x; _)).
    refine ((fun i => fst (snd (c i).2), fun i => fst (c i).2), _).
    intros A gA. apply path_forall. intros i. exact (snd (snd (c i).2) A gA).
  Qed.

  Theorem is_vcond_exp_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U) (n : nat)
      (f g h : X -> fvec (R := R) n) (hg : is_vcond_exp mu G n f g)
    (hh : is_vcond_exp mu G n f h) : ae_eq mu g h.
  Proof.
    destruct hg as [[ig mg] pg], hh as [[ih mh] ph].
    refine (ae_mono mu _ _ (fun x q => path_forall _ _ q) (ae_forall_fin mu n _ _)). intros i.
    pose proof (ig i). pose proof (ih i).
    exact (ae_eq_of_sets mu G sG sub (fun x => g x i) (fun x => h x i) (mg i) (mh i)
             (fun A gA => apD10 (pg A gA) i @ (apD10 (ph A gA) i)^)).
  Qed.

  Theorem vcond_exp1_rep `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {X : Type} `{H : Measurable X}
      `{IsSigmaAlgebra0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
      `{IsMeasure0 : !IsMeasure mu} (hfin : forall U, mu U <> infty) (G : (X -> HProp) -> Type)
      (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U) (n : nat)
      (f g : X -> fvec (R := R) n) (hf : vec_integrable mu n f) (h : is_vcond_exp mu G n f g)
    : vcond_exp1 mu hfin G sG sub n (vl1_class mu n f hf) = (vl1_class mu n) g (fst (fst h)).
  Proof.
    apply (vcond_exp1_unique mu hfin G sG sub n). intros i. split.
    - exact (tr (Build_LpFun mu 1 (fun x => g x i)
                   (islp_one_of_integrable mu _ (IsIntegrable0 := fst (fst h) i)); (snd (fst h) i, idpath))).
    - intros A gA. exact (apD10 (snd h A gA) i).
  Qed.

End CondExpVector.
