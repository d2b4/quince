(** Finite sums of multiples of a top form, in one chart: the multiple by a function, with
    its support and its reading; and [chart_integral_sum], the integral of a sum of multiples as the sum of their
    integrals, Michor's step exchanging [∫] and [Σ_β].

    Original, over [Differential/ChartIntegral]. Michor, *Topics in Differential Geometry*
    (2008), author's PDF, 10.3 (p. 125).

    Contents:
    1. Multiples of a form

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Projective List CRingTactic.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space.
From Quince.Measure Require Import Borel MeasurableReal IndicatorReal Integrable
  IntegralLinear VecSigma LebesgueVec.
From Quince.Differential Require Import Chart Atlas ManifoldForm SmoothForm
  LabelSum ChartIntegral CompactIntegrable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Multiples of a form *)

Section ChartSum.

  Context `{HasTrChoice 0 nat} {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp).

  Local Notation mult := (mform_mult psi Vc).
  Local Notation top := (chart_top Uc phi psi Vc).
  Local Notation cint := (chart_integral Uc phi psi Vc).

  (** * 2. Multiples of a form *)

  Lemma issupportedin_mult_l `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (f : M -> R) (a : manifold_form psi Vc k) (K : M -> HProp)
    (h : IsSupportedIn psi Vc a K) : IsSupportedIn psi Vc (mult f a) K.
  Proof.
    intros p np v. change (f p * a p v = 0). rewrite (h p np v). cring_paths.
  Qed.

  Lemma issupportedin_mult_r `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (f : M -> R) (a : manifold_form psi Vc k) (K : M -> HProp)
    (h : forall z, ~ K z -> f z = 0) : IsSupportedIn psi Vc (mult f a) K.
  Proof.
    intros p np v. change (f p * a p v = 0). rewrite (h p np). cring_paths.
  Qed.

  Lemma mform_mult_comm `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (f g : M -> R) (a : manifold_form psi Vc k)
    : mult f (mult g a) = mult g (mult f a).
  Proof.
    apply path_forall; intro p. apply path_forall; intro v.
    change (f p * (g p * a p v) = g p * (f p * a p v)). cring_paths.
  Qed.

  Lemma top_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : M -> R) (a : manifold_form psi Vc n) (i : I) (y : fvec (R := R) n)
    (hy : Vc i y) : top (mult f a) i y = f (psi i y) * top a i y.
  Proof. exact (chart_form_mult Uc phi psi Vc f a i y hy _). Qed.

  (** The integrand of [g] and [h] added, in a chart. *)
  Lemma integrand_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f g : M -> R) (a : manifold_form psi Vc n) (i : I) (y : fvec (R := R) n)
    : rind (Vc i) y * top (mult (fun p => f p + g p) a) i y
      = rind (Vc i) y * top (mult f a) i y + rind (Vc i) y * top (mult g a) i y.
  Proof.
    destruct (LEM (Vc i y) _) as [hy | ny].
    - rewrite !(top_mult _ a i y hy). cring_paths.
    - rewrite (rind_out (Vc i) y ny). cring_paths.
  Qed.

  Lemma integrand_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (a : manifold_form psi Vc n) (i : I) (y : fvec (R := R) n)
    : rind (Vc i) y * top (mult (fun _ => 0) a) i y = 0.
  Proof.
    destruct (LEM (Vc i y) _) as [hy | ny].
    - rewrite (top_mult _ a i y hy). cring_paths.
    - rewrite (rind_out (Vc i) y ny). cring_paths.
  Qed.

  (** In one chart, the integral of a sum of multiples is the sum of their integrals. *)
  Lemma chart_integral_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      {J : Type} (s : J -> M -> R) (a : manifold_form psi Vc n) (i : I)
    (l : list J)
    (hi : forall j, InList j l
          -> IsIntegrable (lebesgue_vec n) (fun y => rind (Vc i) y * top (mult (s j) a) i y))
    : IsIntegrable (lebesgue_vec n)
        (fun y => rind (Vc i) y * top (mult (fun p => list_sum (list_map (fun j => s j p) l)) a) i y)
      * (cint (mult (fun p => list_sum (list_map (fun j => s j p) l)) a) i
         = list_sum (list_map (fun j => cint (mult (s j) a) i) l)).
  Proof.
    induction l as [| j l IH].
    - assert (e : (fun y => rind (Vc i) y * top (mult (fun _ => 0) a) i y) = fun _ => 0)
        by exact (path_forall _ _ (integrand_zero a i)).
      split.
      + change (IsIntegrable (lebesgue_vec n)
                  (fun y => rind (Vc i) y * top (mult (fun _ => 0) a) i y)).
        rewrite e. exact (integrable_zero _).
      + change (integral (lebesgue_vec n)
                  (fun y => rind (Vc i) y * top (mult (fun _ => 0) a) i y) = 0).
        rewrite e. exact (integral_zero _).
    - destruct (IH (fun b ib => hi b (inr ib))) as [il el].
      pose proof (hi j (inl idpath)) as ij.
      assert (e : (fun y => rind (Vc i) y
                     * top (mult (fun p => s j p + list_sum (list_map (fun b => s b p) l)) a) i y)
                  = fun y => rind (Vc i) y * top (mult (s j) a) i y
                     + rind (Vc i) y * top (mult (fun p => list_sum (list_map (fun b => s b p) l)) a) i y)
        by exact (path_forall _ _ (integrand_plus _ _ a i)).
      split.
      + change (IsIntegrable (lebesgue_vec n) (fun y => rind (Vc i) y
                     * top (mult (fun p => s j p + list_sum (list_map (fun b => s b p) l)) a) i y)).
        rewrite e. exact (integrable_plus _ _ _).
      + change (integral (lebesgue_vec n) (fun y => rind (Vc i) y
                     * top (mult (fun p => s j p + list_sum (list_map (fun b => s b p) l)) a) i y)
                = cint (mult (s j) a) i + list_sum (list_map (fun b => cint (mult (s b) a) i) l)).
        rewrite e, <- el. exact (integral_plus _ _ _).
  Qed.


End ChartSum.
