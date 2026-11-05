(** Finite sums of multiples of a top form, in one chart. Two helpers over lists,
    [sum_list_ext_in] and [sum_list_swap]; the multiple by a function, with its support and
    its reading; and [chart_integral_sum], the integral of a sum of multiples as the sum of their
    integrals, Michor's step exchanging [∫] and [Σ_β].

    Original, over [Differential/ChartIntegral]. Michor, *Topics in Differential Geometry*
    (2008), author's PDF, 10.3 (p. 125).

    Contents:
    1. Sums over a list
    2. Multiples of a form

    Layer: Differential.
    Dependencies: Chart, Atlas, ManifoldForm, SmoothForm, Orientation, BumpCover, Partition,
    LabelSum, ChartIntegral, CompactIntegrable, FormChart; Measure SigmaAlgebra, Borel,
    MeasurableReal, IndicatorReal, Integrable, IntegralLinear, VecSigma, LebesgueVec; Topology
    Space, FilterLimit, Compact, Interior; Algebra FreeModule; Reals Axioms, Derived, Ring, Order;
    Hierarchy FinSets, Operations, Notations, Subsets, Projective, RangeSum, List; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Universes.TruncType, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Projective RangeSum List.
From Quince.Reals Require Import Axioms Derived Ring Order.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space FilterLimit Compact Interior.
From Quince.Measure Require Import SigmaAlgebra Borel MeasurableReal IndicatorReal Integrable
  IntegralLinear VecSigma LebesgueVec.
From Quince.Differential Require Import Chart Atlas ManifoldForm FormChart SmoothForm Orientation
  BumpCover Partition LabelSum ChartIntegral CompactIntegrable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Sums over a list *)

Lemma sum_list_ext_in {J : Type} (c d : J -> R) (l : list J)
  (h : forall j, InList j l -> c j = d j) : sum_list c l = sum_list d l.
Proof.
  induction l as [| j l IH].
  - reflexivity.
  - change (c j + sum_list c l = d j + sum_list d l).
    rewrite (h j (inl idpath)), (IH (fun a ia => h a (inr ia))). reflexivity.
Qed.

Lemma sum_list_swap {J K : Type} (c : J -> K -> R) (l : list J) (m : list K)
  : sum_list (fun j => sum_list (c j) m) l = sum_list (fun k => sum_list (fun j => c j k) l) m.
Proof.
  induction l as [| j l IH].
  - exact (sum_list_zero m)^.
  - change (sum_list (c j) m + sum_list (fun j => sum_list (c j) m) l
            = sum_list (fun k => c j k + sum_list (fun j => c j k) l) m).
    rewrite IH. exact (sum_list_plus _ _ m)^.
Qed.

Section ChartSum.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {M : Type} `{Open M} {n : nat}
    {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
    (psi : I -> fvec (R := R) n -> M) (Vc : I -> fvec (R := R) n -> HProp)
    `{A : !IsSmoothAtlas Uc phi psi Vc}.

  Local Notation mult := (mform_mult psi Vc).
  Local Notation top := (chart_top Uc phi psi Vc).
  Local Notation cint := (chart_integral Uc phi psi Vc).

  (** * 2. Multiples of a form *)

  Lemma issupportedin_mult_l {k : nat} (f : M -> R) (a : manifold_form psi Vc k) (K : M -> HProp)
    (h : IsSupportedIn psi Vc a K) : IsSupportedIn psi Vc (mult f a) K.
  Proof.
    intros p np v. change (f p * a p v = 0). rewrite (h p np v). ring_paths.
  Qed.

  Lemma issupportedin_mult_r {k : nat} (f : M -> R) (a : manifold_form psi Vc k) (K : M -> HProp)
    (h : forall z, ~ K z -> f z = 0) : IsSupportedIn psi Vc (mult f a) K.
  Proof.
    intros p np v. change (f p * a p v = 0). rewrite (h p np). ring_paths.
  Qed.

  Lemma mform_mult_comm {k : nat} (f g : M -> R) (a : manifold_form psi Vc k)
    : mult f (mult g a) = mult g (mult f a).
  Proof.
    apply path_forall; intro p. apply path_forall; intro v.
    change (f p * (g p * a p v) = g p * (f p * a p v)). ring_paths.
  Qed.

  Lemma top_mult (f : M -> R) (a : manifold_form psi Vc n) (i : I) (y : fvec (R := R) n)
    (hy : Vc i y) : top (mult f a) i y = f (psi i y) * top a i y.
  Proof. exact (chart_form_mult Uc phi psi Vc f a i y hy _). Qed.

  (** The integrand of [g] and [h] added, in a chart. *)
  Lemma integrand_plus (f g : M -> R) (a : manifold_form psi Vc n) (i : I) (y : fvec (R := R) n)
    : rind (Vc i) y * top (mult (fun p => f p + g p) a) i y
      = rind (Vc i) y * top (mult f a) i y + rind (Vc i) y * top (mult g a) i y.
  Proof.
    destruct (LEM (Vc i y) _) as [hy | ny].
    - rewrite !(top_mult _ a i y hy). ring_paths.
    - rewrite (rind_out (Vc i) y ny). ring_paths.
  Qed.

  Lemma integrand_zero (a : manifold_form psi Vc n) (i : I) (y : fvec (R := R) n)
    : rind (Vc i) y * top (mult (fun _ => 0) a) i y = 0.
  Proof.
    destruct (LEM (Vc i y) _) as [hy | ny].
    - rewrite (top_mult _ a i y hy). ring_paths.
    - rewrite (rind_out (Vc i) y ny). ring_paths.
  Qed.

  (** In one chart, the integral of a sum of multiples is the sum of their integrals. *)
  Lemma chart_integral_sum {J : Type} (s : J -> M -> R) (a : manifold_form psi Vc n) (i : I)
    (l : list J)
    (hi : forall j, InList j l
          -> IsIntegrable (lebesgue_vec n) (fun y => rind (Vc i) y * top (mult (s j) a) i y))
    : IsIntegrable (lebesgue_vec n)
        (fun y => rind (Vc i) y * top (mult (fun p => sum_list (fun j => s j p) l) a) i y)
      * (cint (mult (fun p => sum_list (fun j => s j p) l) a) i
         = sum_list (fun j => cint (mult (s j) a) i) l).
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
                     * top (mult (fun p => s j p + sum_list (fun b => s b p) l) a) i y)
                  = fun y => rind (Vc i) y * top (mult (s j) a) i y
                     + rind (Vc i) y * top (mult (fun p => sum_list (fun b => s b p) l) a) i y)
        by exact (path_forall _ _ (integrand_plus _ _ a i)).
      split.
      + change (IsIntegrable (lebesgue_vec n) (fun y => rind (Vc i) y
                     * top (mult (fun p => s j p + sum_list (fun b => s b p) l) a) i y)).
        rewrite e. exact (integrable_plus _ _ _).
      + change (integral (lebesgue_vec n) (fun y => rind (Vc i) y
                     * top (mult (fun p => s j p + sum_list (fun b => s b p) l) a) i y)
                = cint (mult (s j) a) i + sum_list (fun b => cint (mult (s b) a) i) l).
        rewrite e, <- el. exact (integral_plus _ _ _).
  Qed.


End ChartSum.
