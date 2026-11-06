(** Integrating a smooth function over the segments of a cylinder gives a smooth
    function. For [c] smooth on [U × R], any [K] with [K x = ∫₀¹ c (x, t) dt] on
    [U] is smooth on [U] ([issmoothon_cylinder_integral]), by induction on the
    order: the partials of [K] are the integrals of the partials of [c], which
    are smooth.

    Original, over Analysis/CylinderIntegral and [Differential/CkOn]; it makes
    Sjamaar's cylinder operator, *Manifolds and Differential Forms*, revised
    edition (2017), p. 128, a map between smooth forms.

    Contents:
    1. A smooth function on the cylinder
    2. The integral is smooth

    Layer: Differential.
    Dependencies: CkOn, SmoothOn, SmoothSum, FormSums; Tensor IteratedPartialsOpen;
    Analysis CylinderIntegral, CylinderPartial, Integral, IntegralRel, OpenVec, OpenSubsets,
    ContinuityVec, FrechetDerivative, PartialIncrement; Algebra FreeModule; Reals
    Axioms; Hierarchy List, FinSets, Operations, Notations; HoTT Basics, Types,
    Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Tensor Require Import IteratedPartialsOpen.
From Quince.Analysis Require Import Integral IntegralRel OpenVec OpenSubsets ContinuityVec
  FrechetDerivative PartialIncrement CylinderIntegral CylinderPartial.
From Quince.Differential Require Import CkOn SmoothOn SmoothSum FormSums.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section CylinderSmooth.

  Context `{ExcludedMiddle} `{Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U).

  Local Notation oC := (isopenvec_cyl_over U oU).

  (** * 1. A smooth function on the cylinder *)

  (** The first partials of [c], as one vector at each point. *)
  Definition cyl_gradient (c : fvec (R := R) n.+1 -> R) (sc : IsSmoothOn (cyl_over U) c)
    : fvec (R := R) n.+1 -> fvec (R := R) n.+1
    := fun z i => smooth_family (cyl_over U) oC c (issmoothon_isckon _ _ sc) [i] z.

  Example cyl_gradient_at (c : fvec (R := R) n.+1 -> R) (sc : IsSmoothOn (cyl_over U) c)
    (z : fvec (R := R) n.+1) (i : Fin n.+1)
    : cyl_gradient c sc z i = smooth_family (cyl_over U) oC c (issmoothon_isckon _ _ sc) [i] z
    := idpath.

  Lemma cyl_gradient_partial (c : fvec (R := R) n.+1 -> R) (sc : IsSmoothOn (cyl_over U) c)
    (z : fvec (R := R) n.+1) (uz : cyl_over U z) (i : Fin n.+1)
    : rpartial c z i (cyl_gradient c sc z i).
  Proof.
    pose proof (smooth_family_spec (cyl_over U) oC c (issmoothon_isckon _ _ sc) 1%nat) as h.
    exact (rpartial_eq_on (cyl_over U) oC _ _ z uz i _ (fst (fst h))
             (snd (fst h) nil _ z uz i)).
  Qed.

  Lemma cyl_gradient_continuous (c : fvec (R := R) n.+1 -> R) (sc : IsSmoothOn (cyl_over U) c)
    (z : fvec (R := R) n.+1) (uz : cyl_over U z)
    : continuous_at_vec (cyl_gradient c sc) z.
  Proof.
    exact (snd (smooth_family_spec (cyl_over U) oC c (issmoothon_isckon _ _ sc) 1%nat) nil _ z uz).
  Qed.

  Lemma cyl_gradient_smooth (c : fvec (R := R) n.+1 -> R) (sc : IsSmoothOn (cyl_over U) c)
    (i : Fin n.+1) : IsSmoothOn (cyl_over U) (fun z => cyl_gradient c sc z i).
  Proof.
    exact (issmoothon_partial (cyl_over U) oC c sc (fun i y => cyl_gradient c sc y i)
             (fun y uy i' => cyl_gradient_partial c sc y uy i') i).
  Qed.

  Lemma cyl_smooth_continuous (c : fvec (R := R) n.+1 -> R) (sc : IsSmoothOn (cyl_over U) c)
    (z : fvec (R := R) n.+1) (uz : cyl_over U z)
    : continuous_at_vec (fun y (_ : Fin 1) => c y) z.
  Proof.
    exact (continuous_of_partials_on (cyl_over U) oC (fun y (_ : Fin 1) => c y)
             (fun y _ l => cyl_gradient c sc y l)
             (fun y uy _ l => cyl_gradient_partial c sc y uy l)
             (fun y uy _ => cyl_gradient_continuous c sc y uy) z uz).
  Qed.

  (** * 2. The integral is smooth *)

  Theorem isckon_cylinder_integral (K : nat) : forall (c : fvec (R := R) n.+1 -> R)
    (sc : IsSmoothOn (cyl_over U) c) (Kc : fvec (R := R) n -> R)
    (hK : forall y, U y -> is_integral (fun t => c (cyl_point y t)) 0 1 (Kc y)),
    IsCkOn U K Kc.
  Proof.
    induction K as [| K IH]; intros c sc Kc hK.
    - exact (isckon_zero U Kc).
    - pose proof (fun (j : Fin n) z (uz : cyl_over U z) =>
                    continuous_at_vec_coord (cyl_gradient c sc) z (inl j) (cyl_gradient_continuous c sc z uz)) as cj.
      destruct (integral_choice (fun xj : fvec (R := R) n * Fin n => U (fst xj))
                  (fun xj t => cyl_gradient c sc (cyl_point (fst xj) t) (inl (snd xj))) 0 1
                  (fun xj ux => cyl_integrable U _ (cj (snd xj)) (fst xj) ux)) as [I hI].
      refine (isckon_of_partials U oU K Kc (fun j y => I (y, j)) _ _ _).
      + intros y uy j.
        exact (cylinder_partial U oU c (cyl_gradient c sc) (cyl_gradient_partial c sc)
                 (cyl_gradient_continuous c sc) Kc hK y uy j _ (hI (y, j) uy)).
      + intros y uy.
        refine (continuous_at_vec_of_coords _ y (fun j => _)).
        exact (cylinder_integral_continuous U oU _ (cj j) (fun z => I (z, j))
                 (fun z uz => hI (z, j) uz) y uy).
      + intro j.
        exact (IH _ (cyl_gradient_smooth c sc (inl j)) (fun z => I (z, j))
                 (fun z uz => hI (z, j) uz)).
  Qed.

  Theorem issmoothon_cylinder_integral (c : fvec (R := R) n.+1 -> R)
    (sc : IsSmoothOn (cyl_over U) c) (Kc : fvec (R := R) n -> R)
    (hK : forall y, U y -> is_integral (fun t => c (cyl_point y t)) 0 1 (Kc y))
    : IsSmoothOn U Kc.
  Proof. exact (issmoothon_of_isckon U oU Kc (fun K => isckon_cylinder_integral K c sc Kc hK)). Qed.

End CylinderSmooth.
