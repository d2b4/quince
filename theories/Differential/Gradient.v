(** The gradient of a functional as a Riesz representative. Let [J] be a
    real functional on a Hilbert space [V], Fréchet differentiable at [y]
    with derivative [L]. Then [L] is a bounded linear functional, and the
    Riesz representation theorem gives the unique [g] with
    [L h = ⟨g, h⟩] for every [h] ([gradient_riesz], [gradient],
    [gradient_unique]). On [L² (μ)] this is the [L²] gradient of the
    calculus of variations ([gradient_l2]).

    On [Rⁿ] with the dot product the representative needs neither the
    Riesz theorem nor its hypotheses: it is the vector of the values of
    [L] on the standard basis ([gradient_rn], [gradient_rn_spec]), and it
    agrees with [gradient] where both are defined ([gradient_rn_agrees]).

    The Hilbert-space sections take excluded middle and countable choice
    ([HasTrChoice 0 nat]) from Topology/Riesz, and [L² (μ)] also takes
    univalence from Measure/L2Hilbert; the [Rⁿ] section takes only
    [Funext].

    Original; the statement is step 4 of the route for the calculus of
    variations (b) in docs/hints/23-calculus.md, section 12's Riesz
    theorem applied to a derivative.

    Contents:
    1. The gradient in a Hilbert space
    2. The gradient on Rⁿ
    3. The L² gradient

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Projective.
From Quince.Reals Require Import Axioms Abs.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct Dual.
From Quince.Topology Require Import InnerNorm Hilbert Riesz.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal Measure LpSpace L2Hilbert.
From Quince.Functional Require Import BoundedLinear.
From Quince.Differential Require Import FDeriv.

Local Open Scope hierarchy_scope.

(** * 1. The gradient in a Hilbert space *)

Section Hilbert.

  (** A derivative is bounded against the norm, which is [IsBounded]. *)
  Theorem gradient_riesz `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (J : V -> R) (y : V) (L : V -> R)
    (hJ : HasFDerivAt (inner_norm ip) Rabs J y L)
    : {g : V & forall h, L h = ip g h}.
  Proof.
    destruct hJ as [bL _].
    exact (riesz ip L (IsModuleHom0 := bounded_hom) (bounded_const (inner_norm ip) Rabs L)).
  Qed.

  Definition gradient `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (J : V -> R) (y : V) (L : V -> R)
    (hJ : HasFDerivAt (inner_norm ip) Rabs J y L) : V
    := (gradient_riesz ip J y L hJ).1.

  Lemma gradient_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (J : V -> R) (y : V) (L : V -> R)
    (hJ : HasFDerivAt (inner_norm ip) Rabs J y L) (h : V)
    : L h = ip (gradient ip J y L hJ) h.
  Proof.
    exact ((gradient_riesz ip J y L hJ).2 h).
  Qed.

  (** Any vector representing [L] is the gradient. *)
  Theorem gradient_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (J : V -> R) (y : V) (L : V -> R)
    (hJ : HasFDerivAt (inner_norm ip) Rabs J y L) (g : V) (hg : forall h, L h = ip g h)
    : g = (gradient ip) J y L hJ.
  Proof.
    pose proof (ishprop_representing ip L (IsInnerProduct0 := hilbert_inner)) as p.
    exact (ap pr1 (path_ishprop (g; hg) (gradient_riesz ip J y L hJ))).
  Qed.

End Hilbert.

(** * 2. The gradient on Rⁿ *)

Section Rn.

  Context `{Funext}.

  Definition gradient_rn {n : nat} (L : fvec (R := R) n -> R) : fvec (R := R) n
    := fun j => L (fbasis n j).

  Example gradient_rn_at {n : nat} (L : fvec (R := R) n -> R) (j : Fin n)
    : gradient_rn L j = L (fbasis n j)
    := idpath.

  Theorem gradient_rn_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (J : fvec (R := R) n -> R) (y : fvec n) (L : fvec n -> R)
    (hJ : HasFDerivAt (inner_norm dot) Rabs J y L) (h : fvec n)
    : L h = dot (gradient_rn L) h.
  Proof.
    destruct hJ as [bL _].
    exact (dual_hom_dot L (IsModuleHom0 := bounded_hom) h).
  Qed.

  Corollary gradient_rn_agrees `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} {n : nat}
    (J : fvec (R := R) n -> R) (y : fvec n) (L : fvec n -> R)
    (hJ : HasFDerivAt (inner_norm dot) Rabs J y L)
    : gradient_rn L = gradient dot J y L hJ.
  Proof.
    exact (gradient_unique dot J y L hJ (gradient_rn L) (gradient_rn_spec J y L hJ)).
  Qed.

End Rn.

(** * 3. The L² gradient *)

Section L2.

  Corollary gradient_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {X : Type} `{H : Measurable X}
      `{IsSigmaAlgebra0 : !IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
      `{IsMeasure0 : !IsMeasure mu} (J : Lp mu 2 -> R) (y : Lp mu 2) (L : Lp mu 2 -> R)
    (hJ : HasFDerivAt (inner_norm (l2_qinner mu)) Rabs J y L)
    : {g : Lp mu 2 & forall h, L h = l2_qinner mu g h}.
  Proof.
    exact (gradient_riesz (l2_qinner mu) (IsHilbert0 := ishilbert_l2 mu) J y L hJ).
  Qed.

End L2.
