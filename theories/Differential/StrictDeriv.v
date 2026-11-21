(** Strict differentiability. [f : E -> F] is strictly differentiable at
    [x₀] with derivative [A] when, for every [ε > 0], [f - A] is
    [ε]-Lipschitz on some ball about [x₀] ([IsStrictAt]). This is what the
    inverse function theorem's contraction uses. A derivative [L z] near
    [x₀] that tends to [A] in the operator sense makes [f] strictly
    differentiable ([strict_of_deriv]), by MeanValueIneq's
    [lipschitz_near] on the smaller of the two balls.

    The results take [ExcludedMiddle] but no choice.

    Original; Mathlib's [HasStrictFDerivAt] for the notion, and C.-L. Wang,
    *Banach Calculus*, lecture notes, National Taiwan University (dated
    2012-04-26), 3.2, p. 10, for the estimate it stands for, read in the author's PDF on 2026-11-07.

    Contents:
    1. Strict differentiability
    2. Example

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived MinMax Abs.
From Quince.Algebra Require Import Module.
From Quince.Functional Require Import Normed BoundedLinear.
From Quince.Differential Require Import FDeriv MeanValueIneq.

Local Open Scope hierarchy_scope.

(** * 1. Strict differentiability *)

Definition IsStrictAt {E F : Type} `{Plus E, Neg E} `{Plus F, Neg F} (nE : E -> R) (nF : F -> R)
  (f : E -> F) (A : E -> F) (x0 : E) : Type
  := forall eps : R, 0 < eps
     -> merely {d : R & prod (0 < d)
          (forall u w, nE (u - x0) < d -> nE (w - x0) < d
           -> nF ((f u - A u) - (f w - A w)) ≤ eps * nE (u - w))}.

Section Strict.

  Context {E F : Type} `{Plus E} `{Zero E} `{Neg E} `{Scalar R E} `{Plus F} `{Zero F} `{Neg F}
    `{Scalar R F} (nE : E -> R) (nF : F -> R).

  Theorem strict_of_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (f : E -> F) (L : E -> E -> F) (A : E -> F)
    `{!IsBoundedLinear (K := R) nE nF A} (x0 : E) (r0 : R) (pr0 : 0 < r0)
    (hd : forall z, nE (z - x0) < r0 -> HasFDerivAt nE nF f z (L z))
    (hc : forall eps, 0 < eps
          -> merely {d : R & prod (0 < d)
               (forall z v, nE (z - x0) < d -> nF (L z v - A v) ≤ eps * nE v)})
    : IsStrictAt nE nF f A x0.
  Proof.
    intros eps pe. refine (Trunc_functor (-1) _ (hc eps pe)). intros [d [pd hk]].
    refine (Rmin d r0; (Rmin_pos _ _ pd pr0, fun u w hu hw => _)).
    exact (lipschitz_near nE nF f L A x0 (Rmin d r0) eps
             (fun z hz => hd z (Rlt_le_trans _ _ _ hz (Rmin_r _ _)))
             (fun z v hz => hk z v (Rlt_le_trans _ _ _ hz (Rmin_l _ _))) u w hu hw).
  Qed.

End Strict.

(** * 2. Example *)

Example isstrictat_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (f A : R -> R) (x0 : R)
  : IsStrictAt Rabs Rabs f A x0
    = forall eps : R, 0 < eps
      -> merely {d : R & prod (0 < d)
           (forall u w, Rabs (u - x0) < d -> Rabs (w - x0) < d
            -> Rabs ((f u - A u) - (f w - A w)) ≤ eps * Rabs (u - w))}
  := idpath.
