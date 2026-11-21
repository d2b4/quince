(** Linear rates of gradient descent with step [1/L]: the instances at
    [γ = 1/L] of Optimization/GradientDescentLinearStep's rates for any
    step [0 < γ ≤ 1/L]. At [γ = 1/L] that file's iterates are
    Optimization/GradientDescent's ([gds_iter_inv]) and the rate
    [1 - γμ] is [1 - μ/L]. Under the Polyak-Łojasiewicz inequality at a
    level [fs] the values contract, [f x_t - fs ≤ (1 - μ/L)ᵗ (f x_0 - fs)]
    ([gd_linear_pl]), and for a [μ]-strongly convex function the squared
    distance to a minimiser contracts at the same rate
    ([gd_linear_distance]).

    Original; Garrigos and Gower, *Handbook of Convergence Theorems for
    (Stochastic) Gradient Methods*, arXiv 2301.11235v3, Theorems 3.6
    (p. 17) and 3.9 (p. 18) at Remark 3.7's step [γ = 1/L]:
    [gd_linear_distance] is Theorem 3.6 there and [gd_linear_pl] Theorem
    3.9. [gd_linear_pl] is also Karimi, Nutini and Schmidt, *Linear
    Convergence of Gradient and Proximal-Gradient Methods under the
    Polyak-Łojasiewicz Condition*, arXiv 1608.04636v4, Theorem 1 (p. 2).
    As in Optimization/GradientDescentLinearStep, neither asks [μ > 0],
    only [μ ≤ L], and [gd_linear_pl] holds at any level [fs] where the PL
    inequality holds.

    Contents:
    1. The iterates at [γ = 1/L]
    2. The rates
    3. Examples

    Layer: Optimization.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Pow.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Optimization Require Import Smooth GradientDescent GradientDescentLinear
  GradientDescentLinearStep.

Local Open Scope hierarchy_scope.

(** * 1. The iterates at [γ = 1/L] *)

(** At [γ = 1/L] the iterates are [gd_iter]'s. *)
Lemma gds_iter_inv `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (L : R) (g : fvec (R := R) n -> fvec n) (x0 : fvec n) (t : nat)
  : gds_iter (/ L) g x0 t = gd_iter L g x0 t.
Proof.
  induction t as [| t IH].
  - exact idpath.
  - exact (ap (gd_step L g) IH).
Qed.

(** * 2. The rates *)

Section StepInv.

  Local Lemma inv_le_inv `{lem : ExcludedMiddle} `{ua : Univalence} (L : R) (hL : 0 < L) : 0 ≤ / L.
  Proof. exact (Rlt_le_incl _ _ (Rinv_pos _ hL)). Qed.

  Local Lemma rate_inv `{lem : ExcludedMiddle} `{ua : Univalence}
      (L mu : R) : 1 - / L * mu = 1 - mu / L.
  Proof. cring_paths. Qed.

  Theorem gd_step_pl `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L mu fs : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (hpl : IsPLVec mu f g fs) (x : fvec n)
    : f (gd_step L g x) - fs ≤ (1 - mu / L) * (f x - fs).
  Proof.
    rewrite <- rate_inv.
    exact (gds_step_pl L mu fs (/ L) hL (inv_le_inv L hL) (Rle_refl _) f g hf hpl x).
  Qed.

  Lemma rate_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (L mu : R) (hL : 0 < L) (hmuL : mu ≤ L) : 0 ≤ 1 - mu / L.
  Proof.
    rewrite <- rate_inv. exact (rate_step_nonneg L mu (/ L) hL (inv_le_inv L hL) (Rle_refl _) hmuL).
  Qed.

  (** Theorem 3.9 at Remark 3.7's step, and Karimi, Nutini and Schmidt's
      Theorem 1. *)
  Theorem gd_linear_pl `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L mu fs : R) (hL : 0 < L) (hmuL : mu ≤ L)
    (f : fvec (R := R) n -> R) (g : fvec n -> fvec n) (hf : IsSmoothVec L f g)
    (hpl : IsPLVec mu f g fs) (x0 : fvec n) (t : nat)
    : f (gd_iter L g x0 t) - fs ≤ pow (1 - mu / L) t * (f x0 - fs).
  Proof.
    rewrite <- rate_inv, <- gds_iter_inv.
    exact (gds_linear_pl L mu fs (/ L) hL (inv_le_inv L hL) (Rle_refl _) hmuL f g hf hpl x0 t).
  Qed.

  Corollary gd_linear_strongly_convex `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L mu : R) (hL : 0 < L) (hmu : 0 < mu)
    (hmuL : mu ≤ L) (f : fvec (R := R) n -> R) (g : fvec n -> fvec n)
    (hf : IsSmoothVec L f g) (hs : IsStronglyConvexVec mu f g) (x0 xs : fvec n) (t : nat)
    : f (gd_iter L g x0 t) - f xs ≤ pow (1 - mu / L) t * (f x0 - f xs).
  Proof.
    exact (gd_linear_pl L mu (f xs) hL hmuL f g hf (pl_of_strongly_convex mu hmu f g hs xs) x0 t).
  Qed.

  Theorem gd_step_contract `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L mu : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (hs : IsStronglyConvexVec mu f g)
    (xs : fvec n) (hmin : forall y, f xs ≤ f y) (x : fvec n)
    : dot (gd_step L g x - xs) (gd_step L g x - xs) ≤ (1 - mu / L) * dot (x - xs) (x - xs).
  Proof.
    rewrite <- rate_inv.
    exact (gds_step_contract L mu (/ L) hL (inv_le_inv L hL) (Rle_refl _) f g hf hs xs hmin x).
  Qed.

  (** Theorem 3.6 at Remark 3.7's step. *)
  Corollary gd_linear_distance `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (L mu : R) (hL : 0 < L) (hmuL : mu ≤ L)
    (f : fvec (R := R) n -> R) (g : fvec n -> fvec n) (hf : IsSmoothVec L f g)
    (hs : IsStronglyConvexVec mu f g) (xs : fvec n) (hmin : forall y, f xs ≤ f y)
    (x0 : fvec n) (t : nat)
    : dot (gd_iter L g x0 t - xs) (gd_iter L g x0 t - xs)
      ≤ pow (1 - mu / L) t * dot (x0 - xs) (x0 - xs).
  Proof.
    rewrite <- rate_inv, <- gds_iter_inv.
    exact (gds_linear_distance L mu (/ L) hL (inv_le_inv L hL) (Rle_refl _) hmuL f g hf hs xs
             hmin x0 t).
  Qed.

End StepInv.

(** * 3. Examples *)

(** At [γ = 1/L] the step is [gd_step]. *)
Example gds_step_inv `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (L : R) (g : fvec (R := R) n -> fvec n) (x : fvec n)
  : gds_step (/ L) g x = gd_step L g x
  := idpath.
