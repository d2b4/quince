(** Linear rates of gradient descent with any step [0 < γ ≤ 1/L]. The
    step is [x⁺ = x - γ g x] for the gradient [g]; with [γ = 1/L] it is
    Optimization/GradientDescent's [gd_step]. By the descent lemma it
    decreases an [L]-smooth objective by at least [γ/2 |g x|²] when
    [0 ≤ γ ≤ 1/L]. Under the Polyak-Łojasiewicz inequality at a level
    [fs] one step then multiplies [f x - fs] by at most [1 - γμ]; for a
    [μ]-strongly convex function one step multiplies the squared distance
    to a minimiser by at most [1 - γμ], since
    [|x⁺ - xs|² ≤ (1 - γμ) |x - xs|² - 2γ (1 - γL) (f x - f xs)].

    Original; Garrigos and Gower, *Handbook of Convergence Theorems for
    (Stochastic) Gradient Methods*, arXiv 2301.11235v3, Theorems 3.6
    (p. 17) and 3.9 (p. 18), for the statements and the first-order
    proof of 3.6. [gds_linear_distance] is Theorem 3.6 and
    [gds_linear_pl] Theorem 3.9, for every step [0 < γ ≤ 1/L]; at
    [γ = 1/L], Remark 3.7's choice, where the rate [1 - γμ] is
    [1 - μ/L], they give [gd_linear_distance] and [gd_linear_pl] for
    Optimization/GradientDescent's iterates, and [gd_linear_pl] is also
    Karimi, Nutini and Schmidt, *Linear Convergence of Gradient and
    Proximal-Gradient Methods under the Polyak-Łojasiewicz Condition*,
    arXiv 1608.04636v4, Theorem 1 (p. 2). They differ from the theorems as stated in
    four ways, each a generalisation: neither asks [μ > 0], only
    [μ ≤ L]; both allow [γ = 0]; [gds_linear_pl] holds at any level
    [fs] where the PL inequality holds, not only at [inf f]; and
    [gds_linear_distance] takes any minimiser [xs], where the paper
    writes [x* = argmin f]. [gds_linear_strongly_convex] gives 3.9's
    rate for a strongly convex function, through
    Optimization/GradientDescentLinear's [pl_of_strongly_convex].

    Contents:
    1. The step and its iterates
    2. Sufficient decrease
    3. The rate under PL
    4. The contraction of the distance
    5. The step [1/L]
    6. Examples

    Layer: Optimization.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Optimization Require Import Smooth GradientDescent GradientDescentLinear.

Local Open Scope hierarchy_scope.

(** * 1. The step and its iterates *)

(** [x - γ g x]. *)
Definition gds_step {n : nat} (gamma : R) (g : fvec (R := R) n -> fvec n) (x : fvec n)
  : fvec n
  := x - scalar gamma (g x).

Fixpoint gds_iter {n : nat} (gamma : R) (g : fvec (R := R) n -> fvec n) (x0 : fvec n)
  (k : nat) : fvec n
  := match k with
     | 0%nat => x0
     | S k => gds_step gamma g (gds_iter gamma g x0 k)
     end.

Section GradientDescentLinearStep.

  Lemma gds_step_sub `{ua : Univalence}
      `{H : Funext} {n : nat} (gamma : R) (g : fvec (R := R) n -> fvec n) (x z : fvec n)
    : gds_step gamma g x - z = scalar 1 (x - z) + scalar (- gamma) (g x).
  Proof.
    apply path_forall; intro i.
    change (x i + - (gamma * g x i) + - z i = 1 * (x i + - z i) + - gamma * g x i).
    cring_paths.
  Qed.

  (** [γ ≤ 1/L] as [L γ ≤ 1]. *)
  Lemma step_mul_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (L gamma : R) (hL : 0 < L) (hgL : gamma ≤ / L) : L * gamma ≤ 1.
  Proof.
    pose proof (Rmult_le_compat_l L _ _ (Rlt_le_incl _ _ hL) hgL) as h.
    assert (e : L * / L = 1) by (cfield_paths; repeat split; positivity).
    rewrite e in h. exact h.
  Qed.

  (** * 2. Sufficient decrease *)

  (** The descent lemma at [x⁺] gives
      [f x⁺ ≤ f x - γ/2 |g x|² - γ/2 (1 - L γ) |g x|²]. *)
  Theorem gds_decrease `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (L gamma : R) (hL : 0 < L) (hg0 : 0 ≤ gamma)
    (hgL : gamma ≤ / L) (f : fvec (R := R) n -> R) (g : fvec n -> fvec n)
    (hf : IsSmoothVec L f g) (x : fvec n)
    : f (gds_step gamma g x) ≤ f x - gamma / 2 * dot (g x) (g x).
  Proof.
    pose proof (descent_lemma L (Rlt_le_incl _ _ hL) f g hf x (gds_step gamma g x)) as h.
    rewrite gds_step_sub, dot_combination_self, dot_plus_r, !dot_scalar_r in h.
    assert (ex : x - x = 0).
    { apply path_forall; intro i. change (x i + - x i = 0). cring_paths. }
    rewrite ex, !dot_zero_l, !dot_zero_r in h.
    pose proof (step_mul_le_one L gamma hL hgL) as h1.
    pose proof (dot_self_nonneg (g x)) as hc.
    set (c := dot (g x) (g x)) in *.
    pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ hg0 hc)
                  (ltac:(linarith) : 0 ≤ 1 - L * gamma)) as hp.
    assert (e : f x + (1 * 0 + - gamma * c)
                + L / 2 * (1 * 1 * 0 + (1 * - gamma + 1 * - gamma) * 0 + - gamma * - gamma * c)
                = f x - gamma / 2 * c - gamma * c * (1 - L * gamma) / 2)
      by (cfield_paths; repeat split; positivity).
    rewrite e in h.
    pose proof (Rmult_le_pos _ _ hp (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))).
    linarith.
  Qed.

  (** * 3. The rate under PL *)

  Lemma rate_step_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (L mu gamma : R) (hL : 0 < L) (hg0 : 0 ≤ gamma)
    (hgL : gamma ≤ / L) (hmuL : mu ≤ L)
    : 0 ≤ 1 - gamma * mu.
  Proof.
    pose proof (step_mul_le_one L gamma hL hgL) as h1.
    pose proof (Rmult_le_pos _ _ hg0 (ltac:(linarith) : 0 ≤ L - mu)) as h2.
    assert (e : gamma * (L - mu) = L * gamma - gamma * mu) by cring_paths.
    rewrite e in h2. linarith.
  Qed.

  Theorem gds_step_pl `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (L mu fs gamma : R) (hL : 0 < L) (hg0 : 0 ≤ gamma)
    (hgL : gamma ≤ / L) (f : fvec (R := R) n -> R) (g : fvec n -> fvec n)
    (hf : IsSmoothVec L f g) (hpl : IsPLVec mu f g fs) (x : fvec n)
    : f (gds_step gamma g x) - fs ≤ (1 - gamma * mu) * (f x - fs).
  Proof.
    pose proof (gds_decrease L gamma hL hg0 hgL f g hf x) as h1.
    pose proof (Rmult_le_compat_l gamma _ _ hg0 (hpl x)) as h2.
    assert (e1 : gamma * (dot (g x) (g x) / 2) = gamma / 2 * dot (g x) (g x))
      by (cfield_paths; repeat split; positivity).
    assert (e2 : (1 - gamma * mu) * (f x - fs) = f x - fs - gamma * (mu * (f x - fs)))
      by cring_paths.
    rewrite e1 in h2. rewrite e2. linarith.
  Qed.

  (** Theorem 3.9 of Garrigos and Gower, at any level [fs]. *)
  Theorem gds_linear_pl `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (L mu fs gamma : R) (hL : 0 < L) (hg0 : 0 ≤ gamma)
    (hgL : gamma ≤ / L) (hmuL : mu ≤ L) (f : fvec (R := R) n -> R) (g : fvec n -> fvec n)
    (hf : IsSmoothVec L f g) (hpl : IsPLVec mu f g fs) (x0 : fvec n) (t : nat)
    : f (gds_iter gamma g x0 t) - fs ≤ pow (1 - gamma * mu) t * (f x0 - fs).
  Proof.
    induction t as [| t IH].
    - rewrite pow_0. refine (Rle_rewrite_r _ (Rle_refl _)). cbn [gds_iter]. cring_paths.
    - pose proof (gds_step_pl L mu fs gamma hL hg0 hgL f g hf hpl (gds_iter gamma g x0 t)) as h.
      pose proof (Rmult_le_compat_l _ _ _ (rate_step_nonneg L mu gamma hL hg0 hgL hmuL) IH)
        as h2.
      rewrite pow_S. change (gds_iter gamma g x0 t.+1)
        with (gds_step gamma g (gds_iter gamma g x0 t)).
      refine (Rle_rewrite_r _ (Rle_trans _ _ _ h h2)). cring_paths.
  Qed.

  Corollary gds_linear_strongly_convex `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (L mu gamma : R) (hL : 0 < L)
    (hmu : 0 < mu) (hg0 : 0 ≤ gamma) (hgL : gamma ≤ / L) (hmuL : mu ≤ L)
    (f : fvec (R := R) n -> R) (g : fvec n -> fvec n) (hf : IsSmoothVec L f g)
    (hs : IsStronglyConvexVec mu f g) (x0 xs : fvec n) (t : nat)
    : f (gds_iter gamma g x0 t) - f xs ≤ pow (1 - gamma * mu) t * (f x0 - f xs).
  Proof.
    exact (gds_linear_pl L mu (f xs) gamma hL hg0 hgL hmuL f g hf
             (pl_of_strongly_convex mu hmu f g hs xs) x0 t).
  Qed.

  (** * 4. The contraction of the distance *)

  (** With [a = ⟨x - xs, g x⟩], [b = |x - xs|²], [c = |g x|²] and
      [D = f x - f xs], the gap [(1 - γμ) b - |x⁺ - xs|²] is
      [2γ A + γ² B + 2γ (1 - L γ) D] for [A = a - D - μ/2 b ≥ 0], by
      strong convexity, and [B = 2L D - c ≥ 0], by the decrease at the
      step [1/L] and minimality: the first-order proof of Theorem 3.6. *)
  Theorem gds_step_contract `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (L mu gamma : R) (hL : 0 < L) (hg0 : 0 ≤ gamma)
    (hgL : gamma ≤ / L) (f : fvec (R := R) n -> R) (g : fvec n -> fvec n)
    (hf : IsSmoothVec L f g) (hs : IsStronglyConvexVec mu f g)
    (xs : fvec n) (hmin : forall y, f xs ≤ f y) (x : fvec n)
    : dot (gds_step gamma g x - xs) (gds_step gamma g x - xs)
      ≤ (1 - gamma * mu) * dot (x - xs) (x - xs).
  Proof.
    pose proof (hs x xs) as h1.
    rewrite dot_swap_sub, dot_self_swap_sub, dot_comm in h1.
    pose proof (Rle_trans _ _ _ (hmin (gd_step L g x)) (gd_decrease L hL f g hf x)) as h2.
    pose proof (hmin x) as hD.
    pose proof (step_mul_le_one L gamma hL hgL) as hLg.
    rewrite gds_step_sub, dot_combination_self.
    set (a := dot (x - xs) (g x)) in *. set (b := dot (x - xs) (x - xs)) in *.
    set (c := dot (g x) (g x)) in *.
    assert (hA : 0 ≤ a - (f x - f xs) - mu / 2 * b) by linarith.
    pose proof (Rmult_le_compat_l (L + L) _ _ (ltac:(linarith) : 0 ≤ L + L)
                  (ltac:(linarith) : / L / 2 * c ≤ f x - f xs)) as h3.
    assert (e4 : (L + L) * (/ L / 2 * c) = c)
      by (cfield_paths; repeat split; positivity).
    rewrite e4 in h3.
    assert (hB : 0 ≤ (L + L) * (f x - f xs) - c) by linarith.
    assert (hz : 0 ≤ (gamma + gamma) * (a - (f x - f xs) - mu / 2 * b)
                     + gamma * gamma * ((L + L) * (f x - f xs) - c)
                     + (gamma + gamma) * (1 - L * gamma) * (f x - f xs)).
    { pose proof (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ gamma + gamma) hA).
      pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ hg0 hg0) hB).
      pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ gamma + gamma)
                                       (ltac:(linarith) : 0 ≤ 1 - L * gamma))
                    (ltac:(linarith) : 0 ≤ f x - f xs)).
      linarith. }
    assert (e : (gamma + gamma) * (a - (f x - f xs) - mu / 2 * b)
                + gamma * gamma * ((L + L) * (f x - f xs) - c)
                + (gamma + gamma) * (1 - L * gamma) * (f x - f xs)
                = (1 - gamma * mu) * b
                  - (1 * 1 * b + (1 * - gamma + 1 * - gamma) * a + - gamma * - gamma * c))
      by (cfield_paths; repeat split; positivity).
    rewrite e in hz. linarith.
  Qed.

  (** Theorem 3.6 of Garrigos and Gower. *)
  Corollary gds_linear_distance `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (L mu gamma : R) (hL : 0 < L) (hg0 : 0 ≤ gamma)
    (hgL : gamma ≤ / L) (hmuL : mu ≤ L) (f : fvec (R := R) n -> R) (g : fvec n -> fvec n)
    (hf : IsSmoothVec L f g) (hs : IsStronglyConvexVec mu f g) (xs : fvec n)
    (hmin : forall y, f xs ≤ f y) (x0 : fvec n) (t : nat)
    : dot (gds_iter gamma g x0 t - xs) (gds_iter gamma g x0 t - xs)
      ≤ pow (1 - gamma * mu) t * dot (x0 - xs) (x0 - xs).
  Proof.
    induction t as [| t IH].
    - rewrite pow_0. refine (Rle_rewrite_r _ (Rle_refl _)). cbn [gds_iter]. cring_paths.
    - pose proof (gds_step_contract L mu gamma hL hg0 hgL f g hf hs xs hmin
                    (gds_iter gamma g x0 t)) as h.
      pose proof (Rmult_le_compat_l _ _ _ (rate_step_nonneg L mu gamma hL hg0 hgL hmuL) IH)
        as h2.
      rewrite pow_S. change (gds_iter gamma g x0 t.+1)
        with (gds_step gamma g (gds_iter gamma g x0 t)).
      refine (Rle_rewrite_r _ (Rle_trans _ _ _ h h2)). cring_paths.
  Qed.

End GradientDescentLinearStep.

(** * 5. The step [1/L] *)

(** At [γ = 1/L] the iterates are [gd_iter]'s. *)
Lemma gds_iter_inv `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (L : R) (g : fvec (R := R) n -> fvec n) (x0 : fvec n) (t : nat)
  : gds_iter (/ L) g x0 t = gd_iter L g x0 t.
Proof.
  induction t as [| t IH].
  - exact idpath.
  - exact (ap (gd_step L g) IH).
Qed.

Section StepInv.

  Local Lemma inv_le_inv `{lem : ExcludedMiddle} `{ua : Univalence} (L : R) (hL : 0 < L) : 0 ≤ / L.
  Proof. exact (Rlt_le_incl _ _ (Rinv_pos _ hL)). Qed.

  Local Lemma rate_inv `{lem : ExcludedMiddle} `{ua : Univalence}
      (L mu : R) : 1 - / L * mu = 1 - mu / L.
  Proof. cring_paths. Qed.

  Theorem gd_step_pl `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (L mu fs : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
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
      `{H : Funext} {n : nat} (L mu fs : R) (hL : 0 < L) (hmuL : mu ≤ L)
    (f : fvec (R := R) n -> R) (g : fvec n -> fvec n) (hf : IsSmoothVec L f g)
    (hpl : IsPLVec mu f g fs) (x0 : fvec n) (t : nat)
    : f (gd_iter L g x0 t) - fs ≤ pow (1 - mu / L) t * (f x0 - fs).
  Proof.
    rewrite <- rate_inv, <- gds_iter_inv.
    exact (gds_linear_pl L mu fs (/ L) hL (inv_le_inv L hL) (Rle_refl _) hmuL f g hf hpl x0 t).
  Qed.

  Corollary gd_linear_strongly_convex `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (L mu : R) (hL : 0 < L) (hmu : 0 < mu)
    (hmuL : mu ≤ L) (f : fvec (R := R) n -> R) (g : fvec n -> fvec n)
    (hf : IsSmoothVec L f g) (hs : IsStronglyConvexVec mu f g) (x0 xs : fvec n) (t : nat)
    : f (gd_iter L g x0 t) - f xs ≤ pow (1 - mu / L) t * (f x0 - f xs).
  Proof.
    exact (gd_linear_pl L mu (f xs) hL hmuL f g hf (pl_of_strongly_convex mu hmu f g hs xs) x0 t).
  Qed.

  Theorem gd_step_contract `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (L mu : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (hs : IsStronglyConvexVec mu f g)
    (xs : fvec n) (hmin : forall y, f xs ≤ f y) (x : fvec n)
    : dot (gd_step L g x - xs) (gd_step L g x - xs) ≤ (1 - mu / L) * dot (x - xs) (x - xs).
  Proof.
    rewrite <- rate_inv.
    exact (gds_step_contract L mu (/ L) hL (inv_le_inv L hL) (Rle_refl _) f g hf hs xs hmin x).
  Qed.

  (** Theorem 3.6 at Remark 3.7's step. *)
  Corollary gd_linear_distance `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (L mu : R) (hL : 0 < L) (hmuL : mu ≤ L)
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

(** * 6. Examples *)

Example gds_iter_two {n : nat} (gamma : R) (g : fvec (R := R) n -> fvec n) (x0 : fvec n)
  : gds_iter gamma g x0 2 = gds_step gamma g (gds_step gamma g x0)
  := idpath.

(** At [γ = 1/L] the step is [gd_step]. *)
Example gds_step_inv `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (L : R) (g : fvec (R := R) n -> fvec n) (x : fvec n)
  : gds_step (/ L) g x = gd_step L g x
  := idpath.

(** On [f x = |x|² / 2], with gradient [x], the step [γ] scales by [1 - γ]. *)
Example gds_step_quadratic `{ua : Univalence} `{Funext} {n : nat} (gamma : R) (x : fvec (R := R) n)
  : gds_step gamma (fun y => y) x = scalar (1 - gamma) x.
Proof.
  apply path_forall; intro i.
  change (x i + - (gamma * x i) = (1 - gamma) * x i). cring_paths.
Qed.
