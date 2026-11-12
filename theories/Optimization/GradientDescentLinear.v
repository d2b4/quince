(** Linear rates of gradient descent with step [1/L]. A function is
    [μ]-strongly convex with gradient [g] when
    [f x + ⟨g x, y - x⟩ + μ/2 |y - x|² ≤ f y], and satisfies the
    Polyak-Łojasiewicz inequality at the level [f⋆] when
    [μ (f x - f⋆) ≤ |g x|² / 2]. Strong convexity gives the PL inequality
    at the value of every point, by Young's inequality. Under PL, one
    step multiplies [f x - f⋆] by at most [1 - μ/L], so the values
    converge linearly; for a strongly convex function, one step also
    multiplies the squared distance to a minimiser by at most
    [1 - μ/L], since [|g x|² ≤ 2L (f x - f xs)] when [xs] minimises.

    Original; Garrigos and Gower, *Handbook of Convergence Theorems for
    (Stochastic) Gradient Methods*, arXiv 2301.11235v3, Lemma 2.18
    (p. 10) and Theorems 3.6 (p. 17) and 3.9 (p. 18), and Karimi,
    Nutini and Schmidt, *Linear Convergence of Gradient and
    Proximal-Gradient Methods under the Polyak-Łojasiewicz Condition*,
    arXiv 1608.04636v4, Theorem 1 (p. 2), for the statements. Theorems
    3.6 and 3.9 hold for every step [0 < γ ≤ 1/L]; this file proves the
    step [1/L] only, Remark 3.7's choice, where the rate [1 - γμ] is
    [1 - μ/L]: [gd_linear_distance] is Theorem 3.6 there, and
    [gd_linear_pl] is Theorem 3.9 there, which is Karimi, Nutini and
    Schmidt's Theorem 1. [gd_linear_pl] generalises both: it holds at
    any level [fs] where the PL inequality holds, not only at [inf f],
    and asks [μ ≤ L] but not [μ > 0]. Lemma 2.18 gives PL at [inf f];
    [pl_of_strongly_convex] gives it at the value [f xs] of every
    point, which follows, since [inf f ≤ f xs].

    Contents:
    1. Strong convexity and the PL inequality
    2. The linear rate under PL
    3. The contraction of the distance
    4. Examples

    Layer: Optimization.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders
  HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Derivatives FrechetDerivative Gradient VectorBounds.
From Quince.Optimization Require Import ConvexVec Smooth GradientDescent.

Local Open Scope hierarchy_scope.

(** * 1. Strong convexity and the PL inequality *)

Definition IsStronglyConvexVec {n : nat} (mu : R) (f : fvec (R := R) n -> R)
  (g : fvec n -> fvec n) : Type
  := forall x y, f x + dot (g x) (y - x) + mu / 2 * dot (y - x) (y - x) ≤ f y.

Example isstronglyconvexvec_at {n : nat} (mu : R) (f : fvec (R := R) n -> R)
  (g : fvec n -> fvec n)
  : IsStronglyConvexVec mu f g
    = forall x y, f x + dot (g x) (y - x) + mu / 2 * dot (y - x) (y - x) ≤ f y
  := idpath.

Definition IsPLVec {n : nat} (mu : R) (f : fvec (R := R) n -> R) (g : fvec n -> fvec n)
  (fs : R) : Type
  := forall x, mu * (f x - fs) ≤ dot (g x) (g x) / 2.

Example isplvec_at {n : nat} (mu : R) (f : fvec (R := R) n -> R) (g : fvec n -> fvec n)
  (fs : R)
  : IsPLVec mu f g fs = forall x, mu * (f x - fs) ≤ dot (g x) (g x) / 2
  := idpath.

Section GradientDescentLinear.

  Context `{Funext}.

  Lemma dot_swap_sub {n : nat} (u x xs : fvec (R := R) n)
    : dot u (xs - x) = - dot u (x - xs).
  Proof. rewrite !dot_plus_r, !dot_neg_r. ring_paths. Qed.

  Lemma dot_self_swap_sub {n : nat} (x xs : fvec (R := R) n)
    : dot (xs - x) (xs - x) = dot (x - xs) (x - xs).
  Proof.
    rewrite !dot_plus_l, !dot_plus_r, !dot_neg_l, !dot_neg_r, (dot_comm x xs). ring_paths.
  Qed.

  (** Strong convexity gives the PL inequality at [f xs] for every
      [xs]: [f x - f xs ≤ ⟨g x, x - xs⟩ - μ/2 |x - xs|² ≤ |g x|² / 2μ]. *)
  Theorem pl_of_strongly_convex {n : nat} (mu : R) (hmu : 0 < mu) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hs : IsStronglyConvexVec mu f g) (xs : fvec n)
    : IsPLVec mu f g (f xs).
  Proof.
    intro x. pose proof (hs x xs) as h.
    pose proof (dot_young mu (g x) (x - xs)) as y.
    rewrite dot_swap_sub, dot_self_swap_sub in h.
    set (a := dot (g x) (x - xs)) in *. set (b := dot (x - xs) (x - xs)) in *.
    set (c := dot (g x) (g x)) in *.
    assert (h1 : f x - f xs ≤ a - mu / 2 * b) by linarith.
    pose proof (Rmult_le_compat_l (mu + mu) _ _ (ltac:(linarith) : 0 ≤ mu + mu) h1) as h2.
    assert (e : (mu + mu) * (a - mu / 2 * b) = (mu + mu) * a - mu * mu * b)
      by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    rewrite e in h2.
    assert (h3 : (mu + mu) * (f x - f xs) ≤ c) by linarith.
    apply (Rmult_le_reg_r _ _ (mu + mu)). { linarith. }
    assert (e4 : c / 2 * (mu + mu) = mu * c) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    assert (e5 : mu * (f x - f xs) * (mu + mu) = mu * ((mu + mu) * (f x - f xs)))
      by ring_paths.
    rewrite e4, e5. exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hmu) h3).
  Qed.

  (** * 2. The linear rate under PL *)

  Theorem gd_step_pl {n : nat} (L mu fs : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (hpl : IsPLVec mu f g fs) (x : fvec n)
    : f (gd_step L g x) - fs ≤ (1 - mu / L) * (f x - fs).
  Proof.
    pose proof (gd_decrease L hL f g hf x) as h1.
    pose proof (Rmult_le_compat_l (/ L) _ _ (Rlt_le_incl _ _ (Rinv_pos _ hL)) (hpl x)) as h2.
    assert (e1 : / L * (dot (g x) (g x) / 2) = / L / 2 * dot (g x) (g x))
      by (field_paths; exact (Logic.conj (Rlt_Req_neq' _ Rlt_0_2) (Rlt_Req_neq' _ hL))).
    assert (e2 : / L * (mu * (f x - fs)) = mu / L * (f x - fs))
      by (field_paths; exact (Rlt_Req_neq' _ hL)).
    assert (e3 : (1 - mu / L) * (f x - fs) = f x - fs - mu / L * (f x - fs)) by ring_paths.
    rewrite e1, e2 in h2. rewrite e3. linarith.
  Qed.

  Lemma rate_nonneg (L mu : R) (hL : 0 < L) (hmuL : mu ≤ L) : 0 ≤ 1 - mu / L.
  Proof.
    assert (e : 1 - mu / L = (L - mu) / L) by (field_paths; exact (Rlt_Req_neq' _ hL)).
    rewrite e. apply Rmult_le_pos. { linarith. } exact (Rlt_le_incl _ _ (Rinv_pos _ hL)).
  Qed.

  Theorem gd_linear_pl {n : nat} (L mu fs : R) (hL : 0 < L) (hmuL : mu ≤ L)
    (f : fvec (R := R) n -> R) (g : fvec n -> fvec n) (hf : IsSmoothVec L f g)
    (hpl : IsPLVec mu f g fs) (x0 : fvec n) (t : nat)
    : f (gd_iter L g x0 t) - fs ≤ pow (1 - mu / L) t * (f x0 - fs).
  Proof.
    induction t as [| t IH].
    - rewrite pow_0. refine (Rle_rewrite_r _ (Rle_refl _)). cbn [gd_iter]. ring_paths.
    - pose proof (gd_step_pl L mu fs hL f g hf hpl (gd_iter L g x0 t)) as h.
      pose proof (Rmult_le_compat_l _ _ _ (rate_nonneg L mu hL hmuL) IH) as h2.
      rewrite pow_S. change (gd_iter L g x0 t.+1) with (gd_step L g (gd_iter L g x0 t)).
      refine (Rle_rewrite_r _ (Rle_trans _ _ _ h h2)). ring_paths.
  Qed.

  Corollary gd_linear_strongly_convex {n : nat} (L mu : R) (hL : 0 < L) (hmu : 0 < mu)
    (hmuL : mu ≤ L) (f : fvec (R := R) n -> R) (g : fvec n -> fvec n)
    (hf : IsSmoothVec L f g) (hs : IsStronglyConvexVec mu f g) (x0 xs : fvec n) (t : nat)
    : f (gd_iter L g x0 t) - f xs ≤ pow (1 - mu / L) t * (f x0 - f xs).
  Proof.
    exact (gd_linear_pl L mu (f xs) hL hmuL f g hf (pl_of_strongly_convex mu hmu f g hs xs) x0 t).
  Qed.

  (** * 3. The contraction of the distance *)

  (** With [a = ⟨x - xs, g x⟩], [b = |x - xs|²], [c = |g x|²], the gap
      [(1 - μ/L) b - |x⁺ - xs|²] is [(2/L) A + (1/L²) B] for
      [A = a - (f x - f xs) - μ/2 b ≥ 0], by strong convexity, and
      [B = 2L (f x - f xs) - c ≥ 0], by the decrease and minimality. *)
  Theorem gd_step_contract {n : nat} (L mu : R) (hL : 0 < L) (f : fvec (R := R) n -> R)
    (g : fvec n -> fvec n) (hf : IsSmoothVec L f g) (hs : IsStronglyConvexVec mu f g)
    (xs : fvec n) (hmin : forall y, f xs ≤ f y) (x : fvec n)
    : dot (gd_step L g x - xs) (gd_step L g x - xs) ≤ (1 - mu / L) * dot (x - xs) (x - xs).
  Proof.
    pose proof (hs x xs) as h1.
    rewrite dot_swap_sub, dot_self_swap_sub, dot_comm in h1.
    pose proof (Rle_trans _ _ _ (hmin (gd_step L g x)) (gd_decrease L hL f g hf x)) as h2.
    rewrite gd_step_sub, dot_combination_self.
    set (a := dot (x - xs) (g x)) in *. set (b := dot (x - xs) (x - xs)) in *.
    set (c := dot (g x) (g x)) in *.
    assert (hA : 0 ≤ a - (f x - f xs) - mu / 2 * b) by linarith.
    pose proof (Rmult_le_compat_l (L + L) _ _ (ltac:(linarith) : 0 ≤ L + L)
                  (ltac:(linarith) : / L / 2 * c ≤ f x - f xs)) as h3.
    assert (e4 : (L + L) * (/ L / 2 * c) = c)
      by (field_paths; exact (Logic.conj (Rlt_Req_neq' _ Rlt_0_2) (Rlt_Req_neq' _ hL))).
    rewrite e4 in h3.
    assert (hB : 0 ≤ (L + L) * (f x - f xs) - c) by linarith.
    pose proof (Rinv_pos _ hL) as hi.
    assert (hz : 0 ≤ (/ L + / L) * (a - (f x - f xs) - mu / 2 * b)
                     + / L * / L * ((L + L) * (f x - f xs) - c)).
    { pose proof (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ / L + / L) hA).
      pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ hi) (Rlt_le_incl _ _ hi))
                    hB).
      linarith. }
    assert (e : (/ L + / L) * (a - (f x - f xs) - mu / 2 * b)
                + / L * / L * ((L + L) * (f x - f xs) - c)
                = (1 - mu / L) * b
                  - (1 * 1 * b + (1 * - / L + 1 * - / L) * a + - / L * - / L * c))
      by (field_paths; exact (Logic.conj (Rlt_Req_neq' _ hL) (Rlt_Req_neq' _ Rlt_0_2))).
    rewrite e in hz. linarith.
  Qed.

  Corollary gd_linear_distance {n : nat} (L mu : R) (hL : 0 < L) (hmuL : mu ≤ L)
    (f : fvec (R := R) n -> R) (g : fvec n -> fvec n) (hf : IsSmoothVec L f g)
    (hs : IsStronglyConvexVec mu f g) (xs : fvec n) (hmin : forall y, f xs ≤ f y)
    (x0 : fvec n) (t : nat)
    : dot (gd_iter L g x0 t - xs) (gd_iter L g x0 t - xs)
      ≤ pow (1 - mu / L) t * dot (x0 - xs) (x0 - xs).
  Proof.
    induction t as [| t IH].
    - rewrite pow_0. refine (Rle_rewrite_r _ (Rle_refl _)). cbn [gd_iter]. ring_paths.
    - pose proof (gd_step_contract L mu hL f g hf hs xs hmin (gd_iter L g x0 t)) as h.
      pose proof (Rmult_le_compat_l _ _ _ (rate_nonneg L mu hL hmuL) IH) as h2.
      rewrite pow_S. change (gd_iter L g x0 t.+1) with (gd_step L g (gd_iter L g x0 t)).
      refine (Rle_rewrite_r _ (Rle_trans _ _ _ h h2)). ring_paths.
  Qed.

End GradientDescentLinear.

(** * 4. Examples *)

(** Every function satisfies the PL inequality with [μ = 0]. *)
Example isplvec_zero {n : nat} (f : fvec (R := R) n -> R) (g : fvec n -> fvec n) (fs : R)
  : IsPLVec 0 f g fs.
Proof.
  intro x. pose proof (dot_self_nonneg (g x)) as h.
  refine (Rle_rewrite_l (ltac:(ring_paths) : 0 = 0 * (f x - fs)) _).
  exact (Rmult_le_pos _ _ h (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))).
Qed.
