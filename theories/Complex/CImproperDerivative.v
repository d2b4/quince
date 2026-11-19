(** Differentiation under an improper integral in a complex parameter.
    Let [F (s + h)] be the improper integral of [f (s + h)] over
    [(a, b]] for [|h| < d], [D] that of [f' s], and suppose the
    second-order remainder of the integrand is dominated:
    [|f (s + h) t - f s t - h f' s t| ≤ |h|² g t] with [g] of improper
    integral [L]. Then [F] has the complex derivative [D] at [s]
    ([C_derivable_improper_left]); the same over [[a, ∞)]
    ([C_derivable_improper_from]). By linearity the remainder of [F] is
    the improper integral of the integrand's remainder, which
    Analysis/ImproperComplex bounds by [2 |h|² L], and a quadratic bound on
    the remainder gives the derivative (Complex/CPowerDerivative's
    [C_derivable_of_quadratic]). No joint continuity, no partial
    derivative and no mean value theorem is needed.
    Original, no source: lemma 11 of the route in
    docs/hints/05-analysis.md, "The Gamma function (b4b)" (route A),
    with the remainder's bound [2 |h|² L] for its [|h|²] times a constant.
    Each statement but [C_remainder]'s takes [ExcludedMiddle] and
    [Univalence] itself, as the Dedekind-cut reals' structure needs
    (owner, 2026-11-18: per theorem); under the axioms of Reals/Axioms,
    excluded middle is unused, and [Univalence] serves only function
    extensionality.
    Contents:
    1. The remainder of an improper integral
    2. The derivative
    Layer: Complex.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Analysis Require Import Improper ImproperLeft Complex ComplexModulus ImproperComplex.
From Quince.Numbers Require Import Linarith.
From Quince.Complex Require Import CDerivative CPowerDerivative.

Local Open Scope hierarchy_scope.

(** * 1. The remainder of an improper integral *)

(** The combination [f₁ - f₀ - h f'] of three integrands, as the
    integrand of the remainder. *)
Definition C_remainder (f1 f0 f' : R -> C) (h : C) (t : R) : C
  := f1 t - f0 t - h * f' t.

Example C_remainder_zero (f0 : R -> C) (t : R)
  : C_remainder f0 f0 (fun _ => 0) 0 t = f0 t - f0 t - 0 * 0
  := idpath.

Lemma improper_left_C_remainder `{lem : ExcludedMiddle} `{ua : Univalence}
  (f1 f0 f' : R -> C) (a b : R) (l1 l0 D h : C)
  (h1 : is_improper_left_C f1 a b l1) (h0 : is_improper_left_C f0 a b l0)
  (hD : is_improper_left_C f' a b D)
  : is_improper_left_C (C_remainder f1 f0 f' h) a b (l1 - l0 - h * D).
Proof.
  pose proof (improper_left_C_plus _ _ a b _ _
                (improper_left_C_plus _ _ a b _ _ h1 (improper_left_C_scal (-1) _ a b _ h0))
                (improper_left_C_scal (- h) _ a b _ hD)) as p.
  assert (e : l1 + -1 * l0 + - h * D = l1 - l0 - h * D) by cring_paths.
  rewrite e in p. destruct p as [pr pi]. split.
  - refine (improper_left_ext _ _ a b _ _ pr). intros t. apply ap. unfold C_remainder.
    cring_paths.
  - refine (improper_left_ext _ _ a b _ _ pi). intros t. apply ap. unfold C_remainder.
    cring_paths.
Qed.

Lemma improper_from_C_remainder `{lem : ExcludedMiddle} `{ua : Univalence}
  (f1 f0 f' : R -> C) (a : R) (l1 l0 D h : C)
  (h1 : is_improper_from_C f1 a l1) (h0 : is_improper_from_C f0 a l0)
  (hD : is_improper_from_C f' a D)
  : is_improper_from_C (C_remainder f1 f0 f' h) a (l1 - l0 - h * D).
Proof.
  pose proof (improper_from_C_plus _ _ a _ _
                (improper_from_C_plus _ _ a _ _ h1 (improper_from_C_scal (-1) _ a _ h0))
                (improper_from_C_scal (- h) _ a _ hD)) as p.
  assert (e : l1 + -1 * l0 + - h * D = l1 - l0 - h * D) by cring_paths.
  rewrite e in p. destruct p as [pr pi]. split.
  - refine (improper_from_ext _ _ a _ _ pr). intros t. apply ap. unfold C_remainder.
    cring_paths.
  - refine (improper_from_ext _ _ a _ _ pi). intros t. apply ap. unfold C_remainder.
    cring_paths.
Qed.

(** [2 |h|² L] is at most [K |h|²] for [K = |L| + |L| + 1]. *)
Lemma quadratic_const_le `{lem : ExcludedMiddle} `{ua : Univalence} (L m : R)
  : m * m * L + m * m * L ≤ (Rabs L + Rabs L + 1) * (m * m).
Proof.
  assert (e : m * m * L + m * m * L = (m * m) * (L + L)) by cring_paths.
  assert (e' : (Rabs L + Rabs L + 1) * (m * m) = (m * m) * (Rabs L + Rabs L + 1))
    by cring_paths.
  rewrite e, e'. apply Rmult_le_compat_l.
  - exact (Rle_0_sqr m).
  - pose proof (Rle_abs L). linarith.
Qed.

(** * 2. The derivative *)

Theorem C_derivable_improper_left `{lem : ExcludedMiddle} `{ua : Univalence}
  (f f' : C -> R -> C) (F : C -> C) (D : C) (s : C)
  (a b d L : R) (ab : a < b) (pd : 0 < d) (g : R -> R)
  (hF : forall h, Cmod h < d -> is_improper_left_C (f (s + h)) a b (F (s + h)))
  (hD : is_improper_left_C (f' s) a b D)
  (hg : is_improper_left g a b L)
  (hb : forall h t, Cmod h < d -> a < t -> t ≤ b
        -> Cmod (f (s + h) t - f s t - h * f' s t) ≤ Cmod h * Cmod h * g t)
  : C_derivable_pt_lim F s D.
Proof.
  assert (h0 : is_improper_left_C (f s) a b (F s)).
  { assert (c0 : Cmod 0 < d).
    { refine (transport (fun r => r < d) _ pd).
      symmetry. refine (Cmod_C_of_R 0 @ _). apply Rabs_pos_eq. exact (Rle_refl 0). }
    pose proof (hF 0 c0) as p. assert (e : s + 0 = s) by cring_paths.
    rewrite e in p. exact p. }
  refine (C_derivable_of_quadratic F s D (Rabs L + Rabs L + 1) d _ pd _).
  { pose proof (Rabs_pos L). pose proof Rlt_0_1. linarith. }
  intros h hh.
  refine (Rle_trans _ _ _ _ (quadratic_const_le L (Cmod h))).
  exact (improper_left_C_Cmod_le _ (fun t => Cmod h * Cmod h * g t) a b _ _ ab
           (fun t h1 h2 => hb h t hh h1 h2) (improper_left_scal _ g a b L hg)
           (improper_left_C_remainder _ _ _ a b _ _ _ h (hF h hh) h0 hD)).
Qed.

Theorem C_derivable_improper_from `{lem : ExcludedMiddle} `{ua : Univalence}
  (f f' : C -> R -> C) (F : C -> C) (D : C) (s : C)
  (a d L : R) (pd : 0 < d) (g : R -> R)
  (hF : forall h, Cmod h < d -> is_improper_from_C (f (s + h)) a (F (s + h)))
  (hD : is_improper_from_C (f' s) a D)
  (hg : is_improper_from g a L)
  (hb : forall h t, Cmod h < d -> a ≤ t
        -> Cmod (f (s + h) t - f s t - h * f' s t) ≤ Cmod h * Cmod h * g t)
  : C_derivable_pt_lim F s D.
Proof.
  assert (h0 : is_improper_from_C (f s) a (F s)).
  { assert (c0 : Cmod 0 < d).
    { refine (transport (fun r => r < d) _ pd).
      symmetry. refine (Cmod_C_of_R 0 @ _). apply Rabs_pos_eq. exact (Rle_refl 0). }
    pose proof (hF 0 c0) as p. assert (e : s + 0 = s) by cring_paths.
    rewrite e in p. exact p. }
  refine (C_derivable_of_quadratic F s D (Rabs L + Rabs L + 1) d _ pd _).
  { pose proof (Rabs_pos L). pose proof Rlt_0_1. linarith. }
  intros h hh.
  refine (Rle_trans _ _ _ _ (quadratic_const_le L (Cmod h))).
  exact (improper_from_C_Cmod_le _ (fun t => Cmod h * Cmod h * g t) a _ _
           (fun t ht => hb h t hh ht) (improper_from_scal _ g a L hg)
           (improper_from_C_remainder _ _ _ a _ _ _ h (hF h hh) h0 hD)).
Qed.
