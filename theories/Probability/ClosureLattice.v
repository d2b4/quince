(** The uniform closure of a function algebra of continuous functions
    on a compact metric space is a lattice: closed under absolute
    values, maxima and minima. The absolute value is a uniform limit of
    polynomial functions on each interval [[-M, M]], by the Weierstrass
    approximation theorem ([abs_polyfun_approx]); a member [a] of the
    algebra is bounded on the compact space, so the polynomial
    functions of [a] approximate [|a|], and [|a|] approximates [|f|]
    when [a] approximates [f] ([uniform_closure_abs]). Maxima and
    minima follow from [max a b = (a + b + |a - b|) / 2] and
    [min a b = (a + b - |a - b|) / 2].

    Original, following Rudin, Principles of Mathematical Analysis,
    7.32, the first step of the Stone-Weierstrass theorem. The file sits
    in Probability because the Weierstrass approximation theorem it
    uses is proved there, through Bernstein polynomials.

    Contents:
    1. The absolute value by polynomials
    2. Maxima and minima through absolute values
    3. The closure is a lattice

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders
 HPropLattice Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle MinMax Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity PolyFun.
From Quince.Topology Require Import Space Metric RealMetric Compact RealContinuous
  FunctionAlgebra.
From Quince.Probability Require Import Weierstrass.

Local Open Scope hierarchy_scope.

(** * 1. The absolute value by polynomials *)

Lemma abs_polyfun_approx `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (M e : R) (p : 0 < e)
  : merely {q : R -> R & (IsPolyFun q * forall t, Rabs t ≤ M -> Rabs (q t - Rabs t) < e)%type}.
Proof.
  assert (cabs : forall t, continuity_pt Rabs t).
  { apply (snd (continuity_iff Rabs)). exact (continuous_real_abs Rdist idmap _). }
  pose proof (Rabs_pos M). pose proof (Rle_abs M).
  pose proof (weierstrass (- (Rabs M + 1)) (Rabs M + 1) ltac:(linarith) Rabs
                (fun t _ _ => cabs t) e p) as w.
  strip_truncations. destruct w as [q [hq w]]. refine (tr (q; (hq, fun t ht => _))).
  pose proof (Rabs_opp_le t). pose proof (Rle_abs t).
  apply w; linarith.
Qed.

(** * 2. Maxima and minima through absolute values *)

Lemma Rmax_abs `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : R) : Rmax a b = 1 / 2 * (a + b + Rabs (a - b)).
Proof.
  destruct (Rle_lt_dec a b) as [l | l].
  - rewrite (Rmax_right _ _ l), (Rabs_left1 (a - b) ltac:(linarith)). cfield_paths.
    exact (Rlt_neq _ Rlt_0_2).
  - rewrite (Rmax_left _ _ (Rlt_le_incl _ _ l)), (Rabs_pos_eq (a - b) ltac:(linarith)).
    cfield_paths. exact (Rlt_neq _ Rlt_0_2).
Qed.

Lemma Rmin_abs `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : R) : Rmin a b = 1 / 2 * (a + b - Rabs (a - b)).
Proof.
  destruct (Rle_lt_dec a b) as [l | l].
  - rewrite (Rmin_left _ _ l), (Rabs_left1 (a - b) ltac:(linarith)). cfield_paths.
    exact (Rlt_neq _ Rlt_0_2).
  - rewrite (Rmin_right _ _ (Rlt_le_incl _ _ l)), (Rabs_pos_eq (a - b) ltac:(linarith)).
    cfield_paths. exact (Rlt_neq _ Rlt_0_2).
Qed.

(** * 3. The closure is a lattice *)

Section Lattice.

  Context `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X_lattice : Open X := open_metric d.
  #[local] Existing Instance open_R.

  Lemma uniform_closure_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      (cK : IsCompact (⊤ : X -> HProp)) (A : (X -> R) -> HProp)
      `{IsFunctionAlgebra0 : !IsFunctionAlgebra A} (hA : forall g, A g -> IsContinuous g)
      (f : X -> R) (hf : uniform_closure A f)
    : uniform_closure A (fun x => Rabs (f x)).
  Proof.
    intros e p. assert (p2 : 0 < e / 2) by linarith.
    pose proof (hf _ p2) as a. strip_truncations. destruct a as [a [ha ea]].
    pose proof (continuous_bounded d a (hA a ha) cK) as b. strip_truncations.
    destruct b as [M b].
    pose proof (abs_polyfun_approx M _ p2) as q. strip_truncations. destruct q as [q [hq eq]].
    refine (tr (fun x => q (a x); (falg_polyfun A q hq a ha, fun x => _))).
    pose proof (eq (a x) (b x)). pose proof (ea x). pose proof (Rabs_triang_inv2 (a x) (f x)).
    pose proof (Rabs_triang (q (a x) - Rabs (a x)) (Rabs (a x) - Rabs (f x))).
    assert (e1 : q (a x) - Rabs (f x) = q (a x) - Rabs (a x) + (Rabs (a x) - Rabs (f x)))
      by cring_paths.
    rewrite e1. linarith.
  Qed.

  Lemma uniform_closure_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : (X -> R) -> HProp) `{IsFunctionAlgebra0 : !IsFunctionAlgebra A}
      (f g : X -> R) (hf : uniform_closure A f)
    (hg : uniform_closure A g) : uniform_closure A (fun x => f x - g x).
  Proof.
    refine (uniform_closure_ext A _ _ _ (uniform_closure_plus A _ _ hf
                                           (uniform_closure_scal A (- (1 : R)) g hg))).
    intros x. cring_paths.
  Qed.

  Lemma uniform_closure_max `{lem : ExcludedMiddle} `{ua : Univalence}
      (cK : IsCompact (⊤ : X -> HProp)) (A : (X -> R) -> HProp)
      `{IsFunctionAlgebra0 : !IsFunctionAlgebra A} (hA : forall g, A g -> IsContinuous g)
      (f g : X -> R) (hf : uniform_closure A f)
    (hg : uniform_closure A g) : uniform_closure A (fun x => Rmax (f x) (g x)).
  Proof.
    refine (uniform_closure_ext A _ _ (fun x => (Rmax_abs (f x) (g x))^) _).
    refine (uniform_closure_scal A _ _ (uniform_closure_plus A _ _ _ _)).
    - exact (uniform_closure_plus A _ _ hf hg).
    - exact (uniform_closure_abs cK A hA _ (uniform_closure_minus A _ _ hf hg)).
  Qed.

  Lemma uniform_closure_min `{lem : ExcludedMiddle} `{ua : Univalence}
      (cK : IsCompact (⊤ : X -> HProp)) (A : (X -> R) -> HProp)
      `{IsFunctionAlgebra0 : !IsFunctionAlgebra A} (hA : forall g, A g -> IsContinuous g)
      (f g : X -> R) (hf : uniform_closure A f)
    (hg : uniform_closure A g) : uniform_closure A (fun x => Rmin (f x) (g x)).
  Proof.
    refine (uniform_closure_ext A _ _ (fun x => (Rmin_abs (f x) (g x))^) _).
    refine (uniform_closure_scal A _ _ (uniform_closure_minus A _ _ _ _)).
    - exact (uniform_closure_plus A _ _ hf hg).
    - exact (uniform_closure_abs cK A hA _ (uniform_closure_minus A _ _ hf hg)).
  Qed.

End Lattice.
