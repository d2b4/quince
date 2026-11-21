(** Log-convex functions: [f] is log-convex on [C] ([IsLogConvexOn])
    when it is positive on [C] and [ln ∘ f] is convex there. On a convex
    [C], a product of log-convex functions is log-convex
    ([log_convex_mult]), and so is a pointwise limit of log-convex
    functions that is positive on [C] ([log_convex_limit], under
    [ExcludedMiddle], through LimitOrder). [f (x + c)] and [f (c x)] are
    log-convex on the corresponding sets ([log_convex_shift],
    [log_convex_scale]).

    Original; the definition and the statements are E. Artin, The Gamma
    Function, transl. M. Butler (Holt, Rinehart and Winston, 1964), p. 7
    (the definition and Theorem 1.6) and p. 10 (Theorem 1.10), read on
    the rendered pages. Artin works on an interval; here [C] is any
    convex set for the product and the limit, and any set for the
    shift and the scaling. Theorem 1.10 asks [c ≠ 0], which
    [log_convex_scale] does not need. Artin's weakly log-convex
    functions (convex at midpoints only), and his variant of the limit
    with convergent logarithms in place of a positive limit, are in
    LogConvexWeak.

    Contents:
    1. The definition
    2. Products
    3. Shifts and scalings
    4. Limits

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Algebra Require Import Module Convex.
From Quince.Analysis Require Import Exp Ln LnDerivative Sequences LimitAlgebra LimitOrder Continuity
  ConvexFunction.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The definition *)

Definition IsLogConvexOn `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (f : R -> R) : Type
  := (forall x, C x -> 0 < f x) * IsConvexOn C (fun x => ln (f x)).

(** [exp] is log-convex on the line: [ln ∘ exp] is the identity. *)
Example log_convex_exp `{lem : ExcludedMiddle} `{ua : Univalence} : IsLogConvexOn ⊤ exp.
Proof.
  refine (fun x _ => exp_pos x, convex_on_intro (fun x y t _ _ _ _ => _)).
  rewrite !ln_exp. exact (Rle_refl _).
Qed.

(** On a convex [C], convexity passes to a function equal on [C]. *)
Lemma convex_on_ext (C : R -> HProp) (hC : IsConvex R C) (f g : R -> R)
  (e : forall x, C x -> f x = g x) (hf : IsConvexOn C f) : IsConvexOn C g.
Proof.
  refine (convex_on_intro (fun x y t hx hy h0 h1 => _)).
  rewrite <- (e x hx), <- (e y hy), <- (e _ (hC x y t hx hy h0 h1)).
  exact (convex_on_at hf x y t hx hy h0 h1).
Qed.

(** * 2. Products *)

(** Artin's Theorem 1.6, first part. *)
Theorem log_convex_mult `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (hC : IsConvex R C) (f g : R -> R)
  (hf : IsLogConvexOn C f) (hg : IsLogConvexOn C g) : IsLogConvexOn C (fun x => f x * g x).
Proof.
  refine (fun x h => Rmult_lt_0_compat _ _ (fst hf x h) (fst hg x h), _).
  exact (convex_on_ext C hC _ _ (fun x h => (ln_mult _ _ (fst hf x h) (fst hg x h))^)
           (convex_plus C _ _ (snd hf) (snd hg))).
Qed.

(** * 3. Shifts and scalings *)

(** Artin's Theorem 1.10: [f (x + c)] on [C - c]. *)
Theorem log_convex_shift `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (f : R -> R) (c : R) (hf : IsLogConvexOn C f)
  : IsLogConvexOn (fun x => C (x + c)) (fun x => f (x + c)).
Proof.
  refine (fun x h => fst hf (x + c) h, convex_on_intro (fun x y t hx hy h0 h1 => _)).
  assert (e : t * x + (1 - t) * y + c = t * (x + c) + (1 - t) * (y + c)) by cring_paths.
  rewrite e. exact (convex_on_at (snd hf) _ _ t hx hy h0 h1).
Qed.

(** And [f (c x)] on [C / c]. *)
Theorem log_convex_scale `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (f : R -> R) (c : R) (hf : IsLogConvexOn C f)
  : IsLogConvexOn (fun x => C (c * x)) (fun x => f (c * x)).
Proof.
  refine (fun x h => fst hf (c * x) h, convex_on_intro (fun x y t hx hy h0 h1 => _)).
  assert (e : c * (t * x + (1 - t) * y) = t * (c * x) + (1 - t) * (c * y)) by cring_paths.
  rewrite e. exact (convex_on_at (snd hf) _ _ t hx hy h0 h1).
Qed.

(** * 4. Limits *)

Section Limits.

  (** Artin's Theorem 1.6, second part: a pointwise limit of
      log-convex functions, positive on [C], is log-convex. *)
  Theorem log_convex_limit `{lem : ExcludedMiddle} `{ua : Univalence}
    (C : R -> HProp) (hC : IsConvex R C) (fs : nat -> R -> R) (f : R -> R)
    (hfs : forall n, IsLogConvexOn C (fs n)) (hcv : forall x, C x -> Un_cv (fun n => fs n x) (f x))
    (hpos : forall x, C x -> 0 < f x)
    : IsLogConvexOn C f.
  Proof.
    refine (hpos, convex_on_intro (fun x y t hx hy h0 h1 => _)).
    pose proof (hC x y t hx hy h0 h1) as hz.
    set (z := t * x + (1 - t) * y) in *.
    pose proof (fun w (hw : C w) => continuity_seq ln _ (f w) (continuity_ln _ (hpos w hw)) (hcv w hw))
      as lim.
    refine (Un_cv_le (fun n => ln (fs n z)) (fun n => t * ln (fs n x) + (1 - t) * ln (fs n y))
              _ _ (lim z hz) (CV_plus _ _ _ _ (CV_scal t _ _ (lim x hx)) (CV_scal (1 - t) _ _ (lim y hy)))
              (fun n => _)).
    exact (convex_on_at (snd (hfs n)) x y t hx hy h0 h1).
  Qed.

End Limits.
