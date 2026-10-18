(** The second-order condition for convexity on a subset of the reals.
    A convex subset [C] contains every point between two of its points.
    If [f] has derivative [g x] at each point [x] of [C] and [g] is
    monotone on [C], then [g] supports [f] on [C]: by the mean value
    theorem [f y - f x = g c * (y - x)] for some [c] between [x] and
    [y], and [g c] lies on the right side of [g x]. So [f] is convex on
    [C] (Optimization/ConvexTangent's [convex_of_supported]). A
    derivative [g] with a non-negative derivative of its own is
    monotone, by Analysis/MeanValue's [derive_increasing_interv]; hence
    a non-negative second derivative gives convexity. Conversely a
    convex function whose derivative is derivable at [x], with [C]
    containing [x + t] for [t] in [(0, 1]], has a non-negative second
    derivative there, so on the whole line convexity and a
    non-negative second derivative agree. The exponential is convex,
    directly from its stub axioms and again from [exp'' = exp > 0].

    Original; Boyd and Vandenberghe, *Convex Optimization*, section
    3.1.4 (second-order conditions), for the statements. The mean value
    theorem, and so sections 2 and 3 and the converse on the whole
    line, are used under [ExcludedMiddle].

    Contents:
    1. Points between points of a convex subset
    2. A monotone derivative gives convexity
    3. A non-negative second derivative gives convexity
    4. The converse
    5. The exponential

    Layer: Optimization.
    Dependencies: ConvexSet, ConvexFunction, ConvexTangent; Reals
    Axioms, Ring, Order, Inequalities; Analysis FunctionLimits,
    Continuity, Derivatives, ExtremeValue, MeanValue, Exp,
    ExpDerivative; Hierarchy Operations, Notations, HPropLattice,
    Subsets; HoTT Basics, Types, Truncations, Universes.TruncType,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Analysis Require Import FunctionLimits Continuity Derivatives ExtremeValue MeanValue
  Exp ExpDerivative.
From Quince.Optimization Require Import ConvexSet ConvexFunction ConvexTangent.

Local Open Scope hierarchy_scope.

(** * 1. Points between points of a convex subset *)

Lemma convex_between (C : R -> HProp) (hC : IsConvexSet C) (x y c : R)
  (cx : C x) (cy : C y) (xc : x ≤ c) (cy' : c ≤ y)
  : C c.
Proof.
  destruct (Rle_trans _ _ _ xc cy') as [lt | e].
  - pose proof (Rlt_minus_pos _ _ lt) as pyx.
    pose proof (Rlt_le_incl _ _ (Rinv_pos _ pyx)) as pinv.
    refine (transport C _ (hC x y ((y - c) / (y - x)) cx cy _ _)).
    + field_paths. exact (Rlt_Req_neq' _ pyx).
    + exact (Rmult_le_pos _ _ (Rle_sub_nonneg _ _ cy') pinv).
    + refine (Rmult_le_reg_r _ _ (y - x) pyx (Rle_rewrite_l _ (Rle_rewrite_r _
                (Rplus_le_compat_l y _ _ (Ropp_le_contravar _ _ xc))))).
      * field_paths. exact (Rlt_Req_neq' _ pyx).
      * ring_paths.
  - destruct e. destruct (Rle_antisym _ _ xc cy'). exact cx.
Qed.

Definition IsMonotoneOn (C : R -> HProp) (g : R -> R) : Type
  := forall x y, C x -> C y -> x ≤ y -> g x ≤ g y.

Example ismonotoneon_at (C : R -> HProp) (g : R -> R)
  : IsMonotoneOn C g = forall x y, C x -> C y -> x ≤ y -> g x ≤ g y
  := idpath.

Section Conditions.

  Context `{ExcludedMiddle}.

  (** * 2. A monotone derivative gives convexity *)

  (** The mean value theorem between two points of [C], with the
      derivative given by [g]. *)
  Lemma mvt_on (C : R -> HProp) (hC : IsConvexSet C) (f g : R -> R)
    (hd : forall x, C x -> derivable_pt_lim f x (g x))
    (x y : R) (cx : C x) (cy : C y) (lt : x < y)
    : merely {c : R & prod (prod (x < c) (c < y)) (g c * (y - x) = f y - f x)}.
  Proof.
    pose (cz := fun z (p : x ≤ z) (q : z ≤ y) => convex_between C hC x y z cx cy p q).
    refine (Trunc_functor (-1) _
              (MVT f x y lt (fun z p q => derivable_continuous_pt _ _ _ (hd z (cz z p q)))
                 (fun z p q => (g z; hd z (cz z (Rlt_le_incl _ _ p) (Rlt_le_incl _ _ q)))))).
    intros [c [[p q] Hk]]. exists c. refine ((p, q), _).
    pose proof (uniqueness_limite f c _ _ (hd c (cz c (Rlt_le_incl _ _ p) (Rlt_le_incl _ _ q))) Hk)
      as e.
    rewrite e. field_paths. exact (Rlt_Req_neq' _ (Rlt_minus_pos _ _ lt)).
  Qed.

  Theorem supported_of_deriv_monotone (C : R -> HProp) (hC : IsConvexSet C) (f g : R -> R)
    (hd : forall x, C x -> derivable_pt_lim f x (g x)) (hm : IsMonotoneOn C g)
    : IsSupportedOn C f g.
  Proof.
    intros x y cx cy.
    destruct (Rlt_trichotomy x y) as [[lt | e] | gt].
    - refine (Trunc_rec _ (mvt_on C hC f g hd x y cx cy lt)). intros [c [[p q] e]].
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rlt_minus_pos _ _ lt))
                    (hm x c cx (convex_between C hC x y c cx cy (Rlt_le_incl _ _ p)
                                  (Rlt_le_incl _ _ q)) (Rlt_le_incl _ _ p))) as h.
      refine (Rle_rewrite_r _ (Rplus_le_compat_l (f x) _ _ (Rle_rewrite_r e h))). ring_paths.
    - destruct e. right. ring_paths.
    - refine (Trunc_rec _ (mvt_on C hC f g hd y x cy cx gt)). intros [c [[p q] e]].
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rlt_minus_pos _ _ gt))
                    (hm c x (convex_between C hC y x c cy cx (Rlt_le_incl _ _ p)
                               (Rlt_le_incl _ _ q)) cx (Rlt_le_incl _ _ q))) as h.
      refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rplus_le_compat_r _ _ (f y - g x * (x - y))
                (Rle_rewrite_l e h)))); ring_paths.
  Qed.

  Corollary convex_of_deriv_monotone (C : R -> HProp) (hC : IsConvexSet C) (f g : R -> R)
    (hd : forall x, C x -> derivable_pt_lim f x (g x)) (hm : IsMonotoneOn C g)
    : IsConvexOn C f.
  Proof. exact (convex_of_supported C hC f g (supported_of_deriv_monotone C hC f g hd hm)). Qed.

  (** * 3. A non-negative second derivative gives convexity *)

  Theorem deriv_monotone_of_second_nonneg (C : R -> HProp) (hC : IsConvexSet C) (g g2 : R -> R)
    (hd2 : forall x, C x -> derivable_pt_lim g x (g2 x)) (hn : forall x, C x -> 0 ≤ g2 x)
    : IsMonotoneOn C g.
  Proof.
    intros x y cx cy xy.
    pose (cz := fun z (p : x ≤ z) (q : z ≤ y) => convex_between C hC x y z cx cy p q).
    exact (derive_increasing_interv g x y
             (fun z p q => derivable_continuous_pt _ _ _ (hd2 z (cz z p q)))
             (fun z p q => let cz' := cz z (Rlt_le_incl _ _ p) (Rlt_le_incl _ _ q)
                           in (g2 z; (hd2 z cz', hn z cz')))
             x y (Rle_refl _) (Rle_refl _) xy).
  Qed.

  Theorem convex_of_second_nonneg (C : R -> HProp) (hC : IsConvexSet C) (f g g2 : R -> R)
    (hd : forall x, C x -> derivable_pt_lim f x (g x))
    (hd2 : forall x, C x -> derivable_pt_lim g x (g2 x)) (hn : forall x, C x -> 0 ≤ g2 x)
    : IsConvexOn C f.
  Proof.
    exact (convex_of_deriv_monotone C hC f g hd
             (deriv_monotone_of_second_nonneg C hC g g2 hd2 hn)).
  Qed.

End Conditions.

(** * 4. The converse *)

(** A derivative monotone on [C], where [C] contains [x + t] for [t] in
    [(0, 1]], has a non-negative derivative at [x]. *)
Lemma second_nonneg_of_monotone (C : R -> HProp) (g : R -> R) (hm : IsMonotoneOn C g)
  (x l : R) (cx : C x) (hr : forall t, 0 < t -> t ≤ 1 -> C (x + t))
  (hd : derivable_pt_lim g x l)
  : 0 ≤ l.
Proof.
  refine (Rle_rewrite_l Ropp_0 (Rle_rewrite_r (Ropp_involutive l)
            (Ropp_le_contravar _ _ (limit_le_right _ _ 0 (limit_opp _ _ _ hd) _)))).
  intros t pt t1.
  refine (Ropp_le_0 _ (Rmult_le_pos _ _ (Rle_sub_nonneg _ _ _) (Rlt_le_incl _ _ (Rinv_pos _ pt)))).
  exact (hm x (x + t) cx (hr t pt t1) (Rlt_le_incl _ _ (Rlt_plus_pos x t pt))).
Qed.

Theorem second_nonneg_of_convex (C : R -> HProp) (f g : R -> R) (hf : IsConvexOn C f)
  (hd : forall x, C x -> derivable_pt_lim f x (g x))
  (x l : R) (cx : C x) (hr : forall t, 0 < t -> t ≤ 1 -> C (x + t))
  (hd2 : derivable_pt_lim g x l)
  : 0 ≤ l.
Proof.
  exact (second_nonneg_of_monotone C g (deriv_monotone_of_convex C f g hf hd) x l cx hr hd2).
Qed.

(** On the whole line, convexity and a non-negative second derivative
    agree. *)
Theorem convex_iff_second_nonneg `{ExcludedMiddle} (f g g2 : R -> R)
  (hd : forall x, derivable_pt_lim f x (g x)) (hd2 : forall x, derivable_pt_lim g x (g2 x))
  : IsConvexOn ⊤ f <-> (forall x, 0 ≤ g2 x).
Proof.
  split.
  - intros hf x.
    exact (second_nonneg_of_convex ⊤ f g hf (fun x _ => hd x) x (g2 x) tt (fun _ _ _ => tt)
             (hd2 x)).
  - intro hn.
    exact (convex_of_second_nonneg ⊤ convex_top f g g2 (fun x _ => hd x) (fun x _ => hd2 x)
             (fun x _ => hn x)).
Qed.

(** * 5. The exponential *)

(** The tangent of [exp] at [x] lies below it, from the stub axioms:
    [exp y = exp x * exp (y - x)] and [1 + (y - x) ≤ exp (y - x)]. *)
Lemma exp_tangent (x y : R) : exp x + exp x * (y - x) ≤ exp y.
Proof.
  refine (Rle_rewrite_l _ (Rle_rewrite_r _
            (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos x)) (exp_ineq1_le (y - x))))).
  - ring_paths.
  - refine ((exp_plus _ _)^ @ ap exp _). ring_paths.
Qed.

(** So [exp] is convex, without [ExcludedMiddle]. *)
Theorem convex_exp : IsConvexOn ⊤ exp.
Proof. exact (convex_of_supported ⊤ convex_top exp exp (fun x y _ _ => exp_tangent x y)). Qed.

(** The second-order condition gives the same, from [exp' = exp > 0]. *)
Example convex_exp_second `{ExcludedMiddle} : IsConvexOn ⊤ exp
  := convex_of_second_nonneg ⊤ convex_top exp exp exp
       (fun x _ => derivable_pt_lim_exp x) (fun x _ => derivable_pt_lim_exp x)
       (fun x _ => Rlt_le_incl _ _ (exp_pos x)).
