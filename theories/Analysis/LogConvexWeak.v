(** Weakly log-convex functions, and limits with convergent logarithms.
    [f] is midpoint convex on [C] ([IsMidpointConvexOn]) when
    [f ((x + y) / 2) ≤ (f x + f y) / 2] for [x, y] in [C], and weakly
    log-convex ([IsWeaklyLogConvexOn]) when it is positive on [C] and
    [ln ∘ f] is midpoint convex there. A convex function is midpoint
    convex, so a log-convex function is weakly log-convex. On a convex
    [C], a product of weakly log-convex functions is weakly log-convex
    ([weakly_log_convex_mult]), and so is a pointwise limit of weakly
    log-convex functions that is positive on [C]
    ([weakly_log_convex_limit]). In place of the limit's positivity it
    is enough that the logarithms of the terms converge at each point:
    then the limit is [exp] of their limit, so positive, and log-convex
    ([log_convex_limit_ln]) or weakly log-convex
    ([weakly_log_convex_limit_ln]) with the terms. None of these needs
    [ExcludedMiddle], which LogConvex's [log_convex_limit] assumes.

    Original; the definitions and the statements are E. Artin, The
    Gamma Function, transl. M. Butler (Holt, Rinehart and Winston,
    1964), p. 4 (the inequality (1.7)), p. 5 (weak convexity) and p. 7 (weak
    log-convexity, Theorem 1.6 and the remark after it on convergent
    logarithms), read on the rendered pages. Artin works on an interval;
    here [C] is any convex set. Theorem 1.6's statements for log-convex
    functions are LogConvex's [log_convex_mult] and [log_convex_limit].

    Contents:
    1. Midpoint convexity
    2. Weakly log-convex functions and products
    3. Limits

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Algebra Require Import Module Convex.
From Quince.Analysis Require Import Exp ExpDerivative Ln LnDerivative Sequences LimitAlgebra
  LimitOrder Continuity ConvexFunction LogConvex.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Midpoint convexity *)

(** Artin's weak convexity, his inequality (1.7). *)
Definition IsMidpointConvexOn `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (f : R -> R) : Type
  := forall x y, C x -> C y -> f ((x + y) / 2) ≤ (f x + f y) / 2.

(** The identity is midpoint convex, with equality. *)
Example midpoint_convex_id `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsMidpointConvexOn ⊤ (fun x => x).
Proof. intros x y _ _. exact (Rle_refl _). Qed.

Lemma inv_two_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} : 0 ≤ / (2 : R).
Proof. exact (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2)). Qed.

Lemma inv_two_le_one `{lem : ExcludedMiddle} `{ua : Univalence} : / (2 : R) ≤ 1.
Proof.
  pose proof (Rinv_pos _ Rlt_0_2).
  assert (e : / (2 : R) + / 2 = 1) by (cfield_paths; apply Rlt_neq; exact Rlt_0_2).
  linarith.
Qed.

(** The midpoint as a convex combination with weight [1 / 2]. *)
Lemma midpoint_half `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : (x + y) / 2 = / 2 * x + (1 - / 2) * y.
Proof. cfield_paths; apply Rlt_neq; exact Rlt_0_2. Qed.

(** A convex set holds the midpoint of two of its points. *)
Lemma convex_mid `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (hC : IsConvex R C) (x y : R) (hx : C x) (hy : C y)
  : C ((x + y) / 2).
Proof. rewrite midpoint_half. exact (hC x y (/ 2) hx hy inv_two_nonneg inv_two_le_one). Qed.

(** A convex function is midpoint convex. *)
Lemma midpoint_convex_of_convex `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (f : R -> R) (hf : IsConvexOn C f)
  : IsMidpointConvexOn C f.
Proof.
  intros x y hx hy.
  pose proof (convex_on_at hf x y (/ 2) hx hy inv_two_nonneg inv_two_le_one) as h.
  rewrite <- midpoint_half in h.
  refine (Rle_rewrite_r _ h). cfield_paths; apply Rlt_neq; exact Rlt_0_2.
Qed.

(** The midpoint convex functions are closed under sums. *)
Lemma midpoint_convex_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (f g : R -> R)
  (hf : IsMidpointConvexOn C f) (hg : IsMidpointConvexOn C g)
  : IsMidpointConvexOn C (fun x => f x + g x).
Proof.
  intros x y hx hy. pose proof (hf x y hx hy). pose proof (hg x y hx hy).
  assert (e : (f x + g x + (f y + g y)) / 2 = (f x + f y) / 2 + (g x + g y) / 2)
    by (cfield_paths; apply Rlt_neq; exact Rlt_0_2).
  rewrite e. linarith.
Qed.

(** And under pointwise limits on a set closed under midpoints. *)
Lemma midpoint_convex_limit `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (gs : nat -> R -> R) (g : R -> R)
  (hgs : forall n, IsMidpointConvexOn C (gs n))
  (hcv : forall x, C x -> Un_cv (fun n => gs n x) (g x))
  (hC : forall x y, C x -> C y -> C ((x + y) / 2))
  : IsMidpointConvexOn C g.
Proof.
  intros x y hx hy.
  refine (Un_cv_le (fun n => gs n ((x + y) / 2)) (fun n => (gs n x + gs n y) / 2) _ _
            (hcv _ (hC x y hx hy)) _ (fun n => hgs n x y hx hy)).
  pose proof (CV_scal (/ 2) _ _ (CV_plus _ _ _ _ (hcv x hx) (hcv y hy))) as h.
  assert (e : forall a b : R, / 2 * (a + b) = (a + b) / 2) by (intros; cfield_paths; apply Rlt_neq; exact Rlt_0_2).
  rewrite e in h. exact (Un_cv_ext _ _ _ (fun n => e _ _) h).
Qed.

(** * 2. Weakly log-convex functions and products *)

(** Artin's weak log-convexity: positive, with [ln ∘ f] midpoint convex. *)
Definition IsWeaklyLogConvexOn `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (f : R -> R) : Type
  := (forall x, C x -> 0 < f x) * IsMidpointConvexOn C (fun x => ln (f x)).

(** [exp] is weakly log-convex on the line. *)
Example weakly_log_convex_exp `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsWeaklyLogConvexOn ⊤ exp.
Proof.
  refine (fun x _ => exp_pos x, fun x y _ _ => _).
  rewrite !ln_exp. exact (Rle_refl _).
Qed.

Lemma weakly_log_convex_of_log_convex `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (f : R -> R) (hf : IsLogConvexOn C f)
  : IsWeaklyLogConvexOn C f.
Proof. exact (fst hf, midpoint_convex_of_convex C _ (snd hf)). Qed.

(** Artin's Theorem 1.6, first part, for weakly log-convex functions. *)
Theorem weakly_log_convex_mult `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (hC : IsConvex R C) (f g : R -> R)
  (hf : IsWeaklyLogConvexOn C f) (hg : IsWeaklyLogConvexOn C g)
  : IsWeaklyLogConvexOn C (fun x => f x * g x).
Proof.
  refine (fun x h => Rmult_lt_0_compat _ _ (fst hf x h) (fst hg x h), fun x y hx hy => _).
  pose proof (convex_mid C hC x y hx hy) as hm.
  pose proof (midpoint_convex_plus C _ _ (snd hf) (snd hg) x y hx hy) as h. cbn beta in h.
  rewrite (ln_mult _ _ (fst hf _ hm) (fst hg _ hm)), (ln_mult _ _ (fst hf _ hx) (fst hg _ hx)),
    (ln_mult _ _ (fst hf _ hy) (fst hg _ hy)).
  refine (Rle_rewrite_r _ h). apply ap. cring_paths.
Qed.

(** * 3. Limits *)

(** Artin's Theorem 1.6, second part, for weakly log-convex functions:
    a pointwise limit of weakly log-convex functions, positive on [C],
    is weakly log-convex. *)
Theorem weakly_log_convex_limit `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (hC : IsConvex R C) (fs : nat -> R -> R)
  (f : R -> R) (hfs : forall n, IsWeaklyLogConvexOn C (fs n))
  (hcv : forall x, C x -> Un_cv (fun n => fs n x) (f x)) (hpos : forall x, C x -> 0 < f x)
  : IsWeaklyLogConvexOn C f.
Proof.
  refine (hpos, midpoint_convex_limit C (fun n x => ln (fs n x)) _ (fun n => snd (hfs n))
                  (fun x hx => _) (convex_mid C hC)).
  exact (continuity_seq ln _ (f x) (continuity_ln _ (hpos x hx)) (hcv x hx)).
Qed.

(** When the logarithms of positive terms converge to [l], the terms
    converge to [exp l]; so a limit of the terms is [exp l]. *)
Lemma limit_of_ln_limit `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> R) (v l : R) (hu : forall n, 0 < u n) (hv : Un_cv u v)
  (hl : Un_cv (fun n => ln (u n)) l)
  : v = exp l.
Proof.
  refine (UL_sequence u v (exp l) hv (Un_cv_ext _ _ _ (fun n => _)
                                        (continuity_seq exp _ l (continuity_exp l) hl))).
  exact (exp_ln _ (hu n)).
Qed.

(** So the limit is positive, and its logarithm the logarithms' limit. *)
Lemma ln_of_ln_limit `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (fs : nat -> R -> R) (f : R -> R)
  (hfs : forall n x, C x -> 0 < fs n x) (hcv : forall x, C x -> Un_cv (fun n => fs n x) (f x))
  (hln : forall x, C x -> {l : R & Un_cv (fun n => ln (fs n x)) l})
  (x : R) (hx : C x)
  : (0 < f x) * Un_cv (fun n => ln (fs n x)) (ln (f x)).
Proof.
  pose proof (limit_of_ln_limit _ _ _ (fun n => hfs n x hx) (hcv x hx) (hln x hx).2) as e.
  rewrite e, ln_exp. exact (exp_pos _, (hln x hx).2).
Qed.

(** The remark after Artin's Theorem 1.6: a pointwise limit of
    log-convex functions whose logarithms converge at each point is
    log-convex, with no hypothesis that the limit is positive. *)
Theorem log_convex_limit_ln `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (hC : IsConvex R C) (fs : nat -> R -> R) (f : R -> R)
  (hfs : forall n, IsLogConvexOn C (fs n)) (hcv : forall x, C x -> Un_cv (fun n => fs n x) (f x))
  (hln : forall x, C x -> {l : R & Un_cv (fun n => ln (fs n x)) l})
  : IsLogConvexOn C f.
Proof.
  pose proof (ln_of_ln_limit C fs f (fun n => fst (hfs n)) hcv hln) as h.
  refine (fun x hx => fst (h x hx), convex_on_intro (fun x y t hx hy h0 h1 => _)).
  refine (Un_cv_le (fun n => ln (fs n (t * x + (1 - t) * y)))
            (fun n => t * ln (fs n x) + (1 - t) * ln (fs n y)) _ _
            (snd (h _ (hC x y t hx hy h0 h1)))
            (CV_plus _ _ _ _ (CV_scal t _ _ (snd (h x hx))) (CV_scal (1 - t) _ _ (snd (h y hy))))
            (fun n => _)).
  exact (convex_on_at (snd (hfs n)) x y t hx hy h0 h1).
Qed.

(** The same for weakly log-convex functions. *)
Theorem weakly_log_convex_limit_ln `{lem : ExcludedMiddle} `{ua : Univalence}
  (C : R -> HProp) (hC : IsConvex R C) (fs : nat -> R -> R)
  (f : R -> R) (hfs : forall n, IsWeaklyLogConvexOn C (fs n))
  (hcv : forall x, C x -> Un_cv (fun n => fs n x) (f x))
  (hln : forall x, C x -> {l : R & Un_cv (fun n => ln (fs n x)) l})
  : IsWeaklyLogConvexOn C f.
Proof.
  pose proof (ln_of_ln_limit C fs f (fun n => fst (hfs n)) hcv hln) as h.
  exact (fun x hx => fst (h x hx),
         midpoint_convex_limit C (fun n x => ln (fs n x)) _ (fun n => snd (hfs n))
           (fun x hx => snd (h x hx)) (convex_mid C hC)).
Qed.
