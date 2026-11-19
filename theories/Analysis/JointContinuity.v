(** The algebra of joint continuity for functions of two variables.
    A property holds near [(t0, x0)] when it holds on a square around
    the point; joint continuity of [f] at [(t0, x0)] says that for every
    [eps] its values are within [eps] of [f t0 x0] near the point. The
    two projections and the constants are jointly continuous; sums,
    scalar multiples and products of jointly continuous functions are,
    by the bounds of LimitAlgebra; so is a function of one variable
    continuous at [f t0 x0] composed with [f].

    Original; the proofs follow those of Analysis/FunctionLimits with a
    square in place of an interval.

    Contents:
    1. Squares around a point
    2. Projections and constants
    3. Sums and products
    4. Composition

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax Abs AbsTriangle Dist.
From Quince.Analysis Require Import Sequences LimitAlgebra FunctionLimits Continuity
  ParamContinuity.
Local Open Scope hierarchy_scope.

(** * 1. Squares around a point *)

Definition near2 `{lem : ExcludedMiddle} `{ua : Univalence} (t0 x0 : R) (P : R -> R -> Type) : Type
  := merely {r : R & prod (0 < r) (forall t x, Rdist t t0 < r -> Rdist x x0 < r -> P t x)}.

Example near2_true `{lem : ExcludedMiddle} `{ua : Univalence}
  (t0 x0 : R) : near2 t0 x0 (fun _ _ => Unit)
  := tr (1; (Rlt_0_1, fun _ _ _ _ => tt)).

Lemma near2_mono `{lem : ExcludedMiddle} `{ua : Univalence}
  (t0 x0 : R) (P Q : R -> R -> Type) (h : forall t x, P t x -> Q t x)
  : near2 t0 x0 P -> near2 t0 x0 Q.
Proof.
  refine (Trunc_functor (-1) _). intros [r [pr hr]].
  exists r. exact (pr, fun t x h1 h2 => h t x (hr t x h1 h2)).
Qed.

Lemma near2_and `{lem : ExcludedMiddle} `{ua : Univalence} (t0 x0 : R) (P Q : R -> R -> Type)
  : near2 t0 x0 P -> near2 t0 x0 Q -> near2 t0 x0 (fun t x => P t x * Q t x)%type.
Proof.
  intros HP HQ.
  refine (Trunc_rec _ HP). intros [r1 [p1 h1]].
  refine (Trunc_functor (-1) _ HQ). intros [r2 [p2 h2]].
  exists (Rmin r1 r2). refine (Rmin_pos _ _ p1 p2, fun t x k1 k2 => (_, _)).
  - exact (h1 t x (Rlt_le_trans _ _ _ k1 (Rmin_l _ _)) (Rlt_le_trans _ _ _ k2 (Rmin_l _ _))).
  - exact (h2 t x (Rlt_le_trans _ _ _ k1 (Rmin_r _ _)) (Rlt_le_trans _ _ _ k2 (Rmin_r _ _))).
Qed.

Example cont2_near2 `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R -> R) (t0 x0 : R) (hf : cont2_at f t0 x0) (eps : R) (he : 0 < eps)
  : near2 t0 x0 (fun t x => Rdist (f t x) (f t0 x0) < eps) := hf eps he.

(** * 2. Projections and constants *)

Lemma cont2_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (k t0 x0 : R) : cont2_at (fun _ _ => k) t0 x0.
Proof. exact (cont2_at_const k t0 x0). Qed.

Lemma cont2_fst `{lem : ExcludedMiddle} `{ua : Univalence}
  (t0 x0 : R) : cont2_at (fun t _ => t) t0 x0.
Proof. intros eps he. apply tr. exists eps. exact (he, fun t x h _ => h). Qed.

Lemma cont2_snd `{lem : ExcludedMiddle} `{ua : Univalence}
  (t0 x0 : R) : cont2_at (fun _ x => x) t0 x0.
Proof. intros eps he. apply tr. exists eps. exact (he, fun t x _ h => h). Qed.

(** * 3. Sums and products *)

Lemma cont2_plus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R -> R) (t0 x0 : R)
  : cont2_at f t0 x0 -> cont2_at g t0 x0 -> cont2_at (fun t x => f t x + g t x) t0 x0.
Proof.
  intros hf hg eps he.
  refine (near2_mono _ _ _ _ (fun t x H => _)
            (near2_and _ _ _ _ (hf (eps / 2) (Rhalf_pos eps he)) (hg (eps / 2) (Rhalf_pos eps he)))).
  refine (Rle_lt_trans _ _ _ (Rdist_plus _ _ _ _) _).
  exact (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_lt_compat _ _ _ _ (fst H) (snd H))).
Qed.

Lemma cont2_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R -> R) (t0 x0 : R) (hf : cont2_at f t0 x0)
  : near2 t0 x0 (fun t x => Rabs (f t x) ≤ Rabs (f t0 x0) + 1).
Proof.
  refine (near2_mono _ _ _ _ (fun t x H => _) (hf 1 Rlt_0_1)).
  apply Rlt_le_incl.
  refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rplus_lt_compat_r _ _ (Rabs (f t0 x0))
            (Rle_lt_trans _ _ _ (Rabs_triang_inv (f t x) (f t0 x0)) H)))); cring_paths.
Qed.

Lemma cont2_mult `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R -> R) (t0 x0 : R)
  : cont2_at f t0 x0 -> cont2_at g t0 x0 -> cont2_at (fun t x => f t x * g t x) t0 x0.
Proof.
  intros hf hg eps he.
  pose proof (Rabs_plus_1_pos (f t0 x0)) as HM. pose proof (Rabs_plus_1_pos (g t0 x0)) as HN.
  refine (near2_mono _ _ _ _ (fun t x H => _)
            (near2_and _ _ _ _ (cont2_bounded f t0 x0 hf)
               (near2_and _ _ _ _ (hg _ (Rdiv_pos _ _ (Rhalf_pos eps he) HM))
                  (hf _ (Rdiv_pos _ _ (Rhalf_pos eps he) HN))))).
  destruct H as [Hb [H1 H2]].
  refine (Rle_lt_trans _ _ _ (Rdist_mult_bound (f t x) (g t x) (f t0 x0) (g t0 x0)) _).
  refine (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_lt_compat _ _ _ _ _ _)).
  - exact (Rmult_bound_lt _ _ _ _ HM Hb (Rdist_pos _ _) H1).
  - exact (Rmult_bound_lt _ _ _ _ HN (Rlt_le_incl _ _ (Rlt_plus_pos _ _ Rlt_0_1))
             (Rdist_pos _ _) H2).
Qed.

Lemma cont2_scal `{lem : ExcludedMiddle} `{ua : Univalence} (k : R) (f : R -> R -> R) (t0 x0 : R)
  : cont2_at f t0 x0 -> cont2_at (fun t x => k * f t x) t0 x0.
Proof. exact (cont2_mult _ f t0 x0 (cont2_const k t0 x0)). Qed.

(** * 4. Composition *)

Lemma cont2_comp `{lem : ExcludedMiddle} `{ua : Univalence}
  (phi : R -> R) (f : R -> R -> R) (t0 x0 : R)
  : cont2_at f t0 x0 -> continuity_pt phi (f t0 x0) -> cont2_at (fun t x => phi (f t x)) t0 x0.
Proof.
  intros hf hphi eps he.
  refine (Trunc_rec _ (continuity_pt_full phi _ hphi eps he)). intros [d [pd hd]].
  exact (near2_mono _ _ _ _ (fun t x H => hd _ H) (hf d pd)).
Qed.

Lemma cont2_opp `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R -> R) (t0 x0 : R)
  : cont2_at f t0 x0 -> cont2_at (fun t x => - f t x) t0 x0.
Proof.
  intro hf. exact (cont2_comp (fun y => - y) f t0 x0 hf (continuity_pt_opp _ _ (continuity_pt_id _))).
Qed.
