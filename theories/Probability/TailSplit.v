(** Two pointwise bounds that split a term at a level [ε > 0], for
    Stein's bound under Lindeberg's condition (LindebergBound). With
    [abs_exceeds f ε] the event [|f| > ε]:
    [|y| ≤ ε + y² 1[|y| > ε] / ε] ([abs_le_tail]); and for [g] with
    derivatives [g'], [g''] bounded by [B₁], [B₂], the Taylor
    remainder [r = g (w + t) - g w - g' (w) t] has
    [|t r| ≤ B₂ ε t² / 2 + 2 B₁ t² I] for any [I ≥ 0] that is [1] where
    [|t| > ε] ([taylor_remainder_split]), from [|t r| ≤ |g''| ε t² / 2]
    where [|t| ≤ ε] and [|t r| ≤ 2 |g'| t²] where [|t| > ε].

    Original. Split from LindebergBound (fix S6-21, 2026-10-23).

    Contents:
    1. The event [|f| > ε]
    2. The bounds
    3. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Measure Require Import IndicatorReal.
From Quince.Analysis Require Import Derivatives DerivativeBound.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The event [|f| > ε] *)

(** The event [|f| > ε]. *)
Definition abs_exceeds {X : Type} (f : X -> R) (eps : R) : X -> HProp
  := fun x => Build_HProp (eps < Rabs (f x)).

(** * 2. The bounds *)

Section Bounds.

  Context {X : Type}.

  (** [|y| ≤ ε + y² 1[|y| > ε] / ε]. *)
  Lemma abs_le_tail (f : X -> R) (eps : R) (he : 0 < eps) (x : X)
    : Rabs (f x) ≤ eps + / eps * (f x * f x * rind (abs_exceeds f eps) x).
  Proof.
    assert (sq : f x * f x = Rabs (f x) * Rabs (f x))
      by (rewrite <- Rabs_mult; symmetry; exact (Rabs_pos_eq _ (Rle_0_sqr _))).
    pose proof (Rinv_pos _ he) as ie.
    destruct (Rle_lt_dec (Rabs (f x)) eps) as [a | a].
    - pose proof (Rmult_le_pos _ _ (Rle_0_sqr (f x)) (rind_nonneg (abs_exceeds f eps) x)) as p.
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ ie) p). linarith.
    - rewrite (rind_in _ x a), sq.
      assert (d : 0 ≤ Rabs (f x) - eps) by linarith.
      pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rabs_pos (f x)) d) (Rlt_le_incl _ _ ie)) as p.
      assert (e : / eps * (Rabs (f x) * Rabs (f x) * 1)
                  = Rabs (f x) + Rabs (f x) * (Rabs (f x) - eps) * / eps)
        by (cfield_paths; apply Rlt_neq; exact he).
      rewrite e. linarith.
  Qed.

  (** The remainder of Taylor's bound, split at [ε]. *)
  Lemma taylor_remainder_split (g g1 g2 : R -> R) (B1 B2 : R)
    (hd0 : forall w, derivable_pt_lim g w (g1 w)) (hd1 : forall w, derivable_pt_lim g1 w (g2 w))
    (b1 : forall w, Rabs (g1 w) ≤ B1) (b2 : forall w, Rabs (g2 w) ≤ B2)
    (eps : R) (he : 0 < eps) (w t I : R) (hI : eps < Rabs t -> I = 1) (hI0 : 0 ≤ I)
    : Rabs (t * (g (w + t) - g w - g1 w * t)) ≤ B2 * eps / 2 * (t * t) + 2 * B1 * (t * t * I).
  Proof.
    assert (B1p : 0 ≤ B1) by exact (Rle_trans _ _ _ (Rabs_pos _) (b1 0)).
    assert (B2p : 0 ≤ B2) by exact (Rle_trans _ _ _ (Rabs_pos _) (b2 0)).
    assert (sq : t * t = Rabs t * Rabs t)
      by (rewrite <- Rabs_mult; symmetry; exact (Rabs_pos_eq _ (Rle_0_sqr _))).
    pose proof (taylor1_bound g g1 g2 B2 hd0 hd1 b2 w t) as tb.
    rewrite Rabs_mult.
    pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) B1p)
                                    (Rle_0_sqr t)) hI0) as p0.
    assert (e0 : 2 * B1 * (t * t * I) = 2 * B1 * (t * t) * I) by cring_paths.
    destruct (Rle_lt_dec (Rabs t) eps) as [a | a].
    - pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos t) tb) as c1.
      assert (q : 0 ≤ B2 * (t * t) / 2)
        by (apply Rmult_le_pos; [exact (Rmult_le_pos _ _ B2p (Rle_0_sqr t))
                                | exact (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))]).
      pose proof (Rmult_le_compat_r _ _ _ q a) as c2.
      assert (e : eps * (B2 * (t * t) / 2) = B2 * eps / 2 * (t * t)) by cring_paths.
      rewrite e in c2. rewrite e0. linarith.
    - rewrite (hI a).
      pose proof (abs_increment_le g g1 B1 hd0 b1 w (w + t)) as ai.
      assert (e1 : w + t - w = t) by cring_paths. rewrite e1 in ai.
      pose proof (Rabs_triang (g (w + t) - g w) (- (g1 w * t))) as tr.
      rewrite Rabs_Ropp, Rabs_mult in tr.
      pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos t) (b1 w)) as c3.
      assert (e4 : 2 * B1 * Rabs t = B1 * Rabs t + B1 * Rabs t) by cring_paths.
      assert (r : Rabs (g (w + t) - g w - g1 w * t) ≤ 2 * B1 * Rabs t) by (rewrite e4; linarith).
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos t) r) as c4.
      assert (e3 : Rabs t * (2 * B1 * Rabs t) = 2 * B1 * (t * t * 1)) by (rewrite sq; cring_paths).
      rewrite e3 in c4.
      assert (q : 0 ≤ B2 * eps / 2 * (t * t))
        by (apply Rmult_le_pos; [apply Rmult_le_pos; [exact (Rmult_le_pos _ _ B2p (Rlt_le_incl _ _ he))
                                                     | exact (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))]
                                | exact (Rle_0_sqr t)]).
      linarith.
  Qed.

End Bounds.

(** * 3. Examples *)

(** The zero variable never exceeds a level [ε ≥ 0]. *)
Example rind_exceeds_zero {X : Type} (eps : R) (he : 0 ≤ eps) (x : X)
  : rind (abs_exceeds (fun _ : X => 0) eps) x = 0.
Proof. apply rind_out. intro a. change (eps < Rabs 0) in a. rewrite Rabs_R0 in a.
  exact (Rlt_not_le _ _ a he). Qed.

End Classical.
