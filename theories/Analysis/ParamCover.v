(** The tube lemma on a closed interval, under [ExcludedMiddle]. Let
    [G y d] be a property of a point [y] and a radius [d], kept when the
    radius shrinks. If near every point [c] of [a, b] one radius serves
    for all points, then one radius serves on all of [a, b]: the
    supremum [c] of the points [x] up to which one radius serves on
    [a, x] is [b], since near [c] some radius serves, a point [x] past
    [c - r] has a radius, and the smaller of the two serves up to
    [min b (c + r / 2)]. This is the compactness that parametric
    integrals need, a strip around a segment in place of a rectangle.

    Original; the supremum argument is the one of Analysis/IntervalCover
    with radii in place of bounds, written fresh.

    Contents:
    1. The tube lemma

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax Dist Completeness.
From Quince.Analysis Require Import Sequences IntervalCover.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The tube lemma *)

Section Tube.

  Context (G : R -> R -> Type)
    (Gmono : forall y d e, 0 < e -> e ≤ d -> G y d -> G y e).

  (** One radius serves on [a, x]. *)
  Definition radius_upto (a x : R) : Type
    := merely {d : R & prod (0 < d) (forall y, a ≤ y -> y ≤ x -> G y d)}.

  Definition tube_upto (a b : R) (x : R) : HProp
    := Build_HProp (prod (prod (a ≤ x) (x ≤ b)) (radius_upto a x)).

  Theorem tube_cover (a b : R) (hab : a ≤ b)
    (local : forall c, a ≤ c -> c ≤ b
             -> merely {r : R & prod (0 < r)
                  {d : R & prod (0 < d) (forall y, Rdist y c < r -> G y d)}})
    : radius_upto a b.
  Proof.
    set (S := tube_upto a b).
    assert (Sa : S a).
    { refine ((Rle_refl a, hab), _).
      refine (Trunc_functor (-1) _ (local a (Rle_refl a) hab)). intros [r [pr [d [pd hd]]]].
      exists d. refine (pd, fun y h1 h2 => hd y _).
      destruct (Rle_antisym _ _ h2 h1). exact (Rlt_rewrite_l (Rdist_eq y)^ pr). }
    assert (hb : bound S) by exact (tr (b; fun x sx => snd (fst sx))).
    destruct (completeness S hb (tr (a; Sa))) as [c [ub least]].
    pose proof (ub a Sa) as ac.
    pose proof (least b (fun x sx => snd (fst sx))) as cb.
    refine (Trunc_rec _ (local c ac cb)). intros [r [pr [d1 [pd1 hd1]]]].
    pose proof (Rhalf_pos r pr) as pr2.
    refine (Trunc_rec _ (lub_approx S c r (ub, least) pr)). intros [x [[[ax xb] Sx] cx]].
    refine (Trunc_rec _ Sx). intros [d0 [pd0 hd0]].
    set (t := Rmin b (c + r / 2)).
    assert (ct : c < c + r / 2) by exact (Rlt_plus_pos c _ pr2).
    assert (St : S t).
    { refine ((Rmin_glb _ _ _ hab (Rle_trans _ _ _ ac (Rlt_le_incl _ _ ct)), Rmin_l _ _), _).
      apply tr. exists (Rmin d0 d1). refine (Rmin_pos _ _ pd0 pd1, fun y h1 h2 => _).
      destruct (Rle_lt_dec y x) as [yx | xy].
      - exact (Gmono _ _ _ (Rmin_pos _ _ pd0 pd1) (Rmin_l _ _) (hd0 y h1 yx)).
      - refine (Gmono _ _ _ (Rmin_pos _ _ pd0 pd1) (Rmin_r _ _) (hd1 y _)).
        apply Rdist_lt_of_bounds.
        + exact (Rlt_trans _ _ _ cx xy).
        + refine (Rle_lt_trans _ _ _ (Rle_trans _ _ _ h2 (Rmin_r _ _)) _).
          refine (Rlt_rewrite_r _ (Rplus_lt_compat_l c _ _ (Rlt_rewrite_r (Rhalf_sum r)
                    (Rlt_plus_pos (r / 2) _ pr2)))). cring_paths. }
    pose proof (ub t St) as tc.
    destruct (Rle_lt_dec b (c + r / 2)) as [h | h].
    - exact (snd (transport S (Rmin_left b _ h) St)).
    - refine (Empty_rec (Rlt_not_le _ _ ct (transport (fun w => w ≤ c) _ tc))).
      exact (Rmin_right b _ (Rlt_le_incl _ _ h)).
  Qed.

End Tube.

Example radius_upto_unfold (G : R -> R -> Type) (a x : R)
  : radius_upto G a x = merely {d : R & prod (0 < d) (forall y, a ≤ y -> y ≤ x -> G y d)}
  := idpath.

Example tube_upto_unfold (G : R -> R -> Type) (a b x : R)
  : tube_upto G a b x = Build_HProp (prod (prod (a ≤ x) (x ≤ b)) (radius_upto G a x))
  := idpath.

End Classical.
