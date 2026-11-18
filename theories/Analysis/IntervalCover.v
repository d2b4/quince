(** From local to global bounds on a closed interval. Under
    [ExcludedMiddle], a least upper bound of a predicate is approached
    by elements of the predicate. If, near every point of [a, b], [f] is
    bounded by some bound of a class [P] closed under maximum, then [f]
    is bounded on all of [a, b] by a bound in [P]: the supremum of the
    points up to which such a bound exists must be [b], and [b] itself
    is such a point. With [P] trivial this gives boundedness of
    continuous functions; with [P] the bounds below a given value it
    gives that the supremum of a continuous function is attained.

    Original; the covering argument is the textbook supremum proof of
    the boundedness theorem, written fresh against Reals/Completeness.

    Contents:
    1. Least upper bounds are approached
    2. Local bounds give a global bound

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax Dist Completeness.
From Quince.Analysis Require Import Sequences.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Section Cover.

  (** * 1. Least upper bounds are approached *)

  Lemma lub_approx (E : R -> HProp) (l : R) (eps : R)
    : is_lub E l -> 0 < eps -> merely {x : R & prod (E x) (l - eps < x)}.
  Proof.
    intros [ub least] he.
    destruct (LEM (merely {x : R & prod (E x) (l - eps < x)}) _) as [y | n]; [exact y |].
    assert (le : l - eps < l).
    { refine (Rlt_rewrite_r _ (Rlt_plus_pos (l - eps) eps he)). cring_paths. }
    refine (Empty_rec (Rlt_not_le _ _ le (least (l - eps) _))).
    intros x ex. destruct (Rle_lt_dec x (l - eps)) as [h | h]; [exact h |].
    exact (Empty_rec (n (tr (x; (ex, h))))).
  Qed.

  (** * 2. Local bounds give a global bound *)

  Definition bounded_by (P : R -> Type) (f : R -> R) (a x : R) : Type
    := merely {B : R & prod (P B) (forall y, a ≤ y -> y ≤ x -> f y ≤ B)}.

  Definition covered (P : R -> Type) (f : R -> R) (a b : R) (x : R) : HProp
    := Build_HProp (prod (prod (a ≤ x) (x ≤ b)) (bounded_by P f a x)).

  Example covered_unfold (P : R -> Type) (f : R -> R) (a b x : R)
    : covered P f a b x = Build_HProp (prod (prod (a ≤ x) (x ≤ b)) (bounded_by P f a x))
    := idpath.

  Theorem interval_cover (P : R -> Type) (f : R -> R) (a b : R)
    (Pmax : forall u v, P u -> P v -> P (Rmax u v)) (hab : a ≤ b)
    (local : forall c, a ≤ c -> c ≤ b
             -> merely {d : R & prod (0 < d)
                  {B : R & prod (P B) (forall y, Rdist y c < d -> f y ≤ B)}})
    : bounded_by P f a b.
  Proof.
    set (S := covered P f a b).
    assert (Sa : S a).
    { refine ((Rle_refl a, hab), _).
      refine (Trunc_functor (-1) _ (local a (Rle_refl a) hab)). intros [d [pd [B [PB hB]]]].
      exists B. refine (PB, fun y h1 h2 => hB y _).
      destruct (Rle_antisym _ _ h2 h1). exact (Rlt_rewrite_l (Rdist_eq y)^ pd). }
    assert (hb : bound S) by exact (tr (b; fun x sx => snd (fst sx))).
    destruct (completeness S hb (tr (a; Sa))) as [c [ub least]].
    pose proof (ub a Sa) as ac.
    pose proof (least b (fun x sx => snd (fst sx))) as cb.
    refine (Trunc_rec _ (local c ac cb)). intros [d [pd [B1 [PB1 hB1]]]].
    pose proof (Rhalf_pos d pd) as pd2.
    refine (Trunc_rec _ (lub_approx S c d (ub, least) pd)). intros [x [[[ax xb] Sx] cx]].
    refine (Trunc_rec _ Sx). intros [B0 [PB0 hB0]].
    set (t := Rmin b (c + d / 2)).
    assert (ct : c < c + d / 2) by exact (Rlt_plus_pos c _ pd2).
    assert (St : S t).
    { refine ((Rmin_glb _ _ _ hab (Rle_trans _ _ _ ac (Rlt_le_incl _ _ ct)), Rmin_l _ _), _).
      apply tr. exists (Rmax B0 B1). refine (Pmax _ _ PB0 PB1, fun y h1 h2 => _).
      destruct (Rle_lt_dec y x) as [yx | xy].
      - exact (Rle_trans _ _ _ (hB0 y h1 yx) (Rmax_l _ _)).
      - refine (Rle_trans _ _ _ (hB1 y _) (Rmax_r _ _)).
        apply Rdist_lt_of_bounds.
        + exact (Rlt_trans _ _ _ cx xy).
        + refine (Rle_lt_trans _ _ _ (Rle_trans _ _ _ h2 (Rmin_r _ _)) _).
          refine (Rlt_rewrite_r _ (Rplus_lt_compat_l c _ _ (Rlt_rewrite_r (Rhalf_sum d)
                    (Rlt_plus_pos (d / 2) _ pd2)))). cring_paths. }
    pose proof (ub t St) as tc.
    destruct (Rle_lt_dec b (c + d / 2)) as [h | h].
    - exact (snd (transport S (Rmin_left b _ h) St)).
    - refine (Empty_rec (Rlt_not_le _ _ ct (transport (fun w => w ≤ c) _ tc))).
      exact (Rmin_right b _ (Rlt_le_incl _ _ h)).
  Qed.

End Cover.

End Classical.
