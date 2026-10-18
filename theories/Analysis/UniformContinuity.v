(** Uniform continuity on a closed interval: under [ExcludedMiddle], a
    function continuous at every point of [a, b] is uniformly continuous
    there (Heine-Cantor). For a fixed [eps], the supremum [c] of the
    points [x] up to which one modulus serves on [a, x] is [b]: near
    [c] continuity gives a radius [d], a point [x] past [c - d / 2]
    has a modulus, and the smaller of that modulus and [d / 2] serves
    up to [min b (c + d / 2)], since two points closer than [d / 2] of
    which one lies past [x] are both within [d] of [c].

    Original; the supremum argument is the one of Analysis/IntervalCover
    with moduli in place of bounds, written fresh. The statements
    follow Rocq Stdlib's Rtopology.v ([uniform_continuity]) and
    RiemannInt.v ([Heine_cor2], rocq-stdlib 9.1.0) with the truncated
    existential in place of Stdlib's [exists] and sigma; nothing is
    copied.

    Contents:
    1. Uniform continuity on [a, b]
    2. Extending a modulus past a point
    3. Heine-Cantor

    Layer: Analysis.
    Dependencies: Reals Axioms, Ring, Order, Inequalities, Abs, MinMax,
    Dist, Completeness; Analysis Sequences, Continuity, IntervalCover,
    ExtremeValue; Hierarchy Operations, Notations; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs MinMax Dist Completeness.
From Quince.Analysis Require Import Sequences Continuity IntervalCover ExtremeValue.
Local Open Scope hierarchy_scope.

(** * 1. Uniform continuity on [a, b] *)

(** [d] serves as a modulus for [eps] on [a, x]. *)
Definition modulus_upto (f : R -> R) (a x eps d : R) : Type
  := forall y z, a ≤ y -> y ≤ x -> a ≤ z -> z ≤ x -> Rdist y z < d -> Rdist (f y) (f z) < eps.

Definition uniform_continuity_ab (f : R -> R) (a b : R) : Type
  := forall eps, 0 < eps -> merely {d : R & prod (0 < d) (modulus_upto f a b eps d)}.

Example uniform_continuity_ab_const (c a b : R) : uniform_continuity_ab (fun _ => c) a b.
Proof.
  intros eps he. apply tr. exists 1. refine (Rlt_0_1, fun y z _ _ _ _ _ => _).
  exact (Rlt_rewrite_l (Rdist_eq c)^ he).
Qed.

(** * 2. Extending a modulus past a point *)

Lemma dist_halves (u v w e : R) : Rdist u w < e / 2 -> Rdist v w < e / 2 -> Rdist u v < e.
Proof.
  intros Hu Hv.
  refine (Rle_lt_trans _ _ _ (Rdist_tri u v w) _).
  exact (Rlt_rewrite_r (Rhalf_sum e) (Rplus_lt_compat _ _ _ _ Hu (Rlt_rewrite_l (Rdist_sym _ _) Hv))).
Qed.

Lemma dist_past (c d x w t : R) : c - d / 2 < x -> x < w -> w ≤ t -> t ≤ c + d / 2
  -> Rdist w c ≤ d / 2.
Proof.
  intros Hx Hw Ht Htc. apply Rabs_le.
  - apply Rlt_le_incl.
    refine (Rlt_rewrite_l (x := c - d / 2 - c) _ (Rplus_lt_compat_r _ _ _ (Rlt_trans _ _ _ Hx Hw)));
      ring_paths.
  - refine (Rle_rewrite_r (y := c + d / 2 - c) _ (Rplus_le_compat_r _ _ _ (Rle_trans _ _ _ Ht Htc)));
      ring_paths.
Qed.

(** Two points closer than [d / 2], one within [d / 2] of [c], are both
    within [d] of [c]. *)
Lemma dist_near_center (c d v w : R) : Rdist w c ≤ d / 2 -> Rdist v w < d / 2
  -> prod (Rdist w c < d) (Rdist v c < d).
Proof.
  intros Hw Hv. split.
  - refine (Rle_lt_trans _ _ _ Hw (Rlt_rewrite_r (Rhalf_sum d) _)).
    exact (Rlt_plus_pos _ _ (Rle_lt_trans _ _ _ (Rdist_pos v w) Hv)).
  - refine (Rle_lt_trans _ _ _ (Rdist_tri v c w) _).
    exact (Rlt_rewrite_r (Rhalf_sum d) (Rplus_lt_le_compat _ _ _ _ Hv Hw)).
Qed.

Lemma modulus_extend (f : R -> R) (a c d x t eps d0 : R)
  (Hx : c - d / 2 < x) (Ht : t ≤ c + d / 2)
  (Hc : forall y, Rdist y c < d -> Rdist (f y) (f c) < eps / 2)
  (H0 : modulus_upto f a x eps d0)
  : modulus_upto f a t eps (Rmin d0 (d / 2)).
Proof.
  intros y z ay yt az zt Hyz.
  destruct (Rle_lt_dec y x) as [yx | xy].
  - destruct (Rle_lt_dec z x) as [zx | xz].
    + exact (H0 y z ay yx az zx (Rlt_le_trans _ _ _ Hyz (Rmin_l _ _))).
    + pose proof (dist_near_center c d y z (dist_past c d x z t Hx xz zt Ht)
                    (Rlt_le_trans _ _ _ Hyz (Rmin_r _ _))) as [Hz Hy].
      exact (dist_halves _ _ _ _ (Hc y Hy) (Hc z Hz)).
  - pose proof (dist_near_center c d z y (dist_past c d x y t Hx xy yt Ht)
                  (Rlt_rewrite_l (Rdist_sym y z) (Rlt_le_trans _ _ _ Hyz (Rmin_r _ _)))) as [Hy Hz].
    exact (dist_halves _ _ _ _ (Hc y Hy) (Hc z Hz)).
Qed.

(** * 3. Heine-Cantor *)

Section Heine.

  Context `{ExcludedMiddle}.

  Definition uc_upto (f : R -> R) (a b eps : R) (x : R) : HProp
    := Build_HProp (prod (prod (a ≤ x) (x ≤ b))
                     (merely {d : R & prod (0 < d) (modulus_upto f a x eps d)})).

  Lemma uc_upto_a (f : R -> R) (a b eps : R) : a ≤ b -> 0 < eps -> uc_upto f a b eps a.
  Proof.
    intros hab he. refine ((Rle_refl a, hab), tr (1; (Rlt_0_1, fun y z ay ya az za _ => _))).
    rewrite (Rle_antisym _ _ ya ay), (Rle_antisym _ _ za az).
    exact (Rlt_rewrite_l (Rdist_eq (f a))^ he).
  Qed.

  Theorem Heine_cor2 (f : R -> R) (a b : R) (hc : continuous_on f a b)
    : uniform_continuity_ab f a b.
  Proof.
    intros eps he.
    destruct (Rle_lt_dec a b) as [hab | hba].
    2: { apply tr. exists 1. refine (Rlt_0_1, fun y z ay yb _ _ _ => _).
         exact (Empty_rec (Rlt_not_le _ _ hba (Rle_trans _ _ _ ay yb))). }
    set (S := uc_upto f a b eps).
    assert (hb : bound S) by exact (tr (b; fun x sx => snd (fst sx))).
    destruct (completeness S hb (tr (a; uc_upto_a f a b eps hab he))) as [c [ub least]].
    pose proof (ub a (uc_upto_a f a b eps hab he)) as ac.
    pose proof (least b (fun x sx => snd (fst sx))) as cb.
    refine (Trunc_rec _ (continuity_pt_full f c (hc c ac cb) (eps / 2) (Rhalf_pos eps he))).
    intros [d [pd hd]].
    pose proof (Rhalf_pos d pd) as pd2.
    refine (Trunc_rec _ (lub_approx S c (d / 2) (ub, least) pd2)). intros [x [[[ax xb] Sx] cx]].
    refine (Trunc_rec _ Sx). intros [d0 [pd0 hd0]].
    set (t := Rmin b (c + d / 2)).
    assert (ct : c < c + d / 2) by exact (Rlt_plus_pos c _ pd2).
    assert (St : S t).
    { refine ((Rmin_glb _ _ _ hab (Rle_trans _ _ _ ac (Rlt_le_incl _ _ ct)), Rmin_l _ _), _).
      apply tr. exists (Rmin d0 (d / 2)). refine (Rmin_pos _ _ pd0 pd2, _).
      exact (modulus_extend f a c d x t eps d0 cx (Rmin_r _ _) hd hd0). }
    pose proof (ub t St) as tc.
    destruct (Rle_lt_dec b (c + d / 2)) as [h | h].
    - exact (snd (transport S (Rmin_left b _ h) St)).
    - refine (Empty_rec (Rlt_not_le _ _ ct (transport (fun w => w ≤ c) _ tc))).
      exact (Rmin_right b _ (Rlt_le_incl _ _ h)).
  Qed.

End Heine.
