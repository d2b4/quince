(** ReLU after a piecewise-linear function is piecewise linear. If [f]
    is piecewise linear on [[a, b]] with knots [l], then [relu ∘ f] is,
    with the further knots the zeros of the chords through every pair
    of points of [a :: b :: l]. On an interval [[x, y]] free of all of
    them, either [f(x)] and [f(y)] have one sign, and [relu ∘ f] is [f]
    or [0] there, or the chord between the points of the list nearest
    [[x, y]] on either side, over which [f] is affine, has its zero
    strictly inside [(x, y)], which is a knot. The order of the reals
    is decidable ([Rle_lt_dec]), so those nearest points are chosen
    without choice.

    Original; Bach, *Learning Theory from First Principles* (author's
    PDF of May 26, 2025), section 9.3.1, p. 256, for the statement that
    a neuron [x ↦ (w x + b)₊] is continuous piecewise affine.

    Contents:
    1. Chord zeros and the nearest points of a list
    2. ReLU after a piecewise-linear function

    Layer: DeepLearning.
    Dependencies: PiecewiseLinear, Feedforward; Reals Axioms, Derived,
    Ring, Order, Inequalities, Parts; Numbers Linarith; Hierarchy List,
    ListLength, Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List ListLength Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Parts.
From Quince.Numbers Require Import Linarith.
From Quince.DeepLearning Require Import Feedforward PiecewiseLinear.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Chord zeros and the nearest points of a list *)

(** The zero of the chord through [(s, f s)] and [(t, f t)]; a junk value
    when [f s = f t]. *)
Definition chord_zero (f : R -> R) (s t : R) : R := s - f s * (t - s) / (f t - f s).

Example chord_zero_unfold (f : R -> R) (s t : R)
  : chord_zero f s t = s - f s * (t - s) * inv (f t - f s)
  := idpath.

(** The chord zeros of every pair of points of [P]. *)
Definition pair_zeros (f : R -> R) (P : list R) : list R
  := fold_right (fun s acc => list_map (chord_zero f s) P ++ acc) nil P.

Example pair_zeros_one (f : R -> R) (s : R)
  : pair_zeros f (s :: nil) = chord_zero f s s :: nil
  := idpath.

Lemma inlist_pair_zeros (f : R -> R) (P : list R) (s t : R)
  (hs : InList s P) (ht : InList t P)
  : InList (chord_zero f s t) (pair_zeros f P).
Proof.
  unfold pair_zeros. set (Q := P) in ht |- * at 1. clearbody Q.
  induction P as [|p P IH]; [destruct hs|].
  cbn. apply equiv_inlist_app. destruct hs as [e | hs].
  - left. destruct e. exact (inlist_map _ _ _ ht).
  - right. exact (IH hs).
Qed.

Lemma chord_zero_mul (f : R -> R) (s t x : R) (hD : f t - f s <> 0)
  : (f t - f s) * (chord_zero f s t - x) = (f t - f s) * (s - x) - f s * (t - s).
Proof.
  unfold chord_zero.
  transitivity ((f t - f s) * (s - x) - f s * (t - s) * ((f t - f s) * inv (f t - f s))).
  { ring_paths. }
  rewrite (Rinv_l _ hD). ring_paths.
Qed.

Lemma pos_of_mul_pos (a u : R) (ha : 0 < a) (h : 0 < a * u) : 0 < u.
Proof.
  apply (Rmult_lt_reg_l a 0 u ha).
  assert (e : a * 0 = 0) by ring_paths. rewrite e. exact h.
Qed.

Lemma pos_of_mul_neg (a u : R) (ha : a < 0) (h : a * u < 0) : 0 < u.
Proof.
  apply (pos_of_mul_pos (- a) u); [linarith|].
  assert (e : - a * u = - (a * u)) by ring_paths. rewrite e. linarith.
Qed.

Lemma nonneg_of_mul_nonneg (a u : R) (ha : 0 < a) (h : 0 ≤ a * u) : 0 ≤ u.
Proof.
  destruct (Rle_lt_dec 0 u) as [hu | hu]; [exact hu|].
  assert (hp : 0 < a * (- u)) by (apply Rmult_lt_0_compat; [exact ha | linarith]).
  assert (e : a * (- u) = - (a * u)) by ring_paths. rewrite e in hp. linarith.
Qed.

(** If [f] is affine on [[s, t]] and changes sign between [x < y] inside
    it, the zero of the chord over [[s, t]] lies strictly between. *)
Lemma pwl_cross (f : R -> R) (s x y t : R) (hsx : s ≤ x) (hxy : x < y) (hyt : y ≤ t)
  (ex : (t - s) * f x = (t - x) * f s + (x - s) * f t)
  (ey : (t - s) * f y = (t - y) * f s + (y - s) * f t)
  (hc : ((f x < 0) * (0 < f y) + (f y < 0) * (0 < f x))%type)
  : (x < chord_zero f s t) * (chord_zero f s t < y).
Proof.
  assert (e1 : (y - x) * (f t - f s) = (t - s) * (f y - f x)).
  { transitivity ((t - s) * f y - (t - s) * f x). { rewrite ex, ey. ring_paths. } ring_paths. }
  assert (hts : 0 < t - s) by linarith.
  assert (hyx : 0 < y - x) by linarith.
  assert (ex' : forall hD : f t - f s <> 0,
            (f t - f s) * (chord_zero f s t - x) = (t - s) * (- f x)).
  { intro hD. rewrite (chord_zero_mul f s t x hD).
    transitivity (- ((t - x) * f s + (x - s) * f t)). { ring_paths. }
    rewrite <- ex. ring_paths. }
  assert (ey' : forall hD : f t - f s <> 0,
            (f t - f s) * (y - chord_zero f s t) = (t - s) * f y).
  { intro hD. transitivity (- ((f t - f s) * (chord_zero f s t - y))). { ring_paths. }
    rewrite (chord_zero_mul f s t y hD).
    transitivity ((t - y) * f s + (y - s) * f t). { ring_paths. }
    rewrite <- ey. ring_paths. }
  destruct hc as [[h1 h2] | [h1 h2]].
  - assert (hD : 0 < f t - f s).
    { apply (pos_of_mul_pos (y - x)); [exact hyx|]. rewrite e1.
      apply Rmult_lt_0_compat; [exact hts | linarith]. }
    assert (hD0 : f t - f s <> 0) by exact (fun e => Rlt_not_le _ _ hD (Rle_of_eq _ _ e)).
    split.
    + assert (hfx : 0 < - f x) by linarith.
      pose proof (Rmult_lt_0_compat _ _ hts hfx) as hp. rewrite <- (ex' hD0) in hp.
      pose proof (pos_of_mul_pos _ _ hD hp). linarith.
    + pose proof (Rmult_lt_0_compat _ _ hts h2) as hp. rewrite <- (ey' hD0) in hp.
      pose proof (pos_of_mul_pos _ _ hD hp). linarith.
  - assert (hD : f t - f s < 0).
    { assert (hn : (y - x) * (f t - f s) < 0).
      { rewrite e1. assert (e : (t - s) * (f y - f x) = - ((t - s) * (f x - f y))) by ring_paths.
        rewrite e.
        assert (0 < (t - s) * (f x - f y)) by (apply Rmult_lt_0_compat; [exact hts | linarith]).
        linarith. }
      assert (e : (y - x) * (f t - f s) = - ((y - x) * (- (f t - f s)))) by ring_paths.
      rewrite e in hn. assert (0 < - (f t - f s)).
      { apply (pos_of_mul_pos (y - x)); [exact hyx | linarith]. }
      linarith. }
    assert (hD0 : f t - f s <> 0) by exact (fun e => Rlt_not_le _ _ hD (Rle_of_eq _ _ e^)).
    split.
    + assert (hp : (f t - f s) * (chord_zero f s t - x) < 0).
      { rewrite (ex' hD0). assert (e : (t - s) * - f x = - ((t - s) * f x)) by ring_paths.
        rewrite e. assert (0 < (t - s) * f x) by exact (Rmult_lt_0_compat _ _ hts h2).
        linarith. }
      pose proof (pos_of_mul_neg _ _ hD hp). linarith.
    + assert (hp : (f t - f s) * (y - chord_zero f s t) < 0).
      { rewrite (ey' hD0). assert (e : (t - s) * f y = - ((t - s) * (- f y))) by ring_paths.
        rewrite e.
        assert (0 < (t - s) * (- f y)) by (apply Rmult_lt_0_compat; [exact hts | linarith]).
        linarith. }
      pose proof (pos_of_mul_neg _ _ hD hp). linarith.
Qed.

(** The greatest point of [P] at most [x], unless every point exceeds [x]. *)
Lemma list_max_below (P : list R) (x : R)
  : ({s : R & InList s P * (s ≤ x) * (forall k, InList k P -> k ≤ x -> k ≤ s)}
     + (forall k, InList k P -> x < k))%type.
Proof.
  induction P as [|p P IH].
  - right. intros k [].
  - destruct (Rle_lt_dec p x) as [hp | hp].
    + left. destruct IH as [[s [[hs hsx] hmax]] | hall].
      * destruct (Rle_lt_dec p s) as [hps | hsp].
        -- refine (s; ((inr hs, hsx), _)). intros k [e | hk] hkx.
           ++ destruct e. exact hps.
           ++ exact (hmax k hk hkx).
        -- refine (p; ((inl idpath, hp), _)). intros k [e | hk] hkx.
           ++ destruct e. exact (Rle_refl _).
           ++ exact (Rle_trans _ _ _ (hmax k hk hkx) (Rlt_le_incl _ _ hsp)).
      * refine (p; ((inl idpath, hp), _)). intros k [e | hk] hkx.
        -- destruct e. exact (Rle_refl _).
        -- destruct (Rlt_not_le _ _ (hall k hk) hkx).
    + destruct IH as [[s [[hs hsx] hmax]] | hall].
      * left. refine (s; ((inr hs, hsx), _)). intros k [e | hk] hkx.
        -- destruct e. destruct (Rlt_not_le _ _ hp hkx).
        -- exact (hmax k hk hkx).
      * right. intros k [e | hk].
        -- destruct e. exact hp.
        -- exact (hall k hk).
Qed.

(** The least point of [P] at least [y], unless every point is below [y]. *)
Lemma list_min_above (P : list R) (y : R)
  : ({t : R & InList t P * (y ≤ t) * (forall k, InList k P -> y ≤ k -> t ≤ k)}
     + (forall k, InList k P -> k < y))%type.
Proof.
  induction P as [|p P IH].
  - right. intros k [].
  - destruct (Rle_lt_dec y p) as [hp | hp].
    + left. destruct IH as [[t [[ht hyt] hmin]] | hall].
      * destruct (Rle_lt_dec t p) as [htp | hpt].
        -- refine (t; ((inr ht, hyt), _)). intros k [e | hk] hyk.
           ++ destruct e. exact htp.
           ++ exact (hmin k hk hyk).
        -- refine (p; ((inl idpath, hp), _)). intros k [e | hk] hyk.
           ++ destruct e. exact (Rle_refl _).
           ++ exact (Rle_trans _ _ _ (Rlt_le_incl _ _ hpt) (hmin k hk hyk)).
      * refine (p; ((inl idpath, hp), _)). intros k [e | hk] hyk.
        -- destruct e. exact (Rle_refl _).
        -- destruct (Rlt_not_le _ _ (hall k hk) hyk).
    + destruct IH as [[t [[ht hyt] hmin]] | hall].
      * left. refine (t; ((inr ht, hyt), _)). intros k [e | hk] hyk.
        -- destruct e. destruct (Rlt_not_le _ _ hp hyk).
        -- exact (hmin k hk hyk).
      * right. intros k [e | hk].
        -- destruct e. exact hp.
        -- exact (hall k hk).
Qed.

(** * 2. ReLU after a piecewise-linear function *)

Theorem pwl_relu_comp (f : R -> R) (a b : R) (l : list R) (hf : IsPwlOn f a b l)
  : IsPwlOn (fun x => relu (f x)) a b (l ++ pair_zeros f (a :: b :: l)).
Proof.
  intros x z y hax hxz hzy hyb hk.
  set (P := a :: b :: l).
  assert (hkl : knot_free l x y)
    by exact (fun t ht => hk t (equiv_inlist_app l _ t (inl ht))).
  pose proof (hf x z y hax hxz hzy hyb hkl) as ez.
  destruct (Rle_lt_dec y x) as [hyx | hxy].
  { assert (e1 : x = y) by exact (Rle_antisym _ _ (Rle_trans _ _ _ hxz hzy) hyx).
    assert (e2 : z = y) by exact (Rle_antisym _ _ hzy (Rle_trans _ _ _ hyx hxz)).
    destruct e1, e2. ring_paths. }
  assert (hyx : 0 < y - x) by linarith.
  (* A sign change between [x] and [y] puts a chord zero in [(x, y)]. *)
  assert (cross : ((f x < 0) * (0 < f y) + (f y < 0) * (0 < f x))%type -> Empty).
  { intro hc.
    destruct (list_max_below P x) as [[s [[hs hsx] hmax]] | hall];
      [| exact (Rlt_not_le _ _ (hall a (inl idpath)) hax)].
    destruct (list_min_above P y) as [[t [[ht hyt] hmin]] | hall];
      [| exact (Rlt_not_le _ _ (hall b (inr (inl idpath))) hyb)].
    pose proof (hmax a (inl idpath) hax) as has.
    pose proof (hmin b (inr (inl idpath)) hyb) as htb.
    assert (hkst : knot_free l s t).
    { intros k hk' hsk hkt.
      destruct (Rle_lt_dec k x) as [hkx | hxk].
      { exact (Rlt_not_le _ _ hsk (hmax k (inr (inr hk')) hkx)). }
      destruct (Rle_lt_dec y k) as [hyk | hky].
      { exact (Rlt_not_le _ _ hkt (hmin k (inr (inr hk')) hyk)). }
      exact (hkl k hk' hxk hky). }
    assert (hxt : x ≤ t) by linarith.
    assert (hsy : s ≤ y) by linarith.
    pose proof (hf s x t has hsx hxt htb hkst) as ex.
    pose proof (hf s y t has hsy hyt htb hkst) as ey.
    destruct (pwl_cross f s x y t hsx hxy hyt ex ey hc) as [h1 h2].
    exact (hk _ (equiv_inlist_app l _ _ (inr (inlist_pair_zeros f P s t hs ht))) h1 h2). }
  assert (nonpos : f x ≤ 0 -> f y ≤ 0
            -> (y - x) * relu (f z) = (y - z) * relu (f x) + (z - x) * relu (f y)).
  { intros h1 h2.
    assert (hz : f z ≤ 0).
    { assert (h : 0 ≤ (y - x) * (- f z)).
      { assert (e : (y - x) * (- f z) = (y - z) * (- f x) + (z - x) * (- f y)).
        { transitivity (- ((y - x) * f z)). { ring_paths. } rewrite ez. ring_paths. }
        rewrite e. assert (0 ≤ (y - z) * (- f x)) by (apply Rmult_le_pos; linarith).
        assert (0 ≤ (z - x) * (- f y)) by (apply Rmult_le_pos; linarith). linarith. }
      pose proof (nonneg_of_mul_nonneg _ _ hyx h). linarith. }
    unfold relu.
    rewrite (pos_part_of_nonpos _ h1), (pos_part_of_nonpos _ h2), (pos_part_of_nonpos _ hz).
    ring_paths. }
  destruct (Rle_lt_dec 0 (f x)) as [h0x | hx0]; destruct (Rle_lt_dec 0 (f y)) as [h0y | hy0].
  - assert (hz : 0 ≤ f z).
    { apply (nonneg_of_mul_nonneg (y - x)); [exact hyx|]. rewrite ez.
      assert (0 ≤ (y - z) * f x) by (apply Rmult_le_pos; linarith).
      assert (0 ≤ (z - x) * f y) by (apply Rmult_le_pos; linarith). linarith. }
    unfold relu.
    rewrite (pos_part_of_nonneg _ h0x), (pos_part_of_nonneg _ h0y), (pos_part_of_nonneg _ hz).
    exact ez.
  - destruct (Rle_lt_dec (f x) 0) as [hx | hx].
    + exact (nonpos hx (Rlt_le_incl _ _ hy0)).
    + destruct (cross (inr (hy0, hx))).
  - destruct (Rle_lt_dec (f y) 0) as [hy | hy].
    + exact (nonpos (Rlt_le_incl _ _ hx0) hy).
    + destruct (cross (inl (hx0, hy))).
  - exact (nonpos (Rlt_le_incl _ _ hx0) (Rlt_le_incl _ _ hy0)).
Qed.
