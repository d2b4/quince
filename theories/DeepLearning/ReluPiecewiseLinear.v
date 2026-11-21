(** ReLU after a piecewise-linear function is piecewise linear. If [f]
    is piecewise linear on [[a, b]] with knots [l], then [relu ∘ f] is,
    with the further knots the zeros of the chords from each point of
    [P = a :: b :: l] to the next point of [P] above it ([succ_zeros]),
    one per point, so [length l + 2] of them. On an interval [[x, y]]
    free of all of them, either [f(x)] and [f(y)] have one sign, and
    [relu ∘ f] is [f] or [0] there, or the chord from the nearest point
    [s] of [P] at or below [x] to the next point of [P], which lies at
    or above [y] and over which [f] is affine, has its zero strictly
    inside [(x, y)], which is a knot. The order of the reals is
    decidable ([Rle_lt_dec]), so those points are chosen, by
    PiecewiseLinear's [list_max_such] and [list_min_such], without
    choice.

    Original; Bach, *Learning Theory from First Principles* (author's
    PDF of May 26, 2025), section 9.3.1, p. 256, for the statement that
    a neuron [x ↦ (w x + b)₊] is continuous piecewise affine.

    Contents:
    1. Chord zeros
    2. ReLU after a piecewise-linear function

    Layer: DeepLearning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import List ListLength Operations Notations OrderedSquares CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Parts.
From Quince.Numbers Require Import Linarith.
From Quince.DeepLearning Require Import Feedforward PiecewiseLinear.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Chord zeros *)

(** The zero of the chord through [(s, f s)] and [(t, f t)]; a junk value
    when [f s = f t]. *)
Definition chord_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (s t : R) : R := s - f s * (t - s) / (f t - f s).

Example chord_zero_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (s t : R)
  : chord_zero f s t = s - f s * (t - s) * inv (f t - f s)
  := idpath.

(** The least point of [P] above [s], or [s] when there is none. *)
Definition next_knot `{lem : ExcludedMiddle} `{ua : Univalence} (P : list R) (s : R) : R
  := match list_min_such (fun k => s < k) (fun k => k ≤ s)
             (fun k => match Rle_lt_dec k s with inl h => inr h | inr h => inl h end)
             (fun k h h' => Rlt_not_le _ _ h h') P with
     | inl u => u.1
     | inr _ => s
     end.

Example next_knot_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (P : list R) (s : R)
  : next_knot P s
    = match list_min_such (fun k => s < k) (fun k => k ≤ s)
              (fun k => match Rle_lt_dec k s with inl h => inr h | inr h => inl h end)
              (fun k h h' => Rlt_not_le _ _ h h') P with
      | inl u => u.1
      | inr _ => s
      end
  := idpath.

Lemma next_knot_spec `{lem : ExcludedMiddle} `{ua : Univalence}
  (P : list R) (s t : R) (ht : InList t P) (hst : s < t)
  : (InList (next_knot P s) P * (s < next_knot P s)
     * (forall k, InList k P -> s < k -> next_knot P s ≤ k))%type.
Proof.
  unfold next_knot.
  destruct (list_min_such (fun k => s < k) (fun k => k ≤ s)
              (fun k => match Rle_lt_dec k s with inl h => inr h | inr h => inl h end)
              (fun k h h' => Rlt_not_le _ _ h h') P) as [[u [[hu hsu] hmin]] | hall].
  - exact ((hu, hsu), hmin).
  - destruct (Rlt_not_le _ _ hst (hall t ht)).
Qed.

(** The chord zero from each point of [P] to the next one, one per
    point of [P]. *)
Definition succ_zeros `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (P : list R) : list R
  := list_map (fun s => chord_zero f s (next_knot P s)) P.

Example succ_zeros_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (P : list R)
  : succ_zeros f P = list_map (fun s => chord_zero f s (next_knot P s)) P
  := idpath.

Lemma length_succ_zeros `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (P : list R) : length (succ_zeros f P) = length P.
Proof. exact (length_list_map _ P). Qed.

Lemma inlist_succ_zeros `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (P : list R) (s : R) (hs : InList s P)
  : InList (chord_zero f s (next_knot P s)) (succ_zeros f P).
Proof. exact (inlist_map _ P s hs). Qed.

Lemma chord_zero_mul `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (s t x : R) (hD : f t - f s <> 0)
  : (f t - f s) * (chord_zero f s t - x) = (f t - f s) * (s - x) - f s * (t - s).
Proof.
  unfold chord_zero.
  transitivity ((f t - f s) * (s - x) - f s * (t - s) * ((f t - f s) * inv (f t - f s))).
  { cring_paths. }
  rewrite (Rinv_l _ hD). cring_paths.
Qed.

(** If [f] is affine on [[s, t]] and changes sign between [x < y] inside
    it, the zero of the chord over [[s, t]] lies strictly between. *)
Lemma pwl_cross `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (s x y t : R) (hsx : s ≤ x) (hxy : x < y) (hyt : y ≤ t)
  (ex : (t - s) * f x = (t - x) * f s + (x - s) * f t)
  (ey : (t - s) * f y = (t - y) * f s + (y - s) * f t)
  (hc : ((f x < 0) * (0 < f y) + (f y < 0) * (0 < f x))%type)
  : (x < chord_zero f s t) * (chord_zero f s t < y).
Proof.
  assert (e1 : (y - x) * (f t - f s) = (t - s) * (f y - f x)).
  { transitivity ((t - s) * f y - (t - s) * f x). { rewrite ex, ey. cring_paths. } cring_paths. }
  assert (hts : 0 < t - s) by linarith.
  assert (hyx : 0 < y - x) by linarith.
  assert (ex' : forall hD : f t - f s <> 0,
            (f t - f s) * (chord_zero f s t - x) = (t - s) * (- f x)).
  { intro hD. rewrite (chord_zero_mul f s t x hD).
    transitivity (- ((t - x) * f s + (x - s) * f t)). { cring_paths. }
    rewrite <- ex. cring_paths. }
  assert (ey' : forall hD : f t - f s <> 0,
            (f t - f s) * (y - chord_zero f s t) = (t - s) * f y).
  { intro hD. transitivity (- ((f t - f s) * (chord_zero f s t - y))). { cring_paths. }
    rewrite (chord_zero_mul f s t y hD).
    transitivity ((t - y) * f s + (y - s) * f t). { cring_paths. }
    rewrite <- ey. cring_paths. }
  destruct hc as [[h1 h2] | [h1 h2]].
  - assert (hD : 0 < f t - f s).
    { apply (pos_of_mult_pos_l (y - x)); [exact hyx|]. rewrite e1.
      apply Rmult_lt_0_compat; [exact hts | linarith]. }
    assert (hD0 : f t - f s <> 0) by exact (fun e => Rlt_not_le _ _ hD (Rle_of_eq _ _ e)).
    split.
    + assert (hfx : 0 < - f x) by linarith.
      pose proof (Rmult_lt_0_compat _ _ hts hfx) as hp. rewrite <- (ex' hD0) in hp.
      pose proof (pos_of_mult_pos_l _ _ hD hp). linarith.
    + pose proof (Rmult_lt_0_compat _ _ hts h2) as hp. rewrite <- (ey' hD0) in hp.
      pose proof (pos_of_mult_pos_l _ _ hD hp). linarith.
  - assert (hD : f t - f s < 0).
    { assert (hn : (y - x) * (f t - f s) < 0).
      { rewrite e1. assert (e : (t - s) * (f y - f x) = - ((t - s) * (f x - f y))) by cring_paths.
        rewrite e.
        assert (0 < (t - s) * (f x - f y)) by (apply Rmult_lt_0_compat; [exact hts | linarith]).
        linarith. }
      assert (e : (y - x) * (f t - f s) = - ((y - x) * (- (f t - f s)))) by cring_paths.
      rewrite e in hn. assert (0 < - (f t - f s)).
      { apply (pos_of_mult_pos_l (y - x)); [exact hyx | linarith]. }
      linarith. }
    assert (hD0 : f t - f s <> 0) by exact (fun e => Rlt_not_le _ _ hD (Rle_of_eq _ _ e^)).
    split.
    + assert (hp : (f t - f s) * (chord_zero f s t - x) < 0).
      { rewrite (ex' hD0). assert (e : (t - s) * - f x = - ((t - s) * f x)) by cring_paths.
        rewrite e. assert (0 < (t - s) * f x) by exact (Rmult_lt_0_compat _ _ hts h2).
        linarith. }
      pose proof (pos_of_mult_neg_l _ _ hD hp). linarith.
    + assert (hp : (f t - f s) * (y - chord_zero f s t) < 0).
      { rewrite (ey' hD0). assert (e : (t - s) * f y = - ((t - s) * (- f y))) by cring_paths.
        rewrite e.
        assert (0 < (t - s) * (- f y)) by (apply Rmult_lt_0_compat; [exact hts | linarith]).
        linarith. }
      pose proof (pos_of_mult_neg_l _ _ hD hp). linarith.
Qed.

(** * 2. ReLU after a piecewise-linear function *)

Theorem pwl_relu_comp `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b : R) (l : list R) (hf : IsPwlOn f a b l)
  : IsPwlOn (fun x => relu (f x)) a b (l ++ succ_zeros f (a :: b :: l)).
Proof.
  intros x z y hax hxz hzy hyb hk.
  set (P := a :: b :: l).
  assert (hkl : knot_free l x y)
    by exact (fun t ht => hk t (equiv_inlist_app l _ t (inl ht))).
  pose proof (hf x z y hax hxz hzy hyb hkl) as ez.
  destruct (Rle_lt_dec y x) as [hyx | hxy].
  { assert (e1 : x = y) by exact (Rle_antisym _ _ (Rle_trans _ _ _ hxz hzy) hyx).
    assert (e2 : z = y) by exact (Rle_antisym _ _ hzy (Rle_trans _ _ _ hyx hxz)).
    destruct e1, e2. cring_paths. }
  assert (hyx : 0 < y - x) by linarith.
  (* A sign change between [x] and [y] puts a chord zero in [(x, y)]. *)
  assert (cross : ((f x < 0) * (0 < f y) + (f y < 0) * (0 < f x))%type -> Empty).
  { intro hc.
    destruct (list_max_such (fun k => k ≤ x) (fun k => x < k) (fun k => Rle_lt_dec k x)
               (fun k h h' => Rlt_not_le _ _ h' h) P) as [[s [[hs hsx] hmax]] | hall];
      [| exact (Rlt_not_le _ _ (hall a (inl idpath)) hax)].
    pose proof (hmax a (inl idpath) hax) as has.
    assert (hsb : s < b) by linarith.
    destruct (next_knot_spec P s b (inr (inl idpath)) hsb) as [[ht hst] hmin].
    set (t := next_knot P s) in *.
    pose proof (hmin b (inr (inl idpath)) hsb) as htb.
    (* No point of [P] lies in [(s, y)]: one in [(s, x]] would beat [s],
       and one in [(x, y)] would be a knot or [a] or [b]. *)
    assert (hyt : y ≤ t).
    { destruct (Rle_lt_dec y t) as [h | hty]; [exact h|].
      destruct (Rle_lt_dec t x) as [htx | hxt'].
      { destruct (Rlt_not_le _ _ hst (hmax t ht htx)). }
      destruct ht as [e | [e | ht']].
      - destruct e. destruct (Rlt_not_le _ _ hxt' hax).
      - destruct e. destruct (Rlt_not_le _ _ hty hyb).
      - destruct (hkl t ht' hxt' hty). }
    assert (hkst : knot_free l s t).
    { intros k hk' hsk hkt.
      destruct (Rle_lt_dec k x) as [hkx | hxk].
      { exact (Rlt_not_le _ _ hsk (hmax k (inr (inr hk')) hkx)). }
      destruct (Rle_lt_dec y k) as [hyk | hky].
      { exact (Rlt_not_le _ _ hkt (hmin k (inr (inr hk')) hsk)). }
      exact (hkl k hk' hxk hky). }
    assert (hxt : x ≤ t) by linarith.
    assert (hsy : s ≤ y) by linarith.
    pose proof (hf s x t has hsx hxt htb hkst) as ex.
    pose proof (hf s y t has hsy hyt htb hkst) as ey.
    destruct (pwl_cross f s x y t hsx hxy hyt ex ey hc) as [h1 h2].
    exact (hk _ (equiv_inlist_app l _ _ (inr (inlist_succ_zeros f P s hs))) h1 h2). }
  assert (nonpos : f x ≤ 0 -> f y ≤ 0
            -> (y - x) * relu (f z) = (y - z) * relu (f x) + (z - x) * relu (f y)).
  { intros h1 h2.
    assert (hz : f z ≤ 0).
    { assert (h : 0 ≤ (y - x) * (- f z)).
      { assert (e : (y - x) * (- f z) = (y - z) * (- f x) + (z - x) * (- f y)).
        { transitivity (- ((y - x) * f z)). { cring_paths. } rewrite ez. cring_paths. }
        rewrite e. assert (0 ≤ (y - z) * (- f x)) by (apply Rmult_le_pos; linarith).
        assert (0 ≤ (z - x) * (- f y)) by (apply Rmult_le_pos; linarith). linarith. }
      pose proof (nonneg_of_mult_pos_l _ _ hyx h). linarith. }
    unfold relu.
    rewrite (pos_part_of_nonpos _ h1), (pos_part_of_nonpos _ h2), (pos_part_of_nonpos _ hz).
    cring_paths. }
  destruct (Rle_lt_dec 0 (f x)) as [h0x | hx0]; destruct (Rle_lt_dec 0 (f y)) as [h0y | hy0].
  - assert (hz : 0 ≤ f z).
    { apply (nonneg_of_mult_pos_l (y - x)); [exact hyx|]. rewrite ez.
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
