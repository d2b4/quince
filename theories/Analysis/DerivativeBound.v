(** Bounds from bounded derivatives. A function whose derivative is
    bounded by [B] in absolute value moves by at most [B |y - x|]
    between [x] and [y], by the mean value theorem: in general for [f]
    continuous on [[a, b]] with the bound on [(a, b)]
    ([mean_value_bound]), and in the forms the library uses, on an
    interval ([increment_bound]), on all of [R] ([abs_increment_le])
    and near a point ([abs_increment_le_near]). A
    function whose second derivative is bounded by [B] stays within
    [B t² / 2] of its tangent line at [x], at [x + t]: the first
    derivative stays within [B |s|] of [f' x], so
    [f (x + s) - f x - f' x s ∓ B s² / 2] is monotone on each side of
    [0].

    Original; textbook statements (the mean value inequality and the
    Lagrange form of Taylor's theorem at order one, as bounds).

    Contents:
    1. A bounded derivative
    2. A bounded second derivative
    3. Examples

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import FunctionLimits Continuity Derivatives ChainRule MeanValue.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

Section DerivativeBound.

  (** * 1. A bounded derivative *)

  (** The mean value inequality in its most general form here: [f] continuous on [[a, b]],
      with a derivative bounded by [B] at each point of [(a, b)]. *)
  Lemma mean_value_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (B a b : R) (hab : a < b) (hf : forall y, a ≤ y -> y ≤ b -> continuity_pt f y)
    (hd : forall c, a < c -> c < b -> {l : R & prod (derivable_pt_lim f c l) (Rabs l ≤ B)})
    : Rabs (f b - f a) ≤ B * (b - a).
  Proof.
    pose proof (Rlt_minus_pos _ _ hab) as pba.
    pose proof (MVT f a b hab hf (fun c p q => ((hd c p q).1; fst (hd c p q).2))) as m.
    strip_truncations. destruct m as [c [[p q] dc]].
    destruct (hd c p q) as [l [dl bl]].
    pose proof (uniqueness_limite _ _ _ _ dc dl) as e.
    assert (r : f b - f a = l * (b - a)).
    { rewrite <- e.
      assert (i : / (b - a) * (b - a) = 1) by exact (Rinv_l_left _ (Rlt_neq _ pba)).
      assert (k : forall u v : R, u / v * v = (/ v * v) * u) by (intros; cring_paths).
      rewrite k, i. cring_paths. }
    rewrite r, Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ pba)).
    exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pba) bl).
  Qed.

  (** A derivative on [[u, v]] bounded by [c]. *)
  Lemma increment_bound_lt `{lem : ExcludedMiddle} `{ua : Univalence}
      (p p' : R -> R) (u v c : R) (uv : u < v)
    (hd : forall y, u ≤ y -> y ≤ v -> derivable_pt_lim p y (p' y))
    (hb : forall y, u ≤ y -> y ≤ v -> Rabs (p' y) ≤ c)
    : Rabs (p v - p u) ≤ c * (v - u).
  Proof.
    refine (mean_value_bound p c u v uv (fun y h1 h2 => derivable_continuous_pt _ y _ (hd y h1 h2)) _).
    intros y h1 h2.
    exact (p' y; (hd y (Rlt_le_incl _ _ h1) (Rlt_le_incl _ _ h2),
                  hb y (Rlt_le_incl _ _ h1) (Rlt_le_incl _ _ h2))).
  Qed.

  (** Any two points of [[lo, hi]], in either order. *)
  Lemma increment_bound `{lem : ExcludedMiddle} `{ua : Univalence} (p p' : R -> R) (lo hi u v c : R)
    (hd : forall y, lo ≤ y -> y ≤ hi -> derivable_pt_lim p y (p' y))
    (hb : forall y, lo ≤ y -> y ≤ hi -> Rabs (p' y) ≤ c)
    (lu : lo ≤ u) (uh : u ≤ hi) (lv : lo ≤ v) (vh : v ≤ hi)
    : Rabs (p v - p u) ≤ c * Rabs (v - u).
  Proof.
    destruct (Rlt_trichotomy u v) as [[uv | e] | vu].
    - rewrite (Rabs_pos_eq (v - u) (Rlt_le_incl _ _ (Rlt_minus_pos _ _ uv))).
      refine (increment_bound_lt p p' u v c uv (fun y h1 h2 => hd y _ _)
                (fun y h1 h2 => hb y _ _)); solve [exact (Rle_trans _ _ _ lu h1)
                                                 | exact (Rle_trans _ _ _ h2 vh)].
    - destruct e. rewrite (Rplus_opp_r (p u)), (Rplus_opp_r u), Rabs_R0.
      right. cring_paths.
    - rewrite Rabs_minus_sym, (Rabs_minus_sym v u).
      rewrite (Rabs_pos_eq (u - v) (Rlt_le_incl _ _ (Rlt_minus_pos _ _ vu))).
      refine (increment_bound_lt p p' v u c vu (fun y h1 h2 => hd y _ _)
                (fun y h1 h2 => hb y _ _)); solve [exact (Rle_trans _ _ _ lv h1)
                                                 | exact (Rle_trans _ _ _ h2 uh)].
  Qed.

  (** The derivative and the bound on all of [R]. *)
  Theorem abs_increment_le `{lem : ExcludedMiddle} `{ua : Univalence} (f f' : R -> R) (B : R)
    (hd : forall x, derivable_pt_lim f x (f' x)) (hb : forall x, Rabs (f' x) ≤ B) (x y : R)
    : Rabs (f y - f x) ≤ B * Rabs (y - x).
  Proof.
    destruct (Rle_lt_dec x y) as [xy | yx].
    - exact (increment_bound f f' x y x y B (fun s _ _ => hd s) (fun s _ _ => hb s)
               (Rle_refl _) xy xy (Rle_refl _)).
    - pose proof (Rlt_le_incl _ _ yx) as yx'.
      exact (increment_bound f f' y x x y B (fun s _ _ => hd s) (fun s _ _ => hb s)
               yx' (Rle_refl _) (Rle_refl _) yx').
  Qed.

  (** [|f y - f x| ≤ B |y - x|] for [x], [y] within [delta] of [th],
      when [|f'| ≤ B] there. *)
  Lemma abs_increment_le_near `{lem : ExcludedMiddle} `{ua : Univalence}
      (f f' : R -> R) (hd : forall s, derivable_pt_lim f s (f' s))
    (th delta B : R) (hb : forall s, Rabs (s - th) < delta -> Rabs (f' s) ≤ B)
    (x y : R) (hx : Rabs (x - th) < delta) (hy : Rabs (y - th) < delta)
    : Rabs (f y - f x) ≤ B * Rabs (y - x).
  Proof.
    destruct (Rabs_def2 _ _ hx) as [x1 x2]. destruct (Rabs_def2 _ _ hy) as [y1 y2].
    destruct (Rle_lt_dec x y) as [xy | yx].
    - refine (increment_bound f f' x y x y B (fun s _ _ => hd s) (fun s p q => hb s _)
               (Rle_refl _) xy xy (Rle_refl _)).
      apply Rabs_def1; linarith.
    - pose proof (Rlt_le_incl _ _ yx) as yx'.
      refine (increment_bound f f' y x x y B (fun s _ _ => hd s) (fun s p q => hb s _)
               yx' (Rle_refl _) (Rle_refl _) yx').
      apply Rabs_def1; linarith.
  Qed.

  (** * 2. A bounded second derivative *)

  Section Second.

    Context (f f' f'' : R -> R) (B : R) (x : R).

    Let g `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) (s : R) : R := f (x + s) - f x - f' x * s - c * B / 2 * (s * s).
    Let g' (c : R) (s : R) : R := f' (x + s) - f' x - c * B * s.

    Lemma derivable_g `{lem : ExcludedMiddle} `{ua : Univalence}
        (hd : forall x, derivable_pt_lim f x (f' x)) (c s : R) : derivable_pt_lim (g c) s (g' c s).
    Proof.
      refine (limit_value _ _ _ _ _
                (derivable_pt_lim_minus _ _ s _ _
                   (derivable_pt_lim_minus _ _ s _ _
                      (derivable_pt_lim_minus _ _ s _ _ (derivable_pt_lim_shift f x s _ (hd (x + s)))
                         (derivable_pt_lim_const (f x) s))
                      (derivable_pt_lim_scal (f' x) _ s _ (derivable_pt_lim_id s)))
                   (derivable_pt_lim_scal (c * B / 2) _ s _
                      (derivable_pt_lim_mult _ _ s _ _ (derivable_pt_lim_id s)
                         (derivable_pt_lim_id s))))).
      unfold g'. cfield_paths; apply Rlt_neq; exact Rlt_0_2.
    Qed.

    Lemma g_zero `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) : g c 0 = 0.
    Proof. unfold g. rewrite Rplus_0_r. cring_paths. Qed.

    Lemma tangent_slope `{lem : ExcludedMiddle} `{ua : Univalence}
        (hd' : forall x, derivable_pt_lim f' x (f'' x)) (hb : forall x, Rabs (f'' x) ≤ B)
        (s : R) : Rabs (f' (x + s) - f' x) ≤ B * Rabs s.
    Proof.
      refine (Rle_rewrite_r (ap (fun z => B * Rabs z) _) (abs_increment_le f' f'' B hd' hb x (x + s))).
      cring_paths.
    Qed.

    (** On each side of [0], [g' c s] has the sign of [c s] or its opposite. *)
    Lemma slope_signs `{lem : ExcludedMiddle} `{ua : Univalence}
        (hd' : forall x, derivable_pt_lim f' x (f'' x)) (hb : forall x, Rabs (f'' x) ≤ B) (s : R)
      : (0 ≤ s -> (g' 1 s ≤ 0) * (0 ≤ g' (- (1)) s))
        * (s ≤ 0 -> (0 ≤ g' 1 s) * (g' (- (1)) s ≤ 0)).
    Proof.
      pose proof (tangent_slope hd' hb s) as ts. unfold g'.
      pose proof (Rle_abs (f' (x + s) - f' x)) as a1.
      pose proof (Rabs_opp_le (f' (x + s) - f' x)) as a2.
      assert (e1 : 1 * B * s = B * s) by cring_paths.
      assert (e2 : - (1) * B * s = - (B * s)) by cring_paths.
      rewrite e1, e2. split; intro hs.
      - rewrite (Rabs_pos_eq s hs) in ts. split; linarith.
      - rewrite (Rabs_left1 s hs) in ts.
        assert (e3 : B * - s = - (B * s)) by cring_paths. rewrite e3 in ts. split; linarith.
    Qed.

    Theorem taylor1_bound `{lem : ExcludedMiddle} `{ua : Univalence}
        (hd : forall x, derivable_pt_lim f x (f' x)) (hd' : forall x, derivable_pt_lim f' x (f'' x))
        (hb : forall x, Rabs (f'' x) ≤ B)
        (t : R) : Rabs (f (x + t) - f x - f' x * t) ≤ B * (t * t) / 2.
    Proof.
      assert (inc : forall c a b, (forall s, a < s -> s < b -> 0 ≤ g' c s) -> a ≤ b
                    -> g c a ≤ g c b).
      { intros c a b hs ab. exact (increasing_of_deriv (g c) (g' c) (derivable_g hd c) a b hs ab). }
      assert (dec : forall c a b, (forall s, a < s -> s < b -> g' c s ≤ 0) -> a ≤ b
                    -> g c b ≤ g c a).
      { intros c a b hs ab.
        refine (_ (increasing_of_deriv (fun s => - g c s) (fun s => - g' c s)
                     (fun s => derivable_pt_lim_opp _ s _ (derivable_g hd c s)) a b
                     (fun s p q => _) ab)).
        - cbv beta. intro h. linarith.
        - pose proof (hs s p q). cbv beta. linarith. }
      pose proof (g_zero 1) as z1. pose proof (g_zero (- (1))) as z2.
      assert (e1 : g 1 t = f (x + t) - f x - f' x * t - B * (t * t) / 2).
      { unfold g. cfield_paths; apply Rlt_neq; exact Rlt_0_2. }
      assert (e2 : g (- (1)) t = f (x + t) - f x - f' x * t + B * (t * t) / 2).
      { unfold g. cfield_paths; apply Rlt_neq; exact Rlt_0_2. }
      destruct (Rle_lt_dec 0 t) as [ht | ht].
      - pose proof (dec 1 0 t (fun s p _ => fst (fst (slope_signs hd' hb s) (Rlt_le_incl _ _ p))) ht) as u1.
        pose proof (inc (- (1)) 0 t (fun s p _ => snd (fst (slope_signs hd' hb s) (Rlt_le_incl _ _ p))) ht)
          as u2.
        rewrite e1, z1 in u1. rewrite e2, z2 in u2. apply Rabs_le; linarith.
      - pose proof (inc 1 t 0 (fun s _ q => fst (snd (slope_signs hd' hb s) (Rlt_le_incl _ _ q)))
                      (Rlt_le_incl _ _ ht)) as u1.
        pose proof (dec (- (1)) t 0 (fun s _ q => snd (snd (slope_signs hd' hb s) (Rlt_le_incl _ _ q)))
                      (Rlt_le_incl _ _ ht)) as u2.
        rewrite e1, z1 in u1. rewrite e2, z2 in u2. apply Rabs_le; linarith.
    Qed.

  End Second.

  (** * 3. Examples *)

  (** The identity moves by exactly the distance. *)
  Example abs_increment_id `{lem : ExcludedMiddle} `{ua : Univalence}
      (x y : R) : Rabs (y - x) ≤ 1 * Rabs (y - x)
    := abs_increment_le (fun s => s) (fun _ => 1) 1 derivable_pt_lim_id
         (fun _ => Rle_rewrite_l Rabs_R1^ (Rle_refl 1)) x y.

End DerivativeBound.
