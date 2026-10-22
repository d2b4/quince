(** Bounds from bounded derivatives. A function whose derivative is
    bounded by [B] in absolute value moves by at most [B |y - x|]
    between [x] and [y]: [B s - f s] and [B s + f s] increase. A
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
    Dependencies: MeanValue, Derivatives, ChainRule, FunctionLimits;
    Reals Axioms, Ring, Order, Inequalities, Abs, AbsTriangle; Numbers
    Linarith; Hierarchy Operations, Notations, Orders, OrderedRing; HoTT
    Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import FunctionLimits Derivatives ChainRule MeanValue.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

Section DerivativeBound.

  Context `{ExcludedMiddle}.

  (** * 1. A bounded derivative *)

  Lemma increment_le_of_deriv (f f' : R -> R) (B : R)
    (hd : forall x, derivable_pt_lim f x (f' x)) (hb : forall x, f' x ≤ B)
    (x y : R) (xy : x ≤ y)
    : f y - f x ≤ B * (y - x).
  Proof.
    refine (_ (increasing_of_deriv (fun s => B * s - f s) (fun s => B * 1 - f' s)
                 (fun s => derivable_pt_lim_minus _ _ s _ _
                             (derivable_pt_lim_scal B _ s 1 (derivable_pt_lim_id s)) (hd s))
                 x y (fun s _ _ => _) xy)).
    - cbv beta. intro h.
      assert (e : B * (y - x) = B * y - B * x) by ring_paths. rewrite e. linarith.
    - pose proof (hb s). cbv beta. linarith.
  Qed.

  Theorem abs_increment_le (f f' : R -> R) (B : R)
    (hd : forall x, derivable_pt_lim f x (f' x)) (hb : forall x, Rabs (f' x) ≤ B) (x y : R)
    : Rabs (f y - f x) ≤ B * Rabs (y - x).
  Proof.
    assert (up : forall s, f' s ≤ B).
    { intro s. exact (Rle_trans _ _ _ (Rle_abs _) (hb s)). }
    assert (dn : forall s, - f' s ≤ B).
    { intro s. exact (Rle_trans _ _ _ (Rle_rewrite_r (Rabs_Ropp _) (Rle_abs _)) (hb s)). }
    pose proof (fun u v uv => increment_le_of_deriv f f' B hd up u v uv) as h1.
    pose proof (fun u v uv => increment_le_of_deriv (fun s => - f s) (fun s => - f' s) B
                                (fun s => derivable_pt_lim_opp f s _ (hd s)) dn u v uv) as h2.
    cbv beta in h2.
    destruct (Rle_lt_dec x y) as [xy | yx].
    - rewrite (Rabs_pos_eq (y - x)) by linarith.
      apply Rabs_le; [pose proof (h2 x y xy) | pose proof (h1 x y xy)]; linarith.
    - rewrite (Rabs_left (y - x)) by linarith.
      assert (e : B * - (y - x) = B * (x - y)) by ring_paths. rewrite e.
      apply Rabs_le; [pose proof (h1 y x (Rlt_le_incl _ _ yx))
                     | pose proof (h2 y x (Rlt_le_incl _ _ yx))]; linarith.
  Qed.

  (** * 2. A bounded second derivative *)

  Section Second.

    Context (f f' f'' : R -> R) (B : R)
      (hd : forall x, derivable_pt_lim f x (f' x))
      (hd' : forall x, derivable_pt_lim f' x (f'' x))
      (hb : forall x, Rabs (f'' x) ≤ B) (x : R).

    Let g (c : R) (s : R) : R := f (x + s) - f x - f' x * s - c * B / 2 * (s * s).
    Let g' (c : R) (s : R) : R := f' (x + s) - f' x - c * B * s.

    Lemma derivable_shift (u u' : R -> R) (hu : forall y, derivable_pt_lim u y (u' y)) (s : R)
      : derivable_pt_lim (fun t => u (x + t)) s (u' (x + s)).
    Proof.
      refine (limit_value _ _ _ _ _ (derivable_pt_lim_comp (fun t => x + t) u s
                (0 + 1) (u' (x + s)) _ (hu (x + s)))).
      - ring_paths.
      - exact (derivable_pt_lim_plus _ _ s _ _ (derivable_pt_lim_const x s) (derivable_pt_lim_id s)).
    Qed.

    Lemma derivable_g (c s : R) : derivable_pt_lim (g c) s (g' c s).
    Proof.
      refine (limit_value _ _ _ _ _
                (derivable_pt_lim_minus _ _ s _ _
                   (derivable_pt_lim_minus _ _ s _ _
                      (derivable_pt_lim_minus _ _ s _ _ (derivable_shift f f' hd s)
                         (derivable_pt_lim_const (f x) s))
                      (derivable_pt_lim_scal (f' x) _ s _ (derivable_pt_lim_id s)))
                   (derivable_pt_lim_scal (c * B / 2) _ s _
                      (derivable_pt_lim_mult _ _ s _ _ (derivable_pt_lim_id s)
                         (derivable_pt_lim_id s))))).
      unfold g'. field_paths; apply Rlt_Req_neq'; exact Rlt_0_2.
    Qed.

    Lemma g_zero (c : R) : g c 0 = 0.
    Proof. unfold g. rewrite Rplus_0_r. ring_paths. Qed.

    Lemma tangent_slope (s : R) : Rabs (f' (x + s) - f' x) ≤ B * Rabs s.
    Proof.
      refine (Rle_rewrite_r (ap (fun z => B * Rabs z) _) (abs_increment_le f' f'' B hd' hb x (x + s))).
      ring_paths.
    Qed.

    (** On each side of [0], [g' c s] has the sign of [c s] or its opposite. *)
    Lemma slope_signs (s : R)
      : (0 ≤ s -> (g' 1 s ≤ 0) * (0 ≤ g' (- (1)) s))
        * (s ≤ 0 -> (0 ≤ g' 1 s) * (g' (- (1)) s ≤ 0)).
    Proof.
      pose proof (tangent_slope s) as ts. unfold g'.
      pose proof (Rle_abs (f' (x + s) - f' x)) as a1.
      pose proof (Rabs_opp_le (f' (x + s) - f' x)) as a2.
      assert (e1 : 1 * B * s = B * s) by ring_paths.
      assert (e2 : - (1) * B * s = - (B * s)) by ring_paths.
      rewrite e1, e2. split; intro hs.
      - rewrite (Rabs_pos_eq s hs) in ts. split; linarith.
      - rewrite (Rabs_left1 s hs) in ts.
        assert (e3 : B * - s = - (B * s)) by ring_paths. rewrite e3 in ts. split; linarith.
    Qed.

    Theorem taylor1_bound (t : R) : Rabs (f (x + t) - f x - f' x * t) ≤ B * (t * t) / 2.
    Proof.
      assert (inc : forall c a b, (forall s, a < s -> s < b -> 0 ≤ g' c s) -> a ≤ b
                    -> g c a ≤ g c b).
      { intros c a b hs ab. exact (increasing_of_deriv (g c) (g' c) (derivable_g c) a b hs ab). }
      assert (dec : forall c a b, (forall s, a < s -> s < b -> g' c s ≤ 0) -> a ≤ b
                    -> g c b ≤ g c a).
      { intros c a b hs ab.
        refine (_ (increasing_of_deriv (fun s => - g c s) (fun s => - g' c s)
                     (fun s => derivable_pt_lim_opp _ s _ (derivable_g c s)) a b
                     (fun s p q => _) ab)).
        - cbv beta. intro h. linarith.
        - pose proof (hs s p q). cbv beta. linarith. }
      pose proof (g_zero 1) as z1. pose proof (g_zero (- (1))) as z2.
      assert (e1 : g 1 t = f (x + t) - f x - f' x * t - B * (t * t) / 2).
      { unfold g. field_paths; apply Rlt_Req_neq'; exact Rlt_0_2. }
      assert (e2 : g (- (1)) t = f (x + t) - f x - f' x * t + B * (t * t) / 2).
      { unfold g. field_paths; apply Rlt_Req_neq'; exact Rlt_0_2. }
      destruct (Rle_lt_dec 0 t) as [ht | ht].
      - pose proof (dec 1 0 t (fun s p _ => fst (fst (slope_signs s) (Rlt_le_incl _ _ p))) ht) as u1.
        pose proof (inc (- (1)) 0 t (fun s p _ => snd (fst (slope_signs s) (Rlt_le_incl _ _ p))) ht)
          as u2.
        rewrite e1, z1 in u1. rewrite e2, z2 in u2. apply Rabs_le; linarith.
      - pose proof (inc 1 t 0 (fun s _ q => fst (snd (slope_signs s) (Rlt_le_incl _ _ q)))
                      (Rlt_le_incl _ _ ht)) as u1.
        pose proof (dec (- (1)) t 0 (fun s _ q => snd (snd (slope_signs s) (Rlt_le_incl _ _ q)))
                      (Rlt_le_incl _ _ ht)) as u2.
        rewrite e1, z1 in u1. rewrite e2, z2 in u2. apply Rabs_le; linarith.
    Qed.

  End Second.

  (** * 3. Examples *)

  (** The identity moves by exactly the distance. *)
  Example abs_increment_id (x y : R) : Rabs (y - x) ≤ 1 * Rabs (y - x)
    := abs_increment_le (fun s => s) (fun _ => 1) 1 derivable_pt_lim_id
         (fun _ => Rle_rewrite_l Rabs_R1^ (Rle_refl 1)) x y.

End DerivativeBound.
