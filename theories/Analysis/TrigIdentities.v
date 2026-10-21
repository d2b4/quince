(** The trigonometric identities: [sin² x + cos² x = 1], [sin] odd and
    [cos] even, and the addition formulas. Each follows from one lemma:
    if [f' = h] and [h' = - f] everywhere then [f² + h²] has derivative
    [2 f h - 2 h f = 0], so it is constant by the mean value theorem, and
    if [f 0 = h 0 = 0] then [f] and [h] vanish everywhere. With [f = sin]
    and [h = cos] the constant is [1]. For parity take
    [f x = sin (- x) + sin x] and [h x = cos x - cos (- x)]; for the
    addition formulas at fixed [y],
    [f x = sin (x + y) - (sin x cos y + cos x sin y)] and
    [h x = cos (x + y) - (cos x cos y - sin x sin y)].

    Original; textbook statements and the textbook proof by
    derivatives. Under [ExcludedMiddle], as the derivatives of
    [TrigDerivative] and the mean value theorem are.

    Contents:
    1. A zero derivative
    2. Solutions of [f' = h], [h' = - f]
    3. The identities

    Layer: Analysis.
    Dependencies: Reals Axioms, Ring, Order, Inequalities, Abs,
    AbsTriangle; Analysis Derivatives, ChainRule, ExtremeValue,
    MeanValue, TaylorPoly, TrigSeries, TrigDerivative; Numbers Linarith;
    Hierarchy Operations, Notations, OrderedRing, OrderedSquares; HoTT Basics, Types,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedRing OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Derivatives ChainRule ExtremeValue MeanValue TaylorPoly
  TrigSeries TrigDerivative.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

Section Identities.

  Context `{ExcludedMiddle}.

  (** * 1. A zero derivative *)

  Lemma deriv_zero_const (f : R -> R) (hf : forall x, derivable_pt_lim f x 0) (x : R)
    : f x = f 0.
  Proof.
    pose proof (Rle_abs x) as h1. pose proof (Rabs_opp_le x) as h2.
    pose proof (Rabs_pos x) as h3.
    assert (hc : continuous_on f (- (Rabs x + 1)) (Rabs x + 1)).
    { intros y _ _. exact (derivable_continuous_pt f y 0 (hf y)). }
    pose proof (null_derivative_loc f _ _ hc (fun y _ _ => hf y)) as hn.
    destruct (Rle_lt_dec x 0) as [h | h].
    - apply hn; [linarith | linarith | exact h].
    - symmetry. apply hn; [linarith | linarith | exact (Rlt_le_incl _ _ h)].
  Qed.

  (** * 2. Solutions of [f' = h], [h' = - f] *)

  Section Harmonic.

    Context (f h : R -> R) (hf : forall x, derivable_pt_lim f x (h x))
      (hh : forall x, derivable_pt_lim h x (- f x)).

    Lemma harmonic_sq_const (x : R) : f x * f x + h x * h x = f 0 * f 0 + h 0 * h 0.
    Proof.
      apply (deriv_zero_const (fun y => f y * f y + h y * h y)). intro y.
      refine (derivable_pt_lim_value _ _ _ _ _
                (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_mult _ _ _ _ _ (hf y) (hf y))
                   (derivable_pt_lim_mult _ _ _ _ _ (hh y) (hh y)))).
      ring_paths.
    Qed.

    Lemma harmonic_zero (f0 : f 0 = 0) (h0 : h 0 = 0) (x : R) : (f x = 0) * (h x = 0).
    Proof.
      pose proof (harmonic_sq_const x) as e. rewrite f0, h0 in e.
      assert (e' : f x * f x + h x * h x = 0) by (refine (e @ _); ring_paths).
      pose proof (Rle_0_sqr (f x)) as p. pose proof (Rle_0_sqr (h x)) as q.
      pose proof (Rle_rewrite_l e'^ (Rle_refl 0)) as le.
      assert (ef : f x * f x = 0) by (apply Rle_antisym; [linarith | exact p]).
      assert (eh : h x * h x = 0) by (apply Rle_antisym; [linarith | exact q]).
      exact (square_zero (f x) ef, square_zero (h x) eh).
    Qed.

  End Harmonic.

  (** * 3. The identities *)

  Theorem sin2_cos2 (x : R) : sin x * sin x + cos x * cos x = 1.
  Proof.
    refine (harmonic_sq_const sin cos derivable_pt_lim_sin derivable_pt_lim_cos x @ _).
    rewrite sin_0, cos_0. ring_paths.
  Qed.

  Lemma derivable_pt_lim_reflect (g g' : R -> R) (hg : forall x, derivable_pt_lim g x (g' x))
    (x : R) : derivable_pt_lim (fun t => g (- t)) x (- g' (- x)).
  Proof.
    refine (derivable_pt_lim_value _ _ _ _ _
              (derivable_pt_lim_comp (fun t => - t) g x _ _
                 (derivable_pt_lim_opp _ _ _ (derivable_pt_lim_id x)) (hg (- x)))).
    ring_paths.
  Qed.

  Lemma derivable_pt_lim_shift (g g' : R -> R) (hg : forall x, derivable_pt_lim g x (g' x))
    (y x : R) : derivable_pt_lim (fun t => g (t + y)) x (g' (x + y)).
  Proof.
    refine (derivable_pt_lim_value _ _ _ _ _
              (derivable_pt_lim_comp (fun t => t + y) g x _ _
                 (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_id x)
                    (derivable_pt_lim_const y x)) (hg (x + y)))).
    ring_paths.
  Qed.

  Theorem sin_cos_neg (x : R) : (sin (- x) = - sin x) * (cos (- x) = cos x).
  Proof.
    pose (F t := sin (- t) + sin t). pose (G t := cos t - cos (- t)).
    assert (hF : forall t, derivable_pt_lim F t (G t)).
    { intro t. refine (derivable_pt_lim_value _ _ _ _ _
                         (derivable_pt_lim_plus _ _ _ _ _
                            (derivable_pt_lim_reflect sin cos derivable_pt_lim_sin t)
                            (derivable_pt_lim_sin t))).
      unfold G. ring_paths. }
    assert (hG : forall t, derivable_pt_lim G t (- F t)).
    { intro t. refine (derivable_pt_lim_value _ _ _ _ _
                         (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_cos t)
                            (derivable_pt_lim_reflect cos (fun u => - sin u)
                               derivable_pt_lim_cos t))).
      unfold F. ring_paths. }
    assert (F0 : F 0 = 0) by (unfold F; rewrite Ropp_0, sin_0; ring_paths).
    assert (G0 : G 0 = 0) by (unfold G; rewrite Ropp_0; ring_paths).
    destruct (harmonic_zero F G hF hG F0 G0 x) as [e1 e2]. unfold F, G in e1, e2.
    split.
    - refine (_ @ ap (fun z => z - sin x) e1 @ _); ring_paths.
    - refine (_ @ ap (fun z => cos (- x) + z) e2^ @ _); ring_paths.
  Qed.

  Theorem sin_cos_plus (x y : R)
    : (sin (x + y) = sin x * cos y + cos x * sin y) * (cos (x + y) = cos x * cos y - sin x * sin y).
  Proof.
    pose (F t := sin (t + y) - (sin t * cos y + cos t * sin y)).
    pose (G t := cos (t + y) - (cos t * cos y - sin t * sin y)).
    assert (hF : forall t, derivable_pt_lim F t (G t)).
    { intro t. refine (derivable_pt_lim_value _ _ _ _ _
                         (derivable_pt_lim_minus _ _ _ _ _
                            (derivable_pt_lim_shift sin cos derivable_pt_lim_sin y t)
                            (derivable_pt_lim_plus _ _ _ _ _
                               (derivable_pt_lim_mult _ _ _ _ _ (derivable_pt_lim_sin t)
                                  (derivable_pt_lim_const (cos y) t))
                               (derivable_pt_lim_mult _ _ _ _ _ (derivable_pt_lim_cos t)
                                  (derivable_pt_lim_const (sin y) t))))).
      unfold G. ring_paths. }
    assert (hG : forall t, derivable_pt_lim G t (- F t)).
    { intro t. refine (derivable_pt_lim_value _ _ _ _ _
                         (derivable_pt_lim_minus _ _ _ _ _
                            (derivable_pt_lim_shift cos (fun u => - sin u) derivable_pt_lim_cos y t)
                            (derivable_pt_lim_minus _ _ _ _ _
                               (derivable_pt_lim_mult _ _ _ _ _ (derivable_pt_lim_cos t)
                                  (derivable_pt_lim_const (cos y) t))
                               (derivable_pt_lim_mult _ _ _ _ _ (derivable_pt_lim_sin t)
                                  (derivable_pt_lim_const (sin y) t))))).
      unfold F. ring_paths. }
    assert (F0 : F 0 = 0) by (unfold F; rewrite Rplus_0_l, sin_0, cos_0; ring_paths).
    assert (G0 : G 0 = 0) by (unfold G; rewrite Rplus_0_l, sin_0, cos_0; ring_paths).
    destruct (harmonic_zero F G hF hG F0 G0 x) as [e1 e2]. unfold F, G in e1, e2.
    split.
    - refine (_ @ ap (fun z => z + (sin x * cos y + cos x * sin y)) e1 @ _); ring_paths.
    - refine (_ @ ap (fun z => z + (cos x * cos y - sin x * sin y)) e2 @ _); ring_paths.
  Qed.

End Identities.
