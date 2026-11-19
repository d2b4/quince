(** The mean value theorem and its consequences. For [a < b] and a
    function continuous on [a, b] and derivable inside, some point
    inside has derivative (f b - f a) / (b - a): Rolle's theorem applied
    to [f] minus the chord. A function whose derivative is non-negative
    inside an interval increases on it, in particular one with a
    derivative everywhere, and one whose derivative is zero is
    constant. Further consequences: a function with a zero derivative
    on all of [R] is constant; one with a positive derivative inside an
    interval is strictly increasing on it; two functions ordered at [0]
    with ordered derivatives stay ordered on [[0, ∞)]; and a derivative
    at most [B] bounds every increment by [B] times its length.

    Original. The statements follow Rocq Stdlib's MVT.v
    ([MVT_cor1], [derive_increasing_interv], [null_derivative_loc]) with
    the truncated existential in place of Stdlib's [exists]; nothing is
    copied.

    Contents:
    1. The mean value theorem
    2. Monotonicity from the sign of the derivative
    3. Comparison, strict monotonicity and bounded derivatives

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import FunctionLimits Continuity Derivatives ExtremeValue Rolle
  MonotoneInverse.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

Section MeanValue.

  (** * 1. The mean value theorem *)

  Theorem MVT `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (a b : R) (hab : a < b) (hc : continuous_on f a b)
    (pr : forall x, a < x -> x < b -> {l : R & derivable_pt_lim f x l})
    : merely {c : R & prod (prod (a < c) (c < b)) (derivable_pt_lim f c ((f b - f a) / (b - a)))}.
  Proof.
    pose proof (Rlt_minus_pos _ _ hab) as pba.
    set (k := (f b - f a) / (b - a)).
    set (g := fun x => f x - k * (x - a)).
    assert (dchord : forall x, derivable_pt_lim (fun y => k * (y - a)) x (k * (1 - 0))).
    { intro x. exact (derivable_pt_lim_scal k _ x _
                        (derivable_pt_lim_minus _ _ x 1 0 (derivable_pt_lim_id x)
                           (derivable_pt_lim_const a x))). }
    assert (hg : continuous_on g a b).
    { intros x h1 h2. exact (continuity_pt_minus f _ x (hc x h1 h2)
                              (continuity_pt_scal k _ x (continuity_pt_minus _ _ x
                                 (continuity_pt_id x) (continuity_pt_const a x)))). }
    assert (pg : forall x, a < x -> x < b -> {l : R & derivable_pt_lim g x l}).
    { intros x p q. destruct (pr x p q) as [l Hd].
      exact (l - k * (1 - 0); derivable_pt_lim_minus f _ x l _ Hd (dchord x)). }
    assert (eg : g a = g b).
    { unfold g, k. cfield_paths. exact (Rlt_neq _ pba). }
    refine (Trunc_functor (-1) _ (Rolle g a b hab hg pg eg)). intros [c [[p q] H0]].
    exists c. refine ((p, q), _). destruct (pr c p q) as [l Hd].
    pose proof (uniqueness_limite g c _ _ (derivable_pt_lim_minus f _ c l _ Hd (dchord c)) H0) as e.
    refine (transport (derivable_pt_lim f c) _ Hd).
    transitivity (l - k * (1 - 0) + k); [cring_paths |]. rewrite e. cring_paths.
  Qed.

  (** * 2. Monotonicity from the sign of the derivative *)

  Theorem derive_increasing_interv `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (a b : R) (hc : continuous_on f a b)
    (pr : forall x, a < x -> x < b -> {l : R & prod (derivable_pt_lim f x l) (0 ≤ l)})
    : forall x y, a ≤ x -> y ≤ b -> x ≤ y -> f x ≤ f y.
  Proof.
    intros x y ax yb [xy | e]; [| destruct e; exact (Rle_refl _)].
    pose proof (Rlt_minus_pos _ _ xy) as pyx.
    refine (Trunc_rec _ (MVT f x y xy (fun z h1 h2 => hc z (Rle_trans _ _ _ ax h1)
                                         (Rle_trans _ _ _ h2 yb))
                           (fun z p q => let w := pr z (Rle_lt_trans _ _ _ ax p)
                                                      (Rlt_le_trans _ _ _ q yb)
                                         in (w.1; fst w.2)))).
    intros [c [[p q] Hk]].
    destruct (pr c (Rle_lt_trans _ _ _ ax p) (Rlt_le_trans _ _ _ q yb)) as [l [Hd nn]].
    pose proof (uniqueness_limite f c _ _ Hd Hk) as e.
    pose proof (Rmult_le_pos _ _ (transport (fun w => 0 ≤ w) e nn) (Rlt_le_incl _ _ pyx)) as h.
    assert (e' : (f y - f x) / (y - x) * (y - x) = f y - f x).
    { cfield_paths. exact (Rlt_neq _ pyx). }
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rplus_le_compat_r _ _ (f x) (Rle_rewrite_r e' h))));
      cring_paths.
  Qed.

  (** A function with a derivative everywhere, non-negative on [[a, b]],
      increases on [[a, b]]. *)
  Lemma increasing_of_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : R -> R) (hd : forall x, derivable_pt_lim f x (f' x))
    (a b : R) (hn : forall x, a < x -> x < b -> 0 ≤ f' x) (hab : a ≤ b)
    : f a ≤ f b.
  Proof.
    exact (derive_increasing_interv f a b (fun x _ _ => derivable_continuous_pt f x _ (hd x))
             (fun x p q => (f' x; (hd x, hn x p q))) a b (Rle_refl a) (Rle_refl b) hab).
  Qed.

  Theorem null_derivative_loc `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (a b : R) (hc : continuous_on f a b)
    (pr : forall x, a < x -> x < b -> derivable_pt_lim f x 0)
    : forall x y, a ≤ x -> y ≤ b -> x ≤ y -> f x = f y.
  Proof.
    intros x y ax yb xy. apply Rle_antisym.
    - exact (derive_increasing_interv f a b hc (fun z p q => (0; (pr z p q, Rle_refl 0)))
               x y ax yb xy).
    - pose proof (derive_increasing_interv (fun z => - f z) a b
                    (fun z h1 h2 => continuity_pt_opp f z (hc z h1 h2))
                    (fun z p q => (- 0; (derivable_pt_lim_opp f z 0 (pr z p q),
                                          Rle_rewrite_r Ropp_0^ (Rle_refl 0))))
                    x y ax yb xy) as h.
      exact (Rle_rewrite_l (Ropp_involutive _) (Rle_rewrite_r (Ropp_involutive _)
               (Ropp_le_contravar _ _ h))).
  Qed.

  (** * 3. Comparison, strict monotonicity and bounded derivatives *)

  (** A function whose derivative is [0] everywhere is constant. *)
  Lemma deriv_zero_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (hf : forall x, derivable_pt_lim f x 0) (x : R)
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

  (** A function derivable on [[a, b]] with a non-negative derivative
      inside it is at least [f a] at [b]. *)
  Lemma increasing_of_deriv_on `{lem : ExcludedMiddle} `{ua : Univalence} (f f' : R -> R) (a b : R)
    (hd : forall x, a ≤ x -> x ≤ b -> derivable_pt_lim f x (f' x))
    (hn : forall x, a < x -> x < b -> 0 ≤ f' x) (hab : a ≤ b)
    : f a ≤ f b.
  Proof.
    exact (derive_increasing_interv f a b (fun x p q => derivable_continuous_pt _ x _ (hd x p q))
             (fun x p q => (f' x; (hd x (Rlt_le_incl _ _ p) (Rlt_le_incl _ _ q), hn x p q)))
             a b (Rle_refl a) (Rle_refl b) hab).
  Qed.

  (** If [f 0 ≤ g 0] and [f' ≤ g'] on [(0, ∞)] then [f ≤ g] on [[0, ∞)]. *)
  Lemma deriv_compare `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' g g' : R -> R) (hf : forall t, derivable_pt_lim f t (f' t))
    (hg : forall t, derivable_pt_lim g t (g' t)) (h0 : f 0 ≤ g 0)
    (h : forall t, 0 < t -> f' t ≤ g' t) (x : R) (hx : 0 ≤ x)
    : f x ≤ g x.
  Proof.
    assert (hn : forall t, 0 < t -> t < x -> 0 ≤ g' t - f' t).
    { intros t p _. pose proof (h t p). linarith. }
    pose proof (increasing_of_deriv (fun t => g t - f t) (fun t => g' t - f' t)
                  (fun t => derivable_pt_lim_minus _ _ t _ _ (hg t) (hf t)) 0 x hn hx) as k.
    cbn beta in k. linarith.
  Qed.

  (** A function continuous on [[a, b]] whose derivative is positive on
      [(a, b)] is strictly increasing on [[a, b]]. *)
  Lemma strict_incr_of_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : R -> R) (a b : R) (hc : continuous_on f a b)
    (hd : forall x, a < x -> x < b -> derivable_pt_lim f x (f' x))
    (hp : forall x, a < x -> x < b -> 0 < f' x)
    : strict_incr_on f a b.
  Proof.
    intros x y ax xy yb.
    assert (hd' : forall z, x < z -> z < y -> derivable_pt_lim f z (f' z))
      by (intros z p q; exact (hd z (Rle_lt_trans _ _ _ ax p) (Rlt_le_trans _ _ _ q yb))).
    refine (Trunc_rec _ (MVT f x y xy (fun z p q => hc z (Rle_trans _ _ _ ax p) (Rle_trans _ _ _ q yb))
                           (fun z p q => (f' z; hd' z p q)))).
    intros [c [[p q] Hk]].
    pose proof (uniqueness_limite f c _ _ (hd' c p q) Hk) as e.
    pose proof (hp c (Rle_lt_trans _ _ _ ax p) (Rlt_le_trans _ _ _ q yb)) as pc.
    rewrite e in pc. pose proof (Rlt_minus_pos _ _ xy) as pyx.
    pose proof (Rmult_lt_0_compat _ _ pc pyx) as k.
    assert (e' : (f y - f x) / (y - x) * (y - x) = f y - f x).
    { cfield_paths. exact (Rlt_neq _ pyx). }
    rewrite e' in k. linarith.
  Qed.

  (** A derivative at most [B] everywhere bounds the increment over
      [[x, y]] by [B (y - x)]. *)
  Lemma increment_le_of_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (f f' : R -> R) (B : R)
    (hd : forall x, derivable_pt_lim f x (f' x)) (hb : forall x, f' x ≤ B)
    (x y : R) (xy : x ≤ y)
    : f y - f x ≤ B * (y - x).
  Proof.
    refine (_ (increasing_of_deriv (fun s => B * s - f s) (fun s => B * 1 - f' s)
                 (fun s => derivable_pt_lim_minus _ _ s _ _
                             (derivable_pt_lim_scal B _ s 1 (derivable_pt_lim_id s)) (hd s))
                 x y (fun s _ _ => _) xy)).
    - cbv beta. intro h.
      assert (e : B * (y - x) = B * y - B * x) by cring_paths. rewrite e. linarith.
    - pose proof (hb s). cbv beta. linarith.
  Qed.

End MeanValue.
