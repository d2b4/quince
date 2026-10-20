(** The mean value theorem and its consequences. For [a < b] and a
    function continuous on [a, b] and derivable inside, some point
    inside has derivative (f b - f a) / (b - a): Rolle's theorem applied
    to [f] minus the chord. A function whose derivative is non-negative
    inside an interval increases on it, in particular one with a
    derivative everywhere, and one whose derivative is zero is
    constant.

    Original. The statements follow Rocq Stdlib's MVT.v
    ([MVT_cor1], [derive_increasing_interv], [null_derivative_loc]) with
    the truncated existential in place of Stdlib's [exists]; nothing is
    copied.

    Contents:
    1. The mean value theorem
    2. Monotonicity from the sign of the derivative

    Layer: Analysis.
    Dependencies: Reals Axioms, Ring, Order, Inequalities; Analysis
    FunctionLimits, Continuity, Derivatives, ExtremeValue, Rolle;
    Hierarchy Operations, Notations; HoTT Basics, Types, Truncations,
    ExcludedMiddle; Stdlib Setoid, Morphisms, Ring, Field.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Analysis Require Import FunctionLimits Continuity Derivatives ExtremeValue Rolle.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

Section MeanValue.

  Context `{ExcludedMiddle}.

  (** * 1. The mean value theorem *)

  Theorem MVT (f : R -> R) (a b : R) (hab : a < b) (hc : continuous_on f a b)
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
    { unfold g, k. field_paths. exact (Rlt_Req_neq' _ pba). }
    refine (Trunc_functor (-1) _ (Rolle g a b hab hg pg eg)). intros [c [[p q] H0]].
    exists c. refine ((p, q), _). destruct (pr c p q) as [l Hd].
    pose proof (uniqueness_limite g c _ _ (derivable_pt_lim_minus f _ c l _ Hd (dchord c)) H0) as e.
    refine (transport (derivable_pt_lim f c) _ Hd).
    transitivity (l - k * (1 - 0) + k); [ring_paths |]. rewrite e. ring_paths.
  Qed.

  (** * 2. Monotonicity from the sign of the derivative *)

  Theorem derive_increasing_interv (f : R -> R) (a b : R) (hc : continuous_on f a b)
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
    { field_paths. exact (Rlt_Req_neq' _ pyx). }
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rplus_le_compat_r _ _ (f x) (Rle_rewrite_r e' h))));
      ring_paths.
  Qed.

  (** A function with a derivative everywhere, non-negative on [[a, b]],
      increases on [[a, b]]. *)
  Lemma increasing_of_deriv (f f' : R -> R) (hd : forall x, derivable_pt_lim f x (f' x))
    (a b : R) (hn : forall x, a < x -> x < b -> 0 ≤ f' x) (hab : a ≤ b)
    : f a ≤ f b.
  Proof.
    exact (derive_increasing_interv f a b (fun x _ _ => derivable_continuous_pt f x _ (hd x))
             (fun x p q => (f' x; (hd x, hn x p q))) a b (Rle_refl a) (Rle_refl b) hab).
  Qed.

  Theorem null_derivative_loc (f : R -> R) (a b : R) (hc : continuous_on f a b)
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

End MeanValue.
