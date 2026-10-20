(** The real inequalities behind Hoeffding's lemma. For [p] in [[0, 1]]
    and any real [h], [(1 - p) e^{-p h} + p e^{(1 - p) h} ≤ e^{h²/8}]:
    the function [g h = h²/8 + p h - ln (1 - p + p e^h)] vanishes at [0]
    with its derivative, and its second derivative is
    [1/4 - q (1 - q) = (1/2 - q)²] for [q = p e^h / (1 - p + p e^h)], so
    [g] decreases up to [0] and increases after it. With the chord bound
    of the convex [exp] on an interval [[a, b]] around [0], this gives
    [(b e^{λ a} - a e^{λ b}) / (b - a) ≤ e^{λ² (b - a)² / 8}].

    Original, following Boucheron, Lugosi and Massart, *Concentration
    Inequalities* (2013), Lemma 2.2, for the statement; the proof by the
    sign of [g''] is the textbook one.

    Contents:
    1. Monotonicity on the whole line
    2. The logarithm of the two-point moment generating function
    3. Hoeffding's real inequality
    4. The chord bound

    Layer: Analysis.
    Dependencies: Reals Axioms, Ring, Order, Inequalities; Numbers
    Linarith; Analysis Exp, Ln, Continuity, Derivatives, ExpDerivative,
    LnDerivative, ExtremeValue, MeanValue; Hierarchy Operations, OrderedRing,
    Notations; HoTT Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Continuity Derivatives ExpDerivative LnDerivative
  ExtremeValue MeanValue.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** Positivity of the constants [2] and [4] and their products, as the
    side conditions of [field_paths] state them. *)
Ltac hb_nonzero :=
  repeat split; apply Rlt_Req_neq'; repeat apply Rmult_lt_0_compat; exact Rlt_0_2.

(** * 1. Monotonicity on the whole line *)

Section Monotone.

  Context `{ExcludedMiddle}.

  (** A function with a derivative everywhere, non-negative on [[a, b]],
      increases on [[a, b]]. *)
  Lemma increasing_of_deriv (f f' : R -> R) (hd : forall x, derivable_pt_lim f x (f' x))
    (a b : R) (hn : forall x, a < x -> x < b -> 0 ≤ f' x) (hab : a ≤ b)
    : f a ≤ f b.
  Proof.
    exact (derive_increasing_interv f a b (fun x _ _ => derivable_continuous_pt f x _ (hd x))
             (fun x p q => (f' x; (hd x, hn x p q))) a b (Rle_refl a) (Rle_refl b) hab).
  Qed.

End Monotone.

(** * 2. The logarithm of the two-point moment generating function *)

Section TwoPoint.

  Context (p : R) (p0 : 0 ≤ p) (p1 : p ≤ 1).

  Definition hb_den (h : R) : R := 1 - p + p * exp h.

  Lemma hb_den_pos (h : R) : 0 < hb_den h.
  Proof.
    unfold hb_den. pose proof (exp_pos h) as e. destruct (Rle_lt_dec 1 (exp h)) as [l | l].
    - assert (m : 0 ≤ p * (exp h - 1)) by (apply Rmult_le_pos; linarith).
      assert (z : p * (exp h - 1) = p * exp h - p) by ring_paths. rewrite z in m. linarith.
    - assert (m : 0 ≤ (1 - p) * (1 - exp h)) by (apply Rmult_le_pos; linarith).
      assert (z : (1 - p) * (1 - exp h) = 1 - p - exp h + p * exp h) by ring_paths.
      rewrite z in m. linarith.
  Qed.

  Definition hb_q (h : R) : R := p * exp (h - ln (hb_den h)).

  Definition hb_g (h : R) : R := h * h / (2 * 4) + p * h - ln (hb_den h).

  Definition hb_g' (h : R) : R := h / 4 + p - hb_q h.

  Lemma hb_q_val (h : R) : hb_q h = / hb_den h * (p * exp h).
  Proof.
    unfold hb_q. rewrite (exp_plus h (- ln (hb_den h))), exp_Ropp, (exp_ln _ (hb_den_pos h)).
    ring_paths.
  Qed.

  Lemma deriv_hb_den (h : R) : derivable_pt_lim hb_den h (p * exp h).
  Proof.
    refine (transport (derivable_pt_lim hb_den h) _
              (derivable_pt_lim_plus (fun _ => 1 - p) (fun y => p * exp y) h 0 _
                 (derivable_pt_lim_const _ h) (derivable_pt_lim_scal p exp h _ (derivable_pt_lim_exp h)))).
    ring_paths.
  Qed.

  Lemma deriv_hb_g (h : R) : derivable_pt_lim hb_g h (hb_g' h).
  Proof.
    pose proof (derivable_pt_lim_scal (/ (2 * 4)) (fun y => y * y) h _
                  (derivable_pt_lim_mult (fun y => y) (fun y => y) h 1 1
                     (derivable_pt_lim_id h) (derivable_pt_lim_id h))) as d1.
    pose proof (derivable_pt_lim_scal p (fun y => y) h 1 (derivable_pt_lim_id h)) as d2.
    pose proof (derivable_pt_lim_ln_comp hb_den h _ (hb_den_pos h) (deriv_hb_den h)) as d3.
    pose proof (derivable_pt_lim_minus _ _ h _ _ (derivable_pt_lim_plus _ _ h _ _ d1 d2) d3) as d.
    refine (derivable_pt_lim_ext _ hb_g h _ (fun y => _) (transport (derivable_pt_lim _ h) _ d)).
    - unfold hb_g. ring_paths.
    - unfold hb_g'. rewrite hb_q_val. field_paths.
      repeat split; first [exact (Rlt_Req_neq' _ (hb_den_pos h)) | hb_nonzero].
  Qed.

  Lemma deriv_hb_q (h : R) : derivable_pt_lim hb_q h (hb_q h * (1 - hb_q h)).
  Proof.
    pose proof (derivable_pt_lim_ln_comp hb_den h _ (hb_den_pos h) (deriv_hb_den h)) as d3.
    pose proof (derivable_pt_lim_scal p _ h _
                  (derivable_pt_lim_exp_comp _ h _
                     (derivable_pt_lim_minus (fun y => y) _ h _ _ (derivable_pt_lim_id h) d3))) as d.
    refine (transport (derivable_pt_lim hb_q h) _ d).
    rewrite <- (hb_q_val h). unfold hb_q. ring_paths.
  Qed.

  Lemma deriv_hb_g' (h : R)
    : derivable_pt_lim hb_g' h ((/ 2 - hb_q h) * (/ 2 - hb_q h)).
  Proof.
    pose proof (derivable_pt_lim_minus _ _ h _ _
                  (derivable_pt_lim_plus _ _ h _ _
                     (derivable_pt_lim_scal (/ 4) (fun y => y) h _ (derivable_pt_lim_id h))
                     (derivable_pt_lim_const p h))
                  (deriv_hb_q h)) as d.
    refine (derivable_pt_lim_ext _ hb_g' h _ (fun y => _) (transport (derivable_pt_lim _ h) _ d)).
    - unfold hb_g'. ring_paths.
    - field_paths. hb_nonzero.
  Qed.

  Lemma hb_den_0 : hb_den 0 = 1.
  Proof. unfold hb_den. rewrite exp_0. ring_paths. Qed.

  Lemma hb_g_0 : hb_g 0 = 0.
  Proof. unfold hb_g. rewrite hb_den_0, ln_1. ring_paths. Qed.

  Lemma hb_g'_0 : hb_g' 0 = 0.
  Proof.
    unfold hb_g', hb_q. rewrite hb_den_0, ln_1.
    assert (z : 0 - 0 = 0) by ring_paths. rewrite z, exp_0. ring_paths.
  Qed.

End TwoPoint.

(** * 3. Hoeffding's real inequality *)

Section Inequality.

  Context `{ExcludedMiddle}.

  Theorem hb_g_nonneg (p : R) (p0 : 0 ≤ p) (p1 : p ≤ 1) (h : R) : 0 ≤ hb_g p h.
  Proof.
    assert (mono' : forall x y, x ≤ y -> hb_g' p x ≤ hb_g' p y).
    { intros x y xy.
      exact (increasing_of_deriv (hb_g' p) _ (deriv_hb_g' p p0 p1) x y (fun z _ _ => Rle_0_sqr _) xy). }
    destruct (Rle_lt_dec 0 h) as [l | l].
    - rewrite <- (hb_g_0 p). refine (increasing_of_deriv (hb_g p) _ (deriv_hb_g p p0 p1) 0 h _ l).
      intros x x0 _. rewrite <- (hb_g'_0 p). exact (mono' 0 x (Rlt_le_incl _ _ x0)).
    - assert (e : - hb_g p h ≤ - hb_g p 0).
      { refine (increasing_of_deriv (fun y => - hb_g p y) _
                  (fun y => derivable_pt_lim_opp _ y _ (deriv_hb_g p p0 p1 y)) h 0 _
                  (Rlt_le_incl _ _ l)).
        intros x _ x0. pose proof (mono' x 0 (Rlt_le_incl _ _ x0)) as m.
        rewrite (hb_g'_0 p) in m. linarith. }
      rewrite (hb_g_0 p) in e. linarith.
  Qed.

  Theorem hoeffding_real (p : R) (p0 : 0 ≤ p) (p1 : p ≤ 1) (h : R)
    : (1 - p) * exp (- (p * h)) + p * exp ((1 - p) * h) ≤ exp (h * h / (2 * 4)).
  Proof.
    pose proof (hb_g_nonneg p p0 p1 h) as g. unfold hb_g in g.
    assert (l : ln (hb_den p h) ≤ h * h / (2 * 4) + p * h) by linarith.
    pose proof (exp_le _ _ l) as e. rewrite (exp_ln _ (hb_den_pos p p0 p1 h)) in e.
    assert (eq1 : (1 - p) * exp (- (p * h)) + p * exp ((1 - p) * h)
                  = exp (- (p * h)) * hb_den p h).
    { unfold hb_den. assert (z : (1 - p) * h = - (p * h) + h) by ring_paths.
      rewrite z, exp_plus. ring_paths. }
    assert (eq2 : exp (h * h / (2 * 4)) = exp (- (p * h)) * exp (h * h / (2 * 4) + p * h)).
    { rewrite <- exp_plus. apply ap. ring_paths. }
    rewrite eq1, eq2. exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos _)) e).
  Qed.

  (** * 4. The chord bound *)

  (** On [[a, b]], [exp (λ x)] lies below its chord. *)
  Lemma exp_chord (lam a b x : R) (hab : a < b) (ax : a ≤ x) (xb : x ≤ b)
    : exp (lam * x) ≤ ((b - x) * exp (lam * a) + (x - a) * exp (lam * b)) / (b - a).
  Proof.
    assert (tan : forall s t, exp s * (1 + (t - s)) ≤ exp t).
    { intros s t. assert (z : exp t = exp s * exp (t - s))
        by (rewrite <- exp_plus; apply ap; ring_paths).
      rewrite z. exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos _)) (exp_ineq1_le _)). }
    assert (t1 := Rmult_le_compat_l (b - x) _ _ ltac:(linarith) (tan (lam * x) (lam * a))).
    assert (t2 := Rmult_le_compat_l (x - a) _ _ ltac:(linarith) (tan (lam * x) (lam * b))).
    assert (key : (b - a) * exp (lam * x) ≤ (b - x) * exp (lam * a) + (x - a) * exp (lam * b)).
    { assert (z : (b - a) * exp (lam * x)
                  = (b - x) * (exp (lam * x) * (1 + (lam * a - lam * x)))
                    + (x - a) * (exp (lam * x) * (1 + (lam * b - lam * x)))) by ring_paths.
      rewrite z. exact (Rplus_le_compat _ _ _ _ t1 t2). }
    assert (ba : 0 < b - a) by linarith.
    assert (z : exp (lam * x) = (b - a) * exp (lam * x) * / (b - a))
      by (field_paths; exact (Rlt_Req_neq' _ ba)).
    rewrite z. exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ ba)) key).
  Qed.

  (** Between [a] and [b], [exp (λ y)] is at most [exp (λ a) + exp (λ b)]. *)
  Lemma exp_between (lam a b y : R) (ay : a ≤ y) (yb : y ≤ b)
    : exp (lam * y) ≤ exp (lam * a) + exp (lam * b).
  Proof.
    pose proof (exp_pos (lam * a)) as pa. pose proof (exp_pos (lam * b)) as pb.
    destruct (Rle_lt_dec 0 lam) as [s | s].
    - pose proof (exp_le _ _ (Rmult_le_compat_l _ _ _ s yb)). linarith.
    - assert (nl : 0 ≤ - lam) by linarith.
      assert (m : - lam * a ≤ - lam * y) by exact (Rmult_le_compat_l _ _ _ nl ay).
      assert (z1 : - lam * a = - (lam * a)) by ring_paths.
      assert (z2 : - lam * y = - (lam * y)) by ring_paths.
      rewrite z1, z2 in m. assert (m' : lam * y ≤ lam * a) by linarith.
      pose proof (exp_le _ _ m'). linarith.
  Qed.

  Theorem hoeffding_chord (lam a b : R) (hab : a < b) (a0 : a ≤ 0) (b0 : 0 ≤ b)
    : (b * exp (lam * a) - a * exp (lam * b)) / (b - a)
      ≤ exp (lam * lam * ((b - a) * (b - a)) / (2 * 4)).
  Proof.
    assert (ba : 0 < b - a) by linarith.
    assert (na : 0 ≤ - a) by linarith.
    assert (p0 : 0 ≤ - a / (b - a))
      by exact (Rmult_le_pos _ _ na (Rlt_le_incl _ _ (Rinv_pos _ ba))).
    assert (q0 : 0 ≤ b / (b - a))
      by exact (Rmult_le_pos _ _ b0 (Rlt_le_incl _ _ (Rinv_pos _ ba))).
    assert (e1 : 1 - - a / (b - a) = b / (b - a)) by (field_paths; exact (Rlt_Req_neq' _ ba)).
    rewrite <- e1 in q0. assert (p1 : - a / (b - a) ≤ 1) by linarith.
    pose proof (hoeffding_real _ p0 p1 (lam * (b - a))) as hr.
    assert (e2 : - (- a / (b - a) * (lam * (b - a))) = lam * a)
      by (field_paths; exact (Rlt_Req_neq' _ ba)).
    assert (e3 : (1 - - a / (b - a)) * (lam * (b - a)) = lam * b)
      by (field_paths; exact (Rlt_Req_neq' _ ba)).
    assert (e4 : lam * (b - a) * (lam * (b - a)) / (2 * 4)
                 = lam * lam * ((b - a) * (b - a)) / (2 * 4)) by ring_paths.
    rewrite e2, e3, e4, e1 in hr.
    assert (z : (b * exp (lam * a) - a * exp (lam * b)) / (b - a)
                = b / (b - a) * exp (lam * a) + - a / (b - a) * exp (lam * b))
      by (field_paths; exact (Rlt_Req_neq' _ ba)).
    rewrite z. exact hr.
  Qed.

End Inequality.

Example hb_den_at_0 (p : R) : hb_den p 0 = 1 - p + p * exp 0 := idpath.
