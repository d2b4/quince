(** The second form of the fundamental theorem of calculus: under
    [ExcludedMiddle], if [F] has derivative [f x] at every [x] of
    [[a, b]] and [f] is integrable there, the integral of [f] over
    [[a, b]] is [F b - F a]. On a piece [[u, c]] where [m ≤ f], the
    function [F x - m x] has non-negative derivative, so is increasing,
    and [m (c - u) ≤ F c - F u]; summing over the pieces, every lower
    sum is below [F b - F a], and likewise every upper sum is above.
    No continuity of [f] is assumed. As an instance, the integral of
    [exp] over [[a, b]] is [exp b - exp a].

    Original. The statement follows Rocq Stdlib's RiemannInt.v
    ([FTC_Riemann], rocq-stdlib 9.1.0), which asks for a continuously
    differentiable [F]; nothing is copied.

    Contents:
    1. Increments on a piece
    2. Darboux sums and increments
    3. The fundamental theorem

    Layer: Analysis.
    Dependencies: Reals Axioms, Derived, Ring, Order, Inequalities; Analysis
    Exp, ExpDerivative, Continuity, Derivatives, ExtremeValue,
    MeanValue, DarbouxSums, Integral, IntegralContinuous; Hierarchy
    Operations and Notations; HoTT Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Analysis Require Import Exp ExpDerivative Continuity Derivatives ExtremeValue MeanValue.
From Quince.Analysis Require Import DarbouxSums Integral IntegralContinuous.
Local Open Scope hierarchy_scope.

Section FTC.

  Context `{ExcludedMiddle}.

  (** * 1. Increments on a piece *)

  Lemma increment_ge_const (F f : R -> R) (u c m : R) (uc : u ≤ c)
    (hF : forall x, u ≤ x -> x ≤ c -> derivable_pt_lim F x (f x))
    (hm : forall y, u ≤ y -> y ≤ c -> m ≤ f y)
    : m * (c - u) ≤ F c - F u.
  Proof.
    set (G := fun x => F x - m * x).
    assert (hG : forall x, u ≤ x -> x ≤ c -> derivable_pt_lim G x (f x - m * 1)).
    { intros x h1 h2.
      exact (derivable_pt_lim_minus F _ x _ _ (hF x h1 h2)
               (derivable_pt_lim_scal m _ x 1 (derivable_pt_lim_id x))). }
    assert (hpos : forall x, u < x -> x < c -> 0 ≤ f x - m * 1).
    { intros x p q.
      pose proof (Rle_rewrite_l (Rmult_1_r m)^ (hm x (Rlt_le_incl _ _ p) (Rlt_le_incl _ _ q))) as hx.
      refine (Rle_rewrite_l (x := m * 1 - m * 1) _ (Rplus_le_compat_r _ _ _ hx)). ring_paths. }
    pose proof (derive_increasing_interv G u c
                  (fun x h1 h2 => derivable_continuous_pt G x _ (hG x h1 h2))
                  (fun x p q => (f x - m * 1; (hG x (Rlt_le_incl _ _ p) (Rlt_le_incl _ _ q),
                                               hpos x p q)))
                  u c (Rle_refl u) (Rle_refl c) uc) as h.
    pose proof (Rplus_le_compat_r _ _ (m * c - F u) h) as h'.
    unfold G in h'.
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ h')); ring_paths.
  Qed.

  Lemma increment_le_const (F f : R -> R) (u c M : R) (uc : u ≤ c)
    (hF : forall x, u ≤ x -> x ≤ c -> derivable_pt_lim F x (f x))
    (hM : forall y, u ≤ y -> y ≤ c -> f y ≤ M)
    : F c - F u ≤ M * (c - u).
  Proof.
    pose proof (increment_ge_const (fun x => - F x) (fun x => - f x) u c (- M) uc
                  (fun x h1 h2 => derivable_pt_lim_opp F x _ (hF x h1 h2))
                  (fun y h1 h2 => Ropp_le_contravar _ _ (hM y h1 h2))) as h.
    pose proof (Ropp_le_contravar _ _ h) as h'.
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ h')); ring_paths.
  Qed.

  (** * 2. Darboux sums and increments *)

  Lemma lower_le_increment (F f : R -> R) (a b s : R) (h : lower_sum f a b s)
    : (forall x, a ≤ x -> x ≤ b -> derivable_pt_lim F x (f x)) -> s ≤ F b - F a.
  Proof.
    induction h as [a | a c b m s ac hm h IH]; intro hF.
    - right. ring_paths.
    - pose proof (lower_sum_le _ _ _ _ h) as cb.
      refine (Rle_rewrite_r (x := m * (c - a) + s) (y := (F c - F a) + (F b - F c)) _ _);
        [ring_paths |].
      refine (Rplus_le_compat _ _ _ _ _ (IH (fun x h1 h2 => hF x (Rle_trans _ _ _ ac h1) h2))).
      exact (increment_ge_const F f a c m ac (fun x h1 h2 => hF x h1 (Rle_trans _ _ _ h2 cb)) hm).
  Qed.

  Lemma upper_ge_increment (F f : R -> R) (a b S : R) (h : upper_sum f a b S)
    : (forall x, a ≤ x -> x ≤ b -> derivable_pt_lim F x (f x)) -> F b - F a ≤ S.
  Proof.
    induction h as [a | a c b M S ac hM h IH]; intro hF.
    - right. ring_paths.
    - pose proof (upper_sum_le _ _ _ _ h) as cb.
      refine (Rle_rewrite_l (x := (F c - F a) + (F b - F c)) _ _); [ring_paths |].
      refine (Rplus_le_compat _ _ _ _ _ (IH (fun x h1 h2 => hF x (Rle_trans _ _ _ ac h1) h2))).
      exact (increment_le_const F f a c M ac (fun x h1 h2 => hF x h1 (Rle_trans _ _ _ h2 cb)) hM).
  Qed.

  (** * 3. The fundamental theorem *)

  Theorem FTC_Riemann (F f : R -> R) (a b : R) (pr : Riemann_integrable f a b)
    (hF : forall x, a ≤ x -> x ≤ b -> derivable_pt_lim F x (f x))
    : RiemannInt f a b pr = F b - F a.
  Proof.
    refine (RiemannInt_unique f a b _ pr (_, _)).
    - intros s hs. exact (lower_le_increment F f a b s hs hF).
    - intros S hS. exact (upper_ge_increment F f a b S hS hF).
  Qed.

  Lemma RiemannInt_exp (a b : R) (pr : Riemann_integrable exp a b)
    : RiemannInt exp a b pr = exp b - exp a.
  Proof. exact (FTC_Riemann exp exp a b pr (fun x _ _ => derivable_pt_lim_exp x)). Qed.

  Example RiemannInt_exp_01 : RiemannInt exp 0 1
      (continuity_implies_RiemannInt exp 0 1 (Rlt_le_incl _ _ Rlt_0_1) (fun x _ _ => continuity_exp x))
    = exp 1 - 1.
  Proof. rewrite RiemannInt_exp, exp_0. reflexivity. Qed.

End FTC.
