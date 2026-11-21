(** The second form of the fundamental theorem of calculus: if [F]
    has derivative [f x] at every [x] of [[a, b]] and [f] is integrable
    there, the integral of [f] over [[a, b]] is [F b - F a]. On a piece
    [[u, c]] where [m ≤ f], Analysis/IncrementBound gives
    [m (c - u) ≤ F c - F u]; summing over the pieces, every lower sum
    is below [F b - F a], and likewise every upper sum is above. No
    continuity of [f] is assumed, and since S14-8 (2026-11-11) no
    excluded middle either: the increment bounds were proved here under
    [ExcludedMiddle] by the mean value theorem, and IncrementBound
    proves them by a continuous induction. As an instance, the integral
    of [exp] over [[a, b]] is [exp b - exp a].

    Original. The statement follows Rocq Stdlib's RiemannInt.v
    ([FTC_Riemann], rocq-stdlib 9.1.0), which asks for a continuously
    differentiable [F]; nothing is copied.

    Contents:
    1. Darboux sums and increments
    2. The fundamental theorem
    3. Example, under [ExcludedMiddle] for the integrability of [exp]

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Exp ExpDerivative Continuity Derivatives ExtremeValue MeanValue.
From Quince.Analysis Require Import DarbouxSums Integral IntegralContinuous IncrementBound.
Local Open Scope hierarchy_scope.

Section FTC.

  (** * 1. Darboux sums and increments *)

  Lemma lower_le_increment `{lem : ExcludedMiddle} `{ua : Univalence}
    (F f : R -> R) (a b s : R) (h : lower_sum f a b s)
    : (forall x, a ≤ x -> x ≤ b -> derivable_pt_lim F x (f x)) -> s ≤ F b - F a.
  Proof.
    induction h as [a | a c b m s ac hm h IH]; intro hF.
    - right. cring_paths.
    - pose proof (lower_sum_le _ _ _ _ h) as cb.
      refine (Rle_rewrite_r (x := m * (c - a) + s) (y := (F c - F a) + (F b - F c)) _ _);
        [cring_paths |].
      refine (Rplus_le_compat _ _ _ _ _ (IH (fun x h1 h2 => hF x (Rle_trans _ _ _ ac h1) h2))).
      exact (increment_ge_const F f a c m ac (fun x h1 h2 => hF x h1 (Rle_trans _ _ _ h2 cb)) hm).
  Qed.

  Lemma upper_ge_increment `{lem : ExcludedMiddle} `{ua : Univalence}
    (F f : R -> R) (a b S : R) (h : upper_sum f a b S)
    : (forall x, a ≤ x -> x ≤ b -> derivable_pt_lim F x (f x)) -> F b - F a ≤ S.
  Proof.
    induction h as [a | a c b M S ac hM h IH]; intro hF.
    - right. cring_paths.
    - pose proof (upper_sum_le _ _ _ _ h) as cb.
      refine (Rle_rewrite_l (x := (F c - F a) + (F b - F c)) _ _); [cring_paths |].
      refine (Rplus_le_compat _ _ _ _ _ (IH (fun x h1 h2 => hF x (Rle_trans _ _ _ ac h1) h2))).
      exact (increment_le_const F f a c M ac (fun x h1 h2 => hF x h1 (Rle_trans _ _ _ h2 cb)) hM).
  Qed.

  (** * 2. The fundamental theorem *)

  Theorem FTC_Riemann `{lem : ExcludedMiddle} `{ua : Univalence}
    (F f : R -> R) (a b : R) (pr : Riemann_integrable f a b)
    (hF : forall x, a ≤ x -> x ≤ b -> derivable_pt_lim F x (f x))
    : RiemannInt f a b pr = F b - F a.
  Proof.
    refine (RiemannInt_unique f a b _ pr (_, _)).
    - intros s hs. exact (lower_le_increment F f a b s hs hF).
    - intros S hS. exact (upper_ge_increment F f a b S hS hF).
  Qed.

  Lemma RiemannInt_exp `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : R) (pr : Riemann_integrable exp a b)
    : RiemannInt exp a b pr = exp b - exp a.
  Proof. exact (FTC_Riemann exp exp a b pr (fun x _ _ => derivable_pt_lim_exp x)). Qed.

End FTC.

(** * 3. Example *)

(** The integrability of [exp] here is that of a continuous function,
    which Analysis/IntegralContinuous proves under [ExcludedMiddle]. *)
Example RiemannInt_exp_01 `{lem : ExcludedMiddle} `{ua : Univalence} : RiemannInt exp 0 1
    (continuity_implies_RiemannInt exp 0 1 (Rlt_le_incl _ _ Rlt_0_1) (fun x _ _ => continuity_exp x))
  = exp 1 - 1.
Proof. rewrite RiemannInt_exp, exp_0. reflexivity. Qed.
