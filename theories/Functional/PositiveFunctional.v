(** Positive functionals on the continuous functions on [[0, 1]] and the
    distribution function they define. A functional [L] on [R -> R] is
    [IsUnitPositive] when, on functions continuous on [[0, 1]], it is
    additive and homogeneous, nonnegative on functions nonnegative on
    [[0, 1]], and [L 1 = 1]. Then [L] is monotone and depends only on
    the values on [[0, 1]] ([upos_mono], [upos_ext]).

    Its distribution function is [G t = inf {L (ramp a b) | t < a < b}]
    ([rm_dist]), with [ramp a b] the continuous function that is [1] up
    to [a] and [0] from [b] on. For [a < b] it is squeezed:
    [G a' ≤ L (ramp a b) ≤ G b] when [a' < a] ([rm_dist_le],
    [ramp_le_rm_dist]). [G] is nondecreasing, right-continuous, [0] below
    [0] and [1] from [1] on, so the law of its quantile under the
    uniform law is a probability measure with distribution function [G]
    ([rm_measure], [rm_measure_distribution]).

    Original, written here. This file builds the candidate measure only;
    it proves no part of the representation theorem it serves (van
    Neerven, Functional Analysis, arXiv 2112.11166v8, Theorem 4.2,
    p. 127, for [X = [0, 1]]).

    Contents:
    1. Positive functionals
    2. Ramps
    3. The distribution function
    4. Its limits and right-continuity
    5. The measure
    6. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Truncations.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Dist.
From Quince.Reals Require Import Completeness.
From Quince.Reals Require Import Archimedean.
From Quince.Reals Require Import Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import ExtremeValue.
From Quince.Analysis Require Import IntervalCover.
From Quince.Topology Require Import ClosedLimit.
From Quince.Measure Require Import Borel.
From Quince.Probability Require Import ProbabilityMeasure.
From Quince.Probability Require Import RandomVariable.
From Quince.Probability Require Import DistributionFunction.
From Quince.Probability Require Import UnitUniform.
From Quince.Probability Require Import Ramp.
From Quince.Probability Require Import QuantileLaw.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Positive functionals *)

Class IsUnitPositive `{lem : ExcludedMiddle} `{ua : Univalence} (L : (R -> R) -> R) := {
  upos_plus : forall f g, continuous_on f 0 1 -> continuous_on g 0 1
    -> L (fun x => f x + g x) = L f + L g;
  upos_scal : forall (c : R) f, continuous_on f 0 1 -> L (fun x => c * f x) = c * L f;
  upos_nonneg : forall f, continuous_on f 0 1
    -> (forall x, 0 ≤ x -> x ≤ 1 -> 0 ≤ f x) -> 0 ≤ L f;
  upos_one : L (fun _ => 1) = 1
}.

Lemma continuous_on_minus `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : R -> R) (a b : R) (hf : continuous_on f a b) (hg : continuous_on g a b)
  : continuous_on (fun x => f x - g x) a b.
Proof. intros x p q. exact (continuity_pt_minus f g x (hf x p q) (hg x p q)). Qed.

Section Positive.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    (L : (R -> R) -> R) `{!IsUnitPositive L}.

  Lemma upos_minus (f g : R -> R) (hf : continuous_on f 0 1) (hg : continuous_on g 0 1)
    : L (fun x => f x - g x) = L f - L g.
  Proof.
    assert (e : L f = L (fun x => (f x - g x) + g x)).
    { apply ap. apply path_forall. intros x. cring_paths. }
    rewrite e, (upos_plus _ _ (continuous_on_minus f g 0 1 hf hg) hg). cring_paths.
  Qed.

  Lemma upos_const (c : R) : L (fun _ => c) = c.
  Proof.
    assert (e : (fun _ : R => c) = (fun x : R => c * (fun _ => 1) x)).
    { apply path_forall. intros x. cring_paths. }
    rewrite e, (upos_scal c _ (continuous_on_const 1 0 1)), upos_one. cring_paths.
  Qed.

  Lemma upos_mono (f g : R -> R) (hf : continuous_on f 0 1) (hg : continuous_on g 0 1)
      (h : forall x, 0 ≤ x -> x ≤ 1 -> f x ≤ g x)
    : L f ≤ L g.
  Proof.
    assert (h' : forall x, 0 ≤ x -> x ≤ 1 -> 0 ≤ g x - f x).
    { intros x p q. pose proof (h x p q). linarith. }
    pose proof (upos_nonneg _ (continuous_on_minus g f 0 1 hg hf) h') as n.
    rewrite (upos_minus g f hg hf) in n. linarith.
  Qed.

  Lemma upos_ext (f g : R -> R) (hf : continuous_on f 0 1) (hg : continuous_on g 0 1)
      (h : forall x, 0 ≤ x -> x ≤ 1 -> f x = g x)
    : L f = L g.
  Proof.
    apply Rle_antisym.
    - apply (upos_mono f g hf hg). intros x p q. rewrite (h x p q). exact (Rle_refl _).
    - apply (upos_mono g f hg hf). intros x p q. rewrite (h x p q). exact (Rle_refl _).
  Qed.

End Positive.

(** * 2. Ramps *)

Lemma continuous_on_ramp `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R)
  : continuous_on (ramp a b) 0 1.
Proof. intros x _ _. exact (continuity_pt_ramp a b x). Qed.

(** A ramp that has reached [0] lies below one that has not left [1]. *)
Lemma ramp_nested `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b a' b' : R) (hab : a < b) (hab' : a' < b') (h : b ≤ a') (x : R)
  : ramp a b x ≤ ramp a' b' x.
Proof.
  destruct (Rle_lt_dec x b) as [l | l].
  - rewrite (ramp_left a' b' hab' x (Rle_trans _ _ _ l h)). exact (ramp_le_one a b x).
  - rewrite (ramp_right a b hab x (Rlt_le_incl _ _ l)). exact (ramp_nonneg a' b' x).
Qed.

(** Ramps of one width grow as they move right. *)
Lemma ramp_shift `{lem : ExcludedMiddle} `{ua : Univalence}
    (s s' d : R) (hd : 0 < d) (h : s ≤ s') (x : R)
  : ramp s (s + d) x ≤ ramp s' (s' + d) x.
Proof.
  unfold ramp. apply clamp_mono.
  assert (e1 : s + d - s = d) by cring_paths. assert (e2 : s' + d - s' = d) by cring_paths.
  rewrite e1, e2. apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (Rinv_pos _ hd)) | linarith].
Qed.

(** * 3. The distribution function *)

Section Distribution.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    (L : (R -> R) -> R) `{!IsUnitPositive L}.

  Lemma L_ramp_nonneg (a b : R) : 0 ≤ L (ramp a b).
  Proof. exact (upos_nonneg _ (continuous_on_ramp a b) (fun x _ _ => ramp_nonneg a b x)). Qed.

  Lemma L_ramp_le_one (a b : R) : L (ramp a b) ≤ 1.
  Proof.
    rewrite <- (upos_const L 1).
    exact (upos_mono L _ _ (continuous_on_ramp a b) (continuous_on_const 1 0 1)
             (fun x _ _ => ramp_le_one a b x)).
  Qed.

  Lemma L_ramp_nested (a b a' b' : R) (hab : a < b) (hab' : a' < b') (h : b ≤ a')
    : L (ramp a b) ≤ L (ramp a' b').
  Proof.
    exact (upos_mono L _ _ (continuous_on_ramp a b) (continuous_on_ramp a' b')
             (fun x _ _ => ramp_nested a b a' b' hab hab' h x)).
  Qed.

  (** [inf {L (ramp a b) | t < a < b}], as [- sup {- L (ramp a b)}]. *)
  Lemma rm_dist_spec (t : R)
    : {m : R & ((forall a b, t < a -> a < b -> m ≤ L (ramp a b))
               * (forall e, 0 < e -> merely {a : R & {b : R &
                    ((t < a) * (a < b) * (L (ramp a b) < m + e))%type}}))%type}.
  Proof.
    pose (E := fun y : R => merely {a : R & {b : R & ((t < a) * (a < b) * (y = - L (ramp a b)))%type}}).
    pose (E' := fun y => Build_HProp (E y)).
    assert (bE : bound E').
    { refine (tr (0; _)). intros y ey. cbn in ey. strip_truncations.
      destruct ey as [a [b [[_ _] ey]]]. rewrite ey. pose proof (L_ramp_nonneg a b). linarith. }
    assert (nE : merely {y : R & E' y}).
    { refine (tr (- L (ramp (t + 1) (t + 2)); tr (t + 1; (t + 2; ((_, _), idpath))))); linarith. }
    destruct (completeness E' bE nE) as [m [ub least]].
    refine (- m; (_, _)).
    - intros a b ta ab. assert (ey : E' (- L (ramp a b))) by exact (tr (a; (b; ((ta, ab), idpath)))).
      pose proof (ub _ ey). linarith.
    - intros e he. pose proof (lub_approx E' m e (ub, least) he) as h.
      strip_truncations. destruct h as [y [ey ly]]. cbn in ey. strip_truncations.
      destruct ey as [a [b [[ta ab] ey]]]. rewrite ey in ly.
      refine (tr (a; (b; ((ta, ab), _)))). linarith.
  Qed.

  Definition rm_dist (t : R) : R := (rm_dist_spec t).1.

  Lemma rm_dist_le (t a b : R) (ta : t < a) (ab : a < b) : rm_dist t ≤ L (ramp a b).
  Proof. exact (fst (rm_dist_spec t).2 a b ta ab). Qed.

  Lemma rm_dist_approx (t e : R) (he : 0 < e)
    : merely {a : R & {b : R & ((t < a) * (a < b) * (L (ramp a b) < rm_dist t + e))%type}}.
  Proof. exact (snd (rm_dist_spec t).2 e he). Qed.

  (** A ramp that is [0] from [t] on is below [G t]. *)
  Lemma ramp_le_rm_dist (t a b : R) (ab : a < b) (bt : b ≤ t) : L (ramp a b) ≤ rm_dist t.
  Proof.
    destruct (Rle_lt_dec (L (ramp a b)) (rm_dist t)) as [l | l]; [exact l |].
    assert (he : 0 < L (ramp a b) - rm_dist t) by linarith.
    pose proof (rm_dist_approx t _ he) as h. strip_truncations.
    destruct h as [a' [b' [[ta' ab'] h]]].
    pose proof (L_ramp_nested a b a' b' ab ab' ltac:(linarith)). linarith.
  Qed.

  Lemma rm_dist_mono (s t : R) (st : s ≤ t) : rm_dist s ≤ rm_dist t.
  Proof.
    destruct (Rle_lt_dec (rm_dist s) (rm_dist t)) as [l | l]; [exact l |].
    assert (he : 0 < rm_dist s - rm_dist t) by linarith.
    pose proof (rm_dist_approx t _ he) as h. strip_truncations.
    destruct h as [a [b [[ta ab] h]]].
    pose proof (rm_dist_le s a b ltac:(linarith) ab). linarith.
  Qed.

  Lemma rm_dist_nonneg (t : R) : 0 ≤ rm_dist t.
  Proof.
    destruct (Rle_lt_dec 0 (rm_dist t)) as [l | l]; [exact l |].
    assert (he : 0 < - rm_dist t) by linarith.
    pose proof (rm_dist_approx t _ he) as h. strip_truncations.
    destruct h as [a [b [[ta ab] h]]].
    pose proof (L_ramp_nonneg a b). linarith.
  Qed.

  Lemma rm_dist_le_one (t : R) : rm_dist t ≤ 1.
  Proof.
    pose proof (rm_dist_le t (t + 1) (t + 2) ltac:(linarith) ltac:(linarith)).
    pose proof (L_ramp_le_one (t + 1) (t + 2)). linarith.
  Qed.

  (** * 4. Its limits and right-continuity *)

  Lemma rm_dist_below (t : R) (ht : t < 0) : rm_dist t = 0.
  Proof.
    apply Rle_antisym; [| exact (rm_dist_nonneg t)].
    pose proof (rm_dist_le t (t / 2) (t / 2 / 2) ltac:(linarith) ltac:(linarith)) as h.
    assert (e : L (ramp (t / 2) (t / 2 / 2)) = L (fun _ => 0)).
    { apply (upos_ext L _ _ (continuous_on_ramp _ _) (continuous_on_const 0 0 1)).
      intros x p _. apply (ramp_right (t / 2) (t / 2 / 2) ltac:(linarith)). linarith. }
    rewrite e, (upos_const L 0) in h. exact h.
  Qed.

  Lemma rm_dist_above (t : R) (ht : 1 ≤ t) : rm_dist t = 1.
  Proof.
    apply Rle_antisym; [exact (rm_dist_le_one t) |].
    destruct (Rle_lt_dec 1 (rm_dist t)) as [l | l]; [exact l |].
    assert (he : 0 < 1 - rm_dist t) by linarith.
    pose proof (rm_dist_approx t _ he) as h. strip_truncations.
    destruct h as [a [b [[ta ab] h]]].
    assert (e : L (ramp a b) = L (fun _ => 1)).
    { apply (upos_ext L _ _ (continuous_on_ramp _ _) (continuous_on_const 1 0 1)).
      intros x _ q. apply (ramp_left _ _ ab). linarith. }
    rewrite e, upos_one in h. linarith.
  Qed.

  Lemma rm_dist_right (t : R) : Un_cv (fun n => rm_dist (t + / INR (S n))) (rm_dist t).
  Proof.
    intros e he. pose proof (rm_dist_approx t e he) as h. strip_truncations.
    destruct h as [a [b [[ta ab] h]]].
    assert (hat : 0 < a - t) by linarith.
    pose proof (archimedes_inv _ hat) as hN. strip_truncations. destruct hN as [N hN].
    refine (tr (N; fun n hn => _)).
    pose proof (Rinv_INR_S_le N n hn). pose proof (Rinv_INR_S_pos n).
    pose proof (rm_dist_le (t + / INR (S n)) a b ltac:(linarith) ab).
    pose proof (rm_dist_mono t (t + / INR (S n)) ltac:(linarith)).
    apply Rdist_lt_of_bounds; linarith.
  Qed.

  Lemma rm_dist_lo : Un_cv (fun n => rm_dist (- INR n)) 0.
  Proof.
    intros e he. refine (tr (2%nat; fun n hn => _)).
    pose proof (INR_le 2 n hn) as h. change (INR 2) with (1 + (1 + 0) : R) in h.
    rewrite (rm_dist_below (- INR n) ltac:(linarith)).
    apply Rdist_lt_of_bounds; linarith.
  Qed.

  Lemma rm_dist_hi : Un_cv (fun n => rm_dist (INR n)) 1.
  Proof.
    intros e he. refine (tr (1%nat; fun n hn => _)).
    pose proof (INR_le 1 n hn) as h. change (INR 1) with (1 + 0 : R) in h.
    rewrite (rm_dist_above (INR n) ltac:(linarith)).
    apply Rdist_lt_of_bounds; linarith.
  Qed.

  (** * 5. The measure *)

  Context `{HasTrChoice 0 nat}.

  Definition rm_measure : (R -> HProp) -> R
    := law unit_uniform (quantile rm_dist rm_dist_mono rm_dist_lo rm_dist_hi).

  #[export] Instance isprobabilitymeasure_rm_measure : IsProbabilityMeasure rm_measure
    := isprobabilitymeasure_quantile_law rm_dist rm_dist_mono rm_dist_right rm_dist_lo rm_dist_hi.

  Theorem rm_measure_distribution (t : R) : distribution_function rm_measure t = rm_dist t.
  Proof. exact (quantile_law_distribution rm_dist rm_dist_mono rm_dist_right rm_dist_lo rm_dist_hi t). Qed.

End Distribution.

(** * 6. Examples *)

(** Evaluation at a point of [[0, 1]] is positive and unital. *)
Example isunitpositive_eval `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (p0 : 0 ≤ p) (p1 : p ≤ 1)
  : IsUnitPositive (fun f => f p).
Proof.
  split.
  - intros f g _ _. reflexivity.
  - intros c f _. reflexivity.
  - intros f _ h. exact (h p p0 p1).
  - reflexivity.
Qed.

(** Every positive unital functional gives [(-∞, 1]] probability [1]. *)
Example rm_measure_at_one `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (L : (R -> R) -> R) `{!IsUnitPositive L}
  : distribution_function (rm_measure L) 1 = 1.
Proof. exact (rm_measure_distribution L 1 @ rm_dist_above L 1 ltac:(linarith)). Qed.
