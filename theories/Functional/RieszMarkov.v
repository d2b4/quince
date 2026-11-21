(** The Riesz–Markov theorem on [[0, 1]]: a positive unital functional
    [L] on the functions continuous on [[0, 1]] is integration against
    the probability measure [rm_measure L], the law of the quantile of
    [G t = inf {L (ramp a b) | t < a < b}], which is its distribution
    function: [L f = E[f ∘ clamp 0 1]] ([riesz_markov_unit]).

    The proof compares both sides with a Riemann–Stieltjes sum. For a
    grid [s 0 < s 1 < ... < s m] from below [0] to above [1] and a width
    [d], the ramps [ψ k = ramp (s k) (s k + d)] increase with [k], and
    [ψ m − ψ 0 = 1] on [[0, 1]]. So [g = Σ g (ψ (k + 1) − ψ k)] there, and
    since [ψ (k + 1) − ψ k] is nonnegative and vanishes off
    [(s k, s (k + 1) + d)], where [g] moves by at most [w],
    [|L g − Σ g (s (k + 1)) (L ψ (k + 1) − L ψ k)| ≤ w]
    ([partition_bound]). Each [L ψ k] lies between [G (s k − d)] and
    [G (s k + d)], so at continuity points of [G], for [d] small, the sum
    is close to [Σ g (s (k + 1)) (G (s (k + 1)) − G (s k))]
    ([sums_close], [uniform_width]), which is the expectation of a step
    function of [g] under [rm_measure L] ([expectation_step_fn_sum]).

    Original. The statement is van Neerven, Functional Analysis (arXiv
    2112.11166v8), Theorem 4.2, p. 127, for [X = [0, 1]] and a positive
    functional, normalised by [L 1 = 1]; the route through ramps and
    step functions is written here.

    Contents:
    1. A partition of unity by ramps
    2. Distribution functions on the grid
    3. A common width for finitely many continuity points
    4. The theorem
    5. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Truncations.Core.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Dist.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import ExtremeValue.
From Quince.Analysis Require Import UniformContinuity.
From Quince.Analysis Require Import SubstitutionOn.
From Quince.Measure Require Import Borel.
From Quince.Probability Require Import ProbabilityMeasure.
From Quince.Probability Require Import LebesgueExpectation.
From Quince.Probability Require Import DistributionFunction.
From Quince.Probability Require Import Ramp.
From Quince.Probability Require Import StepApprox.
From Quince.Probability Require Import WeakConvergence.
From Quince.Probability Require Import WeakConverse.
From Quince.Functional Require Import PositiveFunctional.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Lemma Rdist_le_bounds `{lem : ExcludedMiddle} `{ua : Univalence} (x y e : R) (h : Rdist x y ≤ e)
  : (y - e ≤ x) * (x ≤ y + e).
Proof.
  unfold Rdist in h. pose proof (Rle_abs (x - y)). pose proof (Rle_abs (- (x - y))) as h2.
  rewrite Rabs_Ropp in h2. split; linarith.
Qed.

(** * 1. A partition of unity by ramps *)

Section Partition.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    (L : (R -> R) -> R) `{!IsUnitPositive L}
    (g : R -> R) (cg : forall x, continuity_pt g x) (s : nat -> R)
    (hs : forall k, s k < s (S k)) (d : R) (hd : 0 < d).

  Local Notation psi k := (ramp (s k) (s k + d)).

  Local Definition piece (k : nat) (x : R) : R := g x * (psi (S k) x - psi k x).

  Local Definition tel (m : nat) (x : R) : R := g x * (psi m x - psi 0%nat x).

  Local Lemma continuity_pt_psi_diff (j k : nat) (x : R)
    : continuity_pt (fun y => psi j y - psi k y) x.
  Proof. exact (continuity_pt_minus _ _ x (continuity_pt_ramp _ _ x) (continuity_pt_ramp _ _ x)). Qed.

  Local Lemma continuous_on_piece (k : nat) : continuous_on (piece k) 0 1.
  Proof. intros x _ _. exact (continuity_pt_mult g _ x (cg x) (continuity_pt_psi_diff _ _ x)). Qed.

  Local Lemma continuous_on_tel (m : nat) : continuous_on (tel m) 0 1.
  Proof. intros x _ _. exact (continuity_pt_mult g _ x (cg x) (continuity_pt_psi_diff _ _ x)). Qed.

  Local Lemma continuous_on_psi_diff (k : nat)
    : continuous_on (fun y => psi (S k) y - psi k y) 0 1.
  Proof. intros x _ _. exact (continuity_pt_psi_diff _ _ x). Qed.

  Local Lemma continuous_on_scal_diff (c : R) (k : nat)
    : continuous_on (fun y => c * (psi (S k) y - psi k y)) 0 1.
  Proof.
    intros x _ _. exact (continuity_pt_mult _ _ x (continuity_pt_const c x) (continuity_pt_psi_diff _ _ x)).
  Qed.

  Local Lemma continuous_on_offset (c : R) (k : nat)
    : continuous_on (fun y => (g y - c) * (psi (S k) y - psi k y)) 0 1.
  Proof.
    intros x _ _.
    exact (continuity_pt_mult (fun y => g y - c) _ x
             (continuity_pt_minus _ _ x (cg x) (continuity_pt_const c x)) (continuity_pt_psi_diff _ _ x)).
  Qed.

  Lemma psi_diff_nonneg (k : nat) (x : R) : 0 ≤ psi (S k) x - psi k x.
  Proof.
    pose proof (ramp_shift (s k) (s (S k)) d hd (Rlt_le_incl _ _ (hs k)) x). linarith.
  Qed.

  (** [ψ (k + 1) − ψ k] vanishes off [(s k, s (k + 1) + d)]. *)
  Lemma psi_diff_zero (k : nat) (x : R)
    : (x ≤ s k) + (s (S k) + d ≤ x) -> psi (S k) x - psi k x = 0.
  Proof.
    pose proof (hs k).
    intros [h | h].
    - rewrite (ramp_left (s (S k)) (s (S k) + d) ltac:(linarith) x ltac:(linarith)),
        (ramp_left (s k) (s k + d) ltac:(linarith) x h). cring_paths.
    - rewrite (ramp_right (s (S k)) (s (S k) + d) ltac:(linarith) x h),
        (ramp_right (s k) (s k + d) ltac:(linarith) x ltac:(linarith)). cring_paths.
  Qed.

  (** On its support the piece is [g (s (k + 1))] times it, within [w]. *)
  Lemma piece_pointwise (k : nat) (w : R)
      (hmod : forall x, s k < x -> x < s (S k) + d -> Rdist (g x) (g (s (S k))) ≤ w) (x : R)
    : (- (w * (psi (S k) x - psi k x)) ≤ (g x - g (s (S k))) * (psi (S k) x - psi k x))
      * ((g x - g (s (S k))) * (psi (S k) x - psi k x) ≤ w * (psi (S k) x - psi k x)).
  Proof.
    pose proof (psi_diff_nonneg k x) as hp.
    destruct (Rle_lt_dec x (s k)) as [l | l].
    - rewrite (psi_diff_zero k x (inl l)).
      assert (e1 : w * 0 = 0) by cring_paths. assert (e2 : (g x - g (s (S k))) * 0 = 0) by cring_paths.
      rewrite e1, e2. split; linarith.
    - destruct (Rle_lt_dec (s (S k) + d) x) as [r | r].
      + rewrite (psi_diff_zero k x (inr r)).
        assert (e1 : w * 0 = 0) by cring_paths. assert (e2 : (g x - g (s (S k))) * 0 = 0) by cring_paths.
        rewrite e1, e2. split; linarith.
      + destruct (Rdist_le_bounds _ _ _ (hmod x l r)) as [b1 b2].
        set (p := psi (S k) x - psi k x) in *. clearbody p.
        assert (u1 : (g x - g (s (S k))) * p ≤ w * p).
        { apply Rmult_le_compat_r; [exact hp | linarith]. }
        assert (u2 : (- w) * p ≤ (g x - g (s (S k))) * p).
        { apply Rmult_le_compat_r; [exact hp | linarith]. }
        assert (e : (- w) * p = - (w * p)) by cring_paths. rewrite e in u2.
        split; assumption.
  Qed.

  Lemma L_psi_diff (k : nat) : L (fun y => psi (S k) y - psi k y) = L (psi (S k)) - L (psi k).
  Proof. exact (upos_minus L _ _ (continuous_on_ramp _ _) (continuous_on_ramp _ _)). Qed.

  Lemma piece_bound (k : nat) (w : R)
      (hmod : forall x, s k < x -> x < s (S k) + d -> Rdist (g x) (g (s (S k))) ≤ w)
    : (g (s (S k)) * L (psi (S k)) - g (s (S k)) * L (psi k) - (w * L (psi (S k)) - w * L (psi k))
         ≤ L (piece k))
      * (L (piece k)
         ≤ g (s (S k)) * L (psi (S k)) - g (s (S k)) * L (psi k) + (w * L (psi (S k)) - w * L (psi k))).
  Proof.
    set (c := g (s (S k))).
    assert (e1 : L (piece k) - L (fun y => c * (psi (S k) y - psi k y))
                 = L (fun y => (g y - c) * (psi (S k) y - psi k y))).
    { rewrite <- (upos_minus L _ _ (continuous_on_piece k) (continuous_on_scal_diff c k)).
      apply ap. apply path_forall. intros y. unfold piece. cring_paths. }
    rewrite (upos_scal c _ (continuous_on_psi_diff k)), L_psi_diff in e1.
    assert (m1 : L (fun y => (g y - c) * (psi (S k) y - psi k y))
                 ≤ L (fun y => w * (psi (S k) y - psi k y))).
    { apply (upos_mono L _ _ (continuous_on_offset c k) (continuous_on_scal_diff w k)).
      intros y _ _. exact (snd (piece_pointwise k w hmod y)). }
    assert (m2 : L (fun y => (- w) * (psi (S k) y - psi k y))
                 ≤ L (fun y => (g y - c) * (psi (S k) y - psi k y))).
    { apply (upos_mono L _ _ (continuous_on_scal_diff (- w) k) (continuous_on_offset c k)).
      intros y _ _. pose proof (fst (piece_pointwise k w hmod y)) as h.
      assert (e : (- w) * (psi (S k) y - psi k y) = - (w * (psi (S k) y - psi k y))) by cring_paths.
      rewrite e. exact h. }
    rewrite (upos_scal w _ (continuous_on_psi_diff k)), L_psi_diff in m1.
    rewrite (upos_scal (- w) _ (continuous_on_psi_diff k)), L_psi_diff in m2.
    assert (q1 : c * (L (psi (S k)) - L (psi k)) = c * L (psi (S k)) - c * L (psi k)) by cring_paths.
    assert (q2 : w * (L (psi (S k)) - L (psi k)) = w * L (psi (S k)) - w * L (psi k)) by cring_paths.
    assert (q3 : (- w) * (L (psi (S k)) - L (psi k)) = - (w * L (psi (S k)) - w * L (psi k)))
      by cring_paths.
    rewrite q1 in e1. rewrite q2 in m1. rewrite q3 in m2.
    split; linarith.
  Qed.

  (** The Riemann–Stieltjes sum of [g] against [k ↦ L ψ k]. *)
  Fixpoint ramp_sum (m : nat) : R
    := match m with
       | O => 0
       | S k => ramp_sum k + g (s (S k)) * L (psi (S k)) - g (s (S k)) * L (psi k)
       end.

  Lemma tel_bound (w : R) (m : nat)
      (hmod : forall k x, (k < m)%nat -> s k < x -> x < s (S k) + d
              -> Rdist (g x) (g (s (S k))) ≤ w)
    : (ramp_sum m - (w * L (psi m) - w * L (psi 0%nat)) ≤ L (tel m))
      * (L (tel m) ≤ ramp_sum m + (w * L (psi m) - w * L (psi 0%nat))).
  Proof.
    induction m as [| k IH].
    - assert (e : L (tel 0) = L (fun _ => 0)).
      { apply (upos_ext L _ _ (continuous_on_tel 0) (continuous_on_const 0 0 1)).
        intros x _ _. unfold tel. cring_paths. }
      rewrite e, (upos_const L 0). cbn.
      assert (e2 : w * L (psi 0%nat) - w * L (psi 0%nat) = 0) by cring_paths.
      rewrite e2. split; linarith.
    - assert (e : L (tel (S k)) = L (tel k) + L (piece k)).
      { rewrite <- (upos_plus _ _ (continuous_on_tel k) (continuous_on_piece k)).
        apply ap. apply path_forall. intros x. unfold tel, piece. cring_paths. }
      destruct (IH (fun j x hj => hmod j x (leq_trans hj (leq_succ_r (leq_refl k))))) as [l1 u1].
      destruct (piece_bound k w (fun x => hmod k x (leq_refl (S k)))) as [l2 u2].
      rewrite e. cbn. split; linarith.
  Qed.

  Theorem partition_bound (w : R) (m : nat)
      (hmod : forall k x, (k < m)%nat -> s k < x -> x < s (S k) + d
              -> Rdist (g x) (g (s (S k))) ≤ w)
      (h0 : s 0%nat + d ≤ 0) (h1 : 1 ≤ s m)
    : Rdist (L g) (ramp_sum m) ≤ w.
  Proof.
    assert (hm : s m < s m + d) by linarith. assert (h00 : s 0%nat < s 0%nat + d) by linarith.
    assert (e1 : L g = L (tel m)).
    { apply (upos_ext L _ _ (fun x _ _ => cg x) (continuous_on_tel m)).
      intros x p q. unfold tel.
      rewrite (ramp_left (s m) (s m + d) hm x ltac:(linarith)),
        (ramp_right (s 0%nat) (s 0%nat + d) h00 x ltac:(linarith)). cring_paths. }
    assert (e2 : L (psi m) = 1).
    { refine (_ @ upos_const L 1).
      apply (upos_ext L _ _ (continuous_on_ramp _ _) (continuous_on_const 1 0 1)).
      intros x p q. exact (ramp_left (s m) (s m + d) hm x ltac:(linarith)). }
    assert (e3 : L (psi 0%nat) = 0).
    { refine (_ @ upos_const L 0).
      apply (upos_ext L _ _ (continuous_on_ramp _ _) (continuous_on_const 0 0 1)).
      intros x p q. exact (ramp_right (s 0%nat) (s 0%nat + d) h00 x ltac:(linarith)). }
    destruct (tel_bound w m hmod) as [l u].
    rewrite <- e1, e2, e3 in *.
    assert (e4 : w * 1 - w * 0 = w) by cring_paths. rewrite e4 in l, u.
    apply Rdist_le_of_bounds; linarith.
  Qed.

  (** * 2. Distribution functions on the grid *)

  (** The Riemann–Stieltjes sum of [g] against a function [D]. *)
  Fixpoint dist_sum (D : R -> R) (m : nat) : R
    := match m with
       | O => 0
       | S k => dist_sum D k + g (s (S k)) * (D (s (S k)) - D (s k))
       end.

  Lemma sums_close (D : R -> R) (c eta : R) (hc : forall x, Rabs (g x) ≤ c) (m : nat)
      (h : forall k, (k <= m)%nat -> Rdist (L (psi k)) (D (s k)) ≤ eta)
    : Rdist (ramp_sum m) (dist_sum D m) ≤ INR m * (c * (2 * eta)).
  Proof.
    induction m as [| k IH].
    - cbn. rewrite Rdist_eq. assert (e : INR 0 * (c * (2 * eta)) = 0).
      { change (INR 0) with (0 : R). cring_paths. }
      rewrite e. exact (Rle_refl _).
    - pose proof (IH (fun j hj => h j (leq_trans hj (leq_succ_r (leq_refl k))))) as IH'.
      destruct (Rdist_le_bounds _ _ _ IH') as [l1 u1].
      destruct (Rdist_le_bounds _ _ _ (h (S k) (leq_refl _))) as [l2 u2].
      destruct (Rdist_le_bounds _ _ _ (h k (leq_succ_r (leq_refl k)))) as [l3 u3].
      set (a := (L (psi (S k)) - D (s (S k))) - (L (psi k) - D (s k))).
      assert (ha : Rabs a ≤ 2 * eta) by (apply Rabs_le; unfold a; linarith).
      pose proof (Rabs_mult_le (g (s (S k))) a c (2 * eta) (hc _) ha) as hb.
      pose proof (Rle_abs (g (s (S k)) * a)) as b1.
      pose proof (Rle_abs (- (g (s (S k)) * a))) as b2. rewrite Rabs_Ropp in b2.
      assert (e : ramp_sum (S k) - dist_sum D (S k)
                  = (ramp_sum k - dist_sum D k) + g (s (S k)) * a).
      { cbn. unfold a. cring_paths. }
      assert (e' : INR (S k) * (c * (2 * eta)) = INR k * (c * (2 * eta)) + c * (2 * eta)).
      { change (INR (S k)) with (1 + INR k). cring_paths. }
      rewrite e'. apply Rdist_le_of_bounds; linarith.
  Qed.

End Partition.

Lemma expectation_step_fn_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R -> R) (s : nat -> R) (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (m : nat)
  : expectation Q (step_fn g s m) = dist_sum g s (distribution_function Q) m.
Proof.
  induction m as [| k IH].
  - exact (expectation_const Q 0).
  - rewrite (expectation_step_fn g s Q k), IH. reflexivity.
Qed.

(** * 3. A common width for finitely many continuity points *)

Section Width.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    (D : R -> R) (hm : forall a b, a ≤ b -> D a ≤ D b) (eta : R) (he : 0 < eta).

  Lemma point_width (x : R) (hx : continuity_pt D x)
    : merely {r : R & ((0 < r) * (forall d, 0 < d -> d < r -> D (x + d) - D (x - d) ≤ eta))%type}.
  Proof.
    assert (he2 : 0 < eta / 2) by linarith.
    pose proof (hx _ he2) as h. strip_truncations. destruct h as [r [hr h]].
    refine (tr (r; (hr, fun d hd dr => _))).
    assert (n1 : x + d <> x).
    { intros e. assert (l : x < x + d) by linarith. rewrite e in l. exact (Rlt_irrefl _ l). }
    assert (n2 : x - d <> x).
    { intros e. assert (l : x - d < x) by linarith. rewrite e in l. exact (Rlt_irrefl _ l). }
    assert (d1 : Rdist (x + d) x < r) by (rewrite Rdist_add_r, (Rabs_pos_eq d (Rlt_le_incl _ _ hd)); exact dr).
    assert (d2 : Rdist (x - d) x < r).
    { apply Rdist_lt_of_bounds; linarith. }
    destruct (Rdist_lt_bounds _ _ _ (h _ n1 d1)) as [_ u].
    destruct (Rdist_lt_bounds _ _ _ (h _ n2 d2)) as [l _].
    linarith.
  Qed.

  Lemma uniform_width (s : nat -> R) (hc : forall k, continuity_pt D (s k))
      (d0 : R) (hd0 : 0 < d0) (m : nat)
    : merely {d : R & ((0 < d) * (d ≤ d0)
                       * (forall k, (k <= m)%nat -> D (s k + d) - D (s k - d) ≤ eta))%type}.
  Proof.
    induction m as [| j IH].
    - pose proof (point_width (s 0%nat) (hc 0%nat)) as h. strip_truncations. destruct h as [r [hr h]].
      assert (pd : 0 < Rmin d0 (r / 2)) by (apply Rmin_pos; linarith).
      pose proof (Rmin_l d0 (r / 2)). pose proof (Rmin_r d0 (r / 2)).
      refine (tr (Rmin d0 (r / 2); ((pd, _), fun k hk => _))); [assumption |].
      destruct (path_zero_leq_zero_r k hk)^. exact (h _ pd ltac:(linarith)).
    - pose proof (point_width (s (S j)) (hc (S j))) as h. strip_truncations. destruct h as [r [hr h]].
      destruct IH as [d [[pd dd0] hk]].
      assert (pd' : 0 < Rmin d (r / 2)) by (apply Rmin_pos; linarith).
      pose proof (Rmin_l d (r / 2)). pose proof (Rmin_r d (r / 2)).
      assert (dd : Rmin d (r / 2) ≤ d0) by linarith.
      refine (tr (Rmin d (r / 2); ((pd', dd), fun k hk' => _))).
      destruct (leq_succ_dichotomy hk') as [e | l].
      + destruct e^. exact (h _ pd' ltac:(linarith)).
      + pose proof (hk k l). pose proof (hm (s k + Rmin d (r / 2)) (s k + d) ltac:(linarith)).
        pose proof (hm (s k - d) (s k - Rmin d (r / 2)) ltac:(linarith)). linarith.
  Qed.

End Width.

(** * 4. The theorem *)

Lemma eq_of_dist_le `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R)
    (h : forall e, 0 < e -> Rdist a b ≤ e)
  : a = b.
Proof.
  apply Rle_antisym.
  - destruct (Rle_lt_dec a b) as [l | l]; [exact l |].
    destruct (Rdist_le_bounds _ _ _ (h ((a - b) / 2) ltac:(linarith))). linarith.
  - destruct (Rle_lt_dec b a) as [l | l]; [exact l |].
    destruct (Rdist_le_bounds _ _ _ (h ((b - a) / 2) ltac:(linarith))). linarith.
Qed.

Section Representation.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (L : (R -> R) -> R) `{!IsUnitPositive L}.

  (** [L ψ] lies between the distribution function on either side. *)
  Lemma ramp_near_dist (t d : R) (hd : 0 < d)
    : (distribution_function (rm_measure L) (t - d) ≤ L (ramp t (t + d)))
      * (L (ramp t (t + d)) ≤ distribution_function (rm_measure L) (t + d)).
  Proof.
    rewrite (rm_measure_distribution L (t - d)), (rm_measure_distribution L (t + d)). split.
    - exact (rm_dist_le L (t - d) t (t + d) ltac:(linarith) ltac:(linarith)).
    - exact (ramp_le_rm_dist L (t + d) t (t + d) ltac:(linarith) (Rle_refl _)).
  Qed.

  Theorem riesz_markov_unit (f : R -> R) (hf : continuous_on f 0 1)
    : L f = expectation (rm_measure L) (fun x => f (clamp 0 1 x)).
  Proof.
    set (Q := rm_measure L). set (g := fun x => f (clamp 0 1 x)).
    assert (h01 : (0 : R) ≤ 1) by linarith.
    pose proof (continuity_pt_clamped f 0 1 h01 hf : forall x, continuity_pt g x) as cg.
    assert (eL : L f = L g).
    { apply (upos_ext L _ _ hf (fun x _ _ => cg x)). intros x p q. unfold g.
      rewrite (clamp_id 0 1 x p q). reflexivity. }
    rewrite eL.
    pose proof (rm_measure_distribution L) as hF. change (rm_measure L) with Q in hF.
    pose proof (continuous_on_Rabs_bound f 0 1 h01 hf) as hB.
    strip_truncations. destruct hB as [c hc].
    assert (bg : forall x, Rabs (g x) ≤ c) by (intros x; exact (hc _ (clamp_lo 0 1 x) (clamp_hi 0 1 x h01))).
    assert (hc0 : 0 ≤ c) by exact (Rle_trans _ _ _ (Rabs_pos (g 0)) (bg 0)).
    pose proof (measurable_continuous_R g cg) as mg.
    pose proof (integrable_bounded Q g c bg) as ig.
    apply eq_of_dist_le. intros e he.
    set (w := e / 2 / 2). assert (hw : 0 < w) by (unfold w; linarith).
    (* A uniform modulus for [g]. *)
    pose proof (Heine_cor2 f 0 1 hf w hw) as hU. strip_truncations. destruct hU as [r [hr hU]].
    assert (gmod : forall y z, Rdist y z < r -> Rdist (g y) (g z) < w).
    { intros y z hyz. apply hU; try exact (clamp_lo 0 1 _); try exact (clamp_hi 0 1 _ h01).
      exact (Rle_lt_trans _ _ _ (clamp_dist 0 1 y z) hyz). }
    (* A grid of continuity points of the distribution function. *)
    assert (pr : 0 < r / 2) by linarith. assert (p2 : (0 : R) < 1 + 1) by linarith.
    pose proof (fine_mesh (1 + 1) (r / 2) p2 pr) as hM. strip_truncations.
    destruct hM as [n [[ph hhr] hn]].
    set (h := (1 + 1) / INR n) in *. clearbody h.
    pose proof (grid_lt Q (- h) h ph) as hs.
    pose proof (grid_gap Q (- h) h ph) as hgap.
    pose proof (grid_cont Q (- h) h ph) as hcont.
    pose proof (grid_bounds Q (- h) h ph 0) as [_ hs0].
    pose proof (grid_bounds Q (- h) h ph (S n)) as [hsm _].
    set (s := continuity_grid Q (- h) h ph) in *. clearbody s.
    change (INR 0) with (0 : R) in hs0.
    assert (eS : INR (S n) * h = INR n * h + h).
    { change (INR (S n)) with (1 + INR n). cring_paths. }
    rewrite eS, hn in hsm.
    assert (hs0' : s 0%nat < - (h / 2)) by linarith.
    assert (h1 : 1 ≤ s (S n)) by linarith.
    (* The width of the ramps. *)
    set (m := S n).
    assert (pK : 0 ≤ INR m * (c * 2)).
    { apply Rmult_le_pos; [exact (INR_nonneg m) | linarith]. }
    set (K := INR m * (c * 2)) in *.
    assert (nK : K + 1 <> 0).
    { intros q. assert (l : 0 < K + 1) by linarith. rewrite q in l. exact (Rlt_irrefl _ l). }
    set (eta := w / (K + 1)).
    assert (heta : 0 < eta) by (apply Rdiv_pos; linarith).
    assert (eeta : (K + 1) * eta = w).
    { unfold eta. transitivity (w * ((K + 1) * / (K + 1))); [cring_paths |].
      rewrite (Rinv_l (K + 1) nK). cring_paths. }
    assert (ph2 : 0 < h / 2) by linarith.
    pose proof (uniform_width (distribution_function Q) (distribution_mono Q) eta heta s hcont
                  (h / 2) ph2 m) as hW.
    strip_truncations. destruct hW as [d [[hd dh] hW]].
    assert (hpsi : forall k, (k <= m)%nat
                   -> Rdist (L (ramp (s k) (s k + d))) (distribution_function Q (s k)) ≤ eta).
    { intros k hk. destruct (ramp_near_dist (s k) d hd) as [l u].
      pose proof (hW k hk).
      pose proof (distribution_mono Q (s k - d) (s k) ltac:(linarith)).
      pose proof (distribution_mono Q (s k) (s k + d) ltac:(linarith)).
      apply Rdist_le_of_bounds; linarith. }
    assert (hmod : forall k x, (k < m)%nat -> s k < x -> x < s (S k) + d
                   -> Rdist (g x) (g (s (S k))) ≤ w).
    { intros k x _ l u. pose proof (hgap k). apply Rlt_le_incl. apply gmod.
      apply Rdist_lt_of_bounds; linarith. }
    assert (hmod' : forall k x, (k < m)%nat -> s k < x -> x ≤ s (S k)
                    -> Rdist (g x) (g (s (S k))) ≤ w).
    { intros k x hk l u. exact (hmod k x hk l ltac:(linarith)). }
    (* The three estimates. *)
    pose proof (partition_bound L g cg s hs d hd w m hmod ltac:(linarith) h1) as A.
    pose proof (sums_close L g s d hd (distribution_function Q) c eta bg m hpsi) as B.
    pose proof (expectation_step_fn_close g s hs Q w c (Rlt_le_incl _ _ hw) bg m hmod') as C.
    rewrite (expectation_step_fn_sum g s Q m) in C.
    rewrite (hF (s 0%nat)), (hF (s m)), (rm_dist_below L (s 0%nat) ltac:(linarith)),
      (rm_dist_above L (s m) h1) in C.
    assert (e0 : w + c * 0 + c * (1 - 1) = w) by cring_paths. rewrite e0 in C.
    assert (eB : INR m * (c * (2 * eta)) = K * eta) by (unfold K; cring_paths). rewrite eB in B.
    assert (eK : K * eta + eta = w) by (rewrite <- eeta; cring_paths).
    destruct (Rdist_le_bounds _ _ _ A). destruct (Rdist_le_bounds _ _ _ B).
    destruct (Rdist_le_bounds _ _ _ C).
    apply Rdist_le_of_bounds; unfold w in *; linarith.
  Qed.

End Representation.

(** * 5. Examples *)

Example ramp_sum_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (L : (R -> R) -> R) (g : R -> R) (s : nat -> R) (d : R)
  : ramp_sum L g s d 1 = 0 + g (s 1%nat) * L (ramp (s 1%nat) (s 1%nat + d))
                         - g (s 1%nat) * L (ramp (s 0%nat) (s 0%nat + d))
  := idpath.

Example dist_sum_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R -> R) (s : nat -> R) (D : R -> R)
  : dist_sum g s D 1 = 0 + g (s 1%nat) * (D (s 1%nat) - D (s 0%nat))
  := idpath.

(** Evaluation at [p ∈ [0, 1]] is integration against its measure. *)
Example riesz_markov_eval `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (p : R) (p0 : 0 ≤ p) (p1 : p ≤ 1) (f : R -> R) (hf : continuous_on f 0 1)
  : let i := isunitpositive_eval p p0 p1 in
    f p = expectation (rm_measure (fun f => f p)) (fun x => f (clamp 0 1 x)).
Proof. intros i. exact (riesz_markov_unit (fun f => f p) f hf). Qed.
