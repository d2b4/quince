(** Global existence for [x' = f (t, x)] when [f] is Lipschitz in [x] on all of [[a, b] × Rⁿ]:
    a solution through any [(t₀, x₀)] with [t₀ ∈ [a, b]], on the whole of [[a, b]], before and
    after [t₀].

    The Picard map from an inner time, [K x t = x₀ + ∫_{t₀}^t f (s, x s) ds] ([picard_from]),
    is not in general a contraction of [C([a, b], Rⁿ)], but its iterates are: with [L] the
    Lipschitz constant, [‖Kᵐ x t - Kᵐ y t‖ ≤ (n L |t - t₀|)ᵐ / m! ‖x - y‖]
    ([picard_from_iter_le]), Teschl's (2.29) with the factor [n] of the coordinatewise
    integral. Some [(n L (b - a))ᵐ / m!] is below [1], so [Kᵐ] is a contraction and [K] has a
    fixed point (Teschl's Problem 2.10), which solves the initial value problem
    ([picard_global]). Teschl's form has no factor [n] and a time-dependent [L(t)] with
    [∫ L < ∞]; here [L] is a constant.

    Written here, following G. Teschl, *Ordinary Differential Equations and Dynamical
    Systems*, the author's preliminary version of the AMS book (preface dated April 2012),
    section 2.3: Theorem 2.5's estimate (2.29), p. 40, and its proof, p. 41; Corollary 2.6,
    p. 41, for constant [L], on [[a, b]] around [t₀] (his statement is forward of [t₀]; the
    "analogous result" for [t < t₀] is in Theorem 2.5, p. 40).

    Contents:
    1. Solutions on both sides of [t₀]
    2. The Picard map from [t₀]
    3. The iterates' estimate (2.29)
    4. A contracting iterate and the global solution
    5. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations OrderedRing OrderedField CRingTactic
  CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Inequalities Abs Dist Pow MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteSumRing.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives Primitive ExpSeries PowerIncrement.
From Quince.Topology Require Import RealMetric CompactInterval CompactSubspace
  ContinuousMap CompleteMetric InnerNorm Hilbert Contraction ContractionIter.
From Quince.Functional Require Import Normed NormedInstances ContinuousMaps ContinuousMapsComplete.
From Quince.Differential Require Import PicardMap PicardBounds.

Local Open Scope hierarchy_scope.

(** * 1. Solutions on both sides of [t₀] *)

(** [X' = f (t, X)] on [[a, b]], with two-sided derivatives, and [X t₀ = x₀]. *)
Definition solves_ivp_on `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (f : R -> fvec (R := R) n -> fvec (R := R) n)
  (a b t0 : R) (x0 : fvec (R := R) n) (X : R -> fvec (R := R) n) : Type
  := (X t0 = x0)
     * (forall (t : R) (i : Fin n), a ≤ t -> t ≤ b
        -> derivable_pt_lim (fun s => X s i) t (f t (X t) i)).

Section PicardFrom.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (a b : R) (hab : a ≤ b).

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).
  Local Notation I := {s : R & closed_interval a b s}.
  Local Notation dI := (sub_dist Rdist (closed_interval a b)).
  Local Notation C := (CMap dI nV).

  #[local] Instance isnormed_V : IsNormed V nV := isnormed_inner dot.
  #[local] Instance iscomplete_V : IsComplete (norm_dist nV) := iscomplete_dot.

  Local Notation nC := (sup_norm Rabs dI nV (compact_c_interval a b)).

  #[local] Instance isbanach_C : IsBanach C nC
    := isbanachmodule_cmap Rabs dI nV (compact_c_interval a b).

  Context (f : R -> V -> V) (cf : IsContinuousField f) (t0 : I) (x0 : V).

  Local Notation P := (picard_int a b hab f cf).

  (** * 2. The Picard map from [t₀] *)

  (** [K x t = x₀ + ∫_{t₀}^t f (s, x s) ds], as [PicardMap]'s map from [a] with the initial
      value [x₀ - ∫_a^{t₀} f (s, x s) ds]. *)
  Definition picard_from (x : C) : C := picard a b hab f (x0 - P x t0.1) cf x.

  Lemma picard_from_at (x : C) (t : I) : picard_from x t = x0 + (P x t.1 - P x t0.1).
  Proof.
    change (x0 - P x t0.1 + P x t.1 = x0 + (P x t.1 - P x t0.1)).
    apply path_forall. intro i.
    change (x0 i + - P x t0.1 i + P x t.1 i = x0 i + (P x t.1 i + - P x t0.1 i)). cring_paths.
  Qed.

  Lemma picard_from_start (x : C) : picard_from x t0 = x0.
  Proof.
    rewrite picard_from_at. apply path_forall. intro i.
    change (x0 i + (P x t0.1 i + - P x t0.1 i) = x0 i). cring_paths.
  Qed.

  (** * 3. The iterates' estimate (2.29) *)

  Context (L : R) (L0 : 0 ≤ L)
    (hL : forall t y z, a ≤ t -> t ≤ b -> nV (f t y - f t z) ≤ L * nV (y - z)).

  Lemma picard_from_integrand_le (x y : C) (B : R) (m : nat)
    (hxy : forall s : I, nV (x s - y s) ≤ B * pow (Rabs (s.1 - t0.1)) m)
    (s : R) (sa : a ≤ s) (sb : s ≤ b) (i : Fin n)
    : Rabs (integrand a b hab f x s i - integrand a b hab f y s i)
      ≤ L * B * pow (Rabs (s - t0.1)) m.
  Proof.
    refine (Rle_trans _ _ _ (coord_le_norm (integrand a b hab f x s - integrand a b hab f y s) i) _).
    refine (Rle_trans _ _ _ (hL s _ _ sa sb) _).
    refine (Rle_rewrite_r (_ : L * (B * pow (Rabs (s - t0.1)) m) = _) _); [cring_paths |].
    refine (Rmult_le_compat_l _ _ _ L0 _).
    pose proof (hxy (s; (sa, sb))) as h. cbn [pr1] in h.
    rewrite <- (ext_at a b hab x (s; (sa, sb))), <- (ext_at a b hab y (s; (sa, sb))) in h.
    exact h.
  Qed.

  (** One step of the induction: a bound [B |s - t₀|ᵐ] on [x - y] becomes
      [n L B |t - t₀|ᵐ⁺¹ / (m + 1)] on [K x - K y]. *)
  Lemma picard_from_step (x y : C) (B : R) (m : nat)
    (hxy : forall s : I, nV (x s - y s) ≤ B * pow (Rabs (s.1 - t0.1)) m) (t : I)
    : nV (picard_from x t - picard_from y t)
      ≤ of_nat n * (L * B * pow (Rabs (t.1 - t0.1)) m.+1 / INR m.+1).
  Proof.
    rewrite 2 picard_from_at.
    refine (Rle_trans _ _ _ (norm_le_sum_coord _) _).
    rewrite <- (sum_fin_const (L * B * pow (Rabs (t.1 - t0.1)) m.+1 / INR m.+1) n).
    apply sum_fin_le. intro i.
    assert (e : (x0 + (P x t.1 - P x t0.1) - (x0 + (P y t.1 - P y t0.1))) i
                = (fun s => P x s i - P y s i) t.1 - (fun s => P x s i - P y s i) t0.1).
    { change (x0 i + (P x t.1 i + - P x t0.1 i) + - (x0 i + (P y t.1 i + - P y t0.1 i))
              = P x t.1 i + - P y t.1 i + - (P x t0.1 i + - P y t0.1 i)).
      cring_paths. }
    rewrite e.
    pose proof (Rmin_glb _ _ _ (fst t0.2) (fst t.2)) as ka.
    pose proof (Rmax_lub _ _ _ (snd t0.2) (snd t.2)) as kb.
    exact (abs_increment_le_pow (fun s => P x s i - P y s i)
             (fun s => integrand a b hab f x s i - integrand a b hab f y s i) t0.1 t.1 (L * B) m
             (fun s _ _ => derivable_pt_lim_minus _ _ s _ _ (derivable_pt_lim_primitive _ _ a s)
                             (derivable_pt_lim_primitive _ _ a s))
             (fun s k1 k2 => picard_from_integrand_le x y B m hxy s (Rle_trans _ _ _ ka k1)
                               (Rle_trans _ _ _ k2 kb) i)).
  Qed.

  (** Teschl's (2.29), with the factor [n] and a constant [L]. *)
  Theorem picard_from_iter_le (m : nat) (x y : C) (t : I)
    : nV (nat_iter m picard_from x t - nat_iter m picard_from y t)
      ≤ exp_term (of_nat n * L * Rabs (t.1 - t0.1)) m * nC (x - y).
  Proof.
    revert t. induction m as [| m IH]; intro t.
    - assert (e : exp_term (of_nat n * L * Rabs (t.1 - t0.1)) 0 = 1).
      { unfold exp_term, exp_coef. cbn. cfield_paths. positivity. }
      rewrite e, Rmult_1_l.
      exact (sup_norm_ge Rabs dI nV (compact_c_interval a b) (x - y) t).
    - change (nV (picard_from (nat_iter m picard_from x) t
                  - picard_from (nat_iter m picard_from y) t)
              ≤ exp_term (of_nat n * L * Rabs (t.1 - t0.1)) m.+1 * nC (x - y)).
      pose (B := exp_coef m * pow (of_nat n * L) m * nC (x - y)).
      assert (hB : forall s : I, nV (nat_iter m picard_from x s - nat_iter m picard_from y s)
                                 ≤ B * pow (Rabs (s.1 - t0.1)) m).
      { intro s. refine (Rle_rewrite_r _ (IH s)). unfold B, exp_term.
        rewrite pow_mult_distrib. cring_paths. }
      refine (Rle_rewrite_r _ (picard_from_step _ _ B m hB t)).
      unfold B. rewrite exp_term_S. unfold exp_term. rewrite !pow_mult_distrib, pow_S.
      pose proof (INR_S_pos m). cfield_paths. positivity.
  Qed.

  (** * 4. A contracting iterate and the global solution *)

  Lemma picard_from_iter_contraction (m : nat)
    (hm : exp_term (of_nat n * L * (b - a)) m < 1)
    : IsContraction (norm_dist nC) (exp_term (of_nat n * L * (b - a)) m)
        (fun x => nat_iter m picard_from x).
  Proof.
    pose proof (Rmult_le_pos _ _ (of_nat_nonneg (A := R) n) L0) as c0.
    assert (ba : 0 ≤ b - a) by linarith.
    pose proof (exp_term_nonneg _ m (Rmult_le_pos _ _ c0 ba)) as k0.
    constructor; [exact k0 | exact hm | intros x y].
    change (nC (nat_iter m picard_from x - nat_iter m picard_from y)
            ≤ exp_term (of_nat n * L * (b - a)) m * nC (x - y)).
    pose proof (normed_nonneg (abs := Rabs) (nrm := nC) (x - y)) as D0.
    apply (sup_norm_least Rabs dI nV (compact_c_interval a b));
      [exact (Rmult_le_pos _ _ k0 D0) | intro t].
    refine (Rle_trans _ _ _ (picard_from_iter_le m x y t) (Rmult_le_compat_r _ _ _ D0 _)).
    refine (exp_term_le_compat _ _ m (Rmult_le_pos _ _ c0 (Rabs_pos _))
              (Rmult_le_compat_l _ _ _ c0 _)).
    pose proof t.2 as [t1 t2]. pose proof t0.2 as [s1 s2].
    apply Rabs_le; linarith.
  Qed.

  Global Instance ishprop_picard_from_fixed : IsHProp {x : C & picard_from x = x}.
  Proof.
    pose proof (exp_term_small (of_nat n * L * (b - a))) as h.
    strip_truncations. destruct h as [m hm].
    exact (ishprop_fixed_point_iter (norm_dist nC) picard_from m _
             (picard_from_iter_contraction m hm)).
  Qed.

  (** Teschl's Problem 2.10 applied to [K], with the [m] of [exp_term_small]. *)
  Theorem picard_from_fixed_point : {x : C & picard_from x = x}.
  Proof.
    pose proof (exp_term_small (of_nat n * L * (b - a))) as h.
    strip_truncations. destruct h as [m hm].
    exact (banach_fixed_point_iter (norm_dist nC) picard_from m _
             (picard_from_iter_contraction m hm) (tr (cmap_const Rabs dI nV x0))).
  Qed.

  Definition picard_from_sol (x : C) (s : R) : V := x0 + (P x s - P x t0.1).

  Theorem picard_from_fixed_solves (x : C) (hx : picard_from x = x)
    : solves_ivp_on f a b t0.1 x0 (picard_from_sol x).
  Proof.
    split.
    - apply path_forall. intro i.
      change (x0 i + (P x t0.1 i + - P x t0.1 i) = x0 i). cring_paths.
    - intros t i t1 t2.
      assert (q : picard_from_sol x t = ext a b hab x t).
      { refine ((picard_from_at x (t; (t1, t2)))^ @ ap (fun z : C => z (t; (t1, t2))) hx @ _).
        exact (ext_at a b hab x (t; (t1, t2)))^. }
      assert (e : f t (picard_from_sol x t) i = 0 + (integrand a b hab f x t i - 0)).
      { rewrite q. change (f t (ext a b hab x t) i = 0 + (f t (ext a b hab x t) i - 0)).
        cring_paths. }
      rewrite e.
      exact (derivable_pt_lim_plus _ _ t _ _ (derivable_pt_lim_const (x0 i) t)
               (derivable_pt_lim_minus _ _ t _ _ (derivable_pt_lim_primitive _ _ a t)
                  (derivable_pt_lim_const _ t))).
  Qed.

  (** Teschl's Corollary 2.6 for a constant [L], on [[a, b]] before and after [t₀]. *)
  Theorem picard_global : {X : R -> V & solves_ivp_on f a b t0.1 x0 X}.
  Proof.
    destruct picard_from_fixed_point as [x hx].
    exact (picard_from_sol x; picard_from_fixed_solves x hx).
  Qed.

End PicardFrom.

(** * 5. Examples *)

(** At [t₀ = a] a solution on both sides is [PicardBounds]' forward solution. *)
Example solves_ivp_on_left `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (f : R -> fvec (R := R) n -> fvec (R := R) n) (a b : R) (x0 : fvec (R := R) n)
  (X : R -> fvec (R := R) n)
  : solves_ivp_on f a b a x0 X = solves_ivp f a b x0 X
  := idpath.

(** [picard_from] is [PicardMap]'s [picard] from [a] with the initial value moved. *)
Example picard_from_unfold `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (a b : R) (hab : a ≤ b) (f : R -> fvec (R := R) n -> fvec (R := R) n)
  (cf : IsContinuousField f) (t0 : {s : R & closed_interval a b s}) (x0 : fvec (R := R) n)
  (x : CMap (sub_dist Rdist (closed_interval a b)) (inner_norm (dot (n := n))))
  : picard_from a b hab f cf t0 x0 x
    = picard a b hab f (x0 - picard_int a b hab f cf x t0.1) cf x
  := idpath.

Example picard_from_sol_at `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (a b : R) (hab : a ≤ b) (f : R -> fvec (R := R) n -> fvec (R := R) n)
  (cf : IsContinuousField f) (t0 : {s : R & closed_interval a b s}) (x0 : fvec (R := R) n)
  (x : CMap (sub_dist Rdist (closed_interval a b)) (inner_norm (dot (n := n)))) (s : R)
  : picard_from_sol a b hab f cf t0 x0 x s
    = x0 + (picard_int a b hab f cf x s - picard_int a b hab f cf x t0.1)
  := idpath.
