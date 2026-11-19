(** Continuity at a point of maps [Rⁿ → Rᵐ], in the form
    Analysis/FrechetDerivative's [continuous_at_vec] gives it, with the
    squared norm [dot]: it looks only near the point, constants are
    continuous, and sums of maps continuous at a point are continuous
    there, by [dot (u + v) (u + v) ≤ 2 dot u u + 2 dot v v]
    (Analysis/VectorBounds). A coordinate of a continuous map is
    continuous, as a map into [R¹]; a vector scaled by a real map,
    both continuous at [x], is continuous at [x]; so are finite sums,
    and [G ∘ F] when [F] is continuous at [x] and [G] at [F x]. A map
    whose coordinates are continuous at [x] is continuous there.

    Original.

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import VectorBounds FrechetDerivative.

Local Open Scope hierarchy_scope.

Section ContinuityVec.

  (** Continuity at [x] is local: maps equal on a ball around [x]
      are continuous at [x] together. *)
  Lemma continuous_at_vec_local `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (F G : fvec (R := R) n -> fvec (R := R) m)
    (x : fvec n) (r : R) (pr : 0 < r)
    (h : forall k, dot k k < r -> F (x + k) = G (x + k))
    : continuous_at_vec F x -> continuous_at_vec G x.
  Proof.
    intros cF.
    assert (e0 : F x = G x).
    { assert (z : x + 0 = x)
        by (apply path_forall; intro i; change (x i + 0 = x i :> R); cring_paths).
      rewrite <- z. apply h. rewrite (dot_zero_l 0). exact pr. }
    intros eps pe. pose proof (cF eps pe) as hd. strip_truncations.
    destruct hd as [d [pd hd]].
    apply tr; exists (Rmin d r); split.
    - exact (Rmin_pos _ _ pd pr).
    - intros k hk.
      rewrite <- e0, <- (h k (Rlt_le_trans _ _ _ hk (Rmin_r d r))).
      exact (hd k (Rlt_le_trans _ _ _ hk (Rmin_l d r))).
  Qed.

  (** Constants are continuous. *)
  Lemma continuous_at_vec_const `{ua : Univalence}
      `{H : Funext} {n m : nat} (c : fvec (R := R) m) (x : fvec (R := R) n)
    : continuous_at_vec (fun _ => c) x.
  Proof.
    intros eps pe. apply tr; exists 1; split; [exact Rlt_0_1|]. intros h _.
    assert (e : c - c = 0)
      by (apply path_forall; intro i; change (c i - c i = 0 :> R); cring_paths).
    rewrite e, (dot_zero_l 0). exact pe.
  Qed.

  (** Sums of maps continuous at [x] are continuous at [x], by
      [dot (u + v) (u + v) ≤ 2 dot u u + 2 dot v v]. *)
  Lemma continuous_at_vec_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (F G : fvec (R := R) n -> fvec (R := R) m)
    (x : fvec n) (cF : continuous_at_vec F x) (cG : continuous_at_vec G x)
    : continuous_at_vec (fun z => F z + G z) x.
  Proof.
    intros eps pe. assert (p4 : 0 < eps / 4) by linarith.
    pose proof (cF _ p4) as hF; pose proof (cG _ p4) as hG. strip_truncations.
    destruct hF as [d1 [p1 h1]], hG as [d2 [p2 h2]].
    apply tr; exists (Rmin d1 d2); split; [exact (Rmin_pos _ _ p1 p2)|].
    intros h hh.
    pose proof (h1 h (Rlt_le_trans _ _ _ hh (Rmin_l _ _))) as a.
    pose proof (h2 h (Rlt_le_trans _ _ _ hh (Rmin_r _ _))) as b.
    assert (e : F (x + h) + G (x + h) - (F x + G x)
                = (F (x + h) - F x) + (G (x + h) - G x)).
    { apply path_forall; intro i.
      change (F (x + h) i + G (x + h) i - (F x i + G x i)
              = (F (x + h) i - F x i) + (G (x + h) i - G x i) :> R).
      cring_paths. }
    rewrite e. pose proof (dot_plus_le (F (x + h) - F x) (G (x + h) - G x)) as q.
    linarith.
  Qed.

  (** The squared length of a vector in [R¹]. *)
  Lemma dot_fin1 `{ua : Univalence} (c : R) : dot (fun _ : Fin 1 => c) (fun _ => c) = c * c.
  Proof. unfold dot. cbn. cring_paths. Qed.

  (** A coordinate of a map continuous at [x], as a map into [R¹], is
      continuous at [x], by [vᵢ² ≤ dot v v]. *)
  Lemma continuous_at_vec_coord `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (F : fvec (R := R) n -> fvec (R := R) m)
    (x : fvec n) (i : Fin m) (cF : continuous_at_vec F x)
    : continuous_at_vec (fun z (_ : Fin 1) => F z i) x.
  Proof.
    intros eps pe. pose proof (cF eps pe) as hd. strip_truncations.
    destruct hd as [d [pd hd]]. apply tr; exists d; split; [exact pd|].
    intros h hh.
    change (dot (fun _ : Fin 1 => F (x + h) i - F x i) (fun _ => F (x + h) i - F x i) < eps).
    rewrite dot_fin1. pose proof (coord_sq_le (F (x + h) - F x) i) as q.
    pose proof (hd h hh). change (F (x + h) i - F x i) with ((F (x + h) - F x) i).
    linarith.
  Qed.

  (** [G ∘ F] is continuous at [x] when [F] is continuous at [x] and
      [G] at [F x]. *)
  Lemma continuous_at_vec_compose `{ua : Univalence}
      `{H : Funext} {n m k : nat} (F : fvec (R := R) n -> fvec (R := R) m)
    (G : fvec (R := R) m -> fvec (R := R) k) (x : fvec n)
    (cF : continuous_at_vec F x) (cG : continuous_at_vec G (F x))
    : continuous_at_vec (fun z => G (F z)) x.
  Proof.
    intros eps pe. pose proof (cG eps pe) as hG. strip_truncations.
    destruct hG as [d1 [p1 h1]].
    pose proof (cF d1 p1) as hF. strip_truncations. destruct hF as [d2 [p2 h2]].
    apply tr; exists d2; split; [exact p2|]. intros h hh.
    assert (e : F x + (F (x + h) - F x) = F (x + h)).
    { apply path_forall; intro i.
      change (F x i + (F (x + h) i - F x i) = F (x + h) i :> R). cring_paths. }
    pose proof (h1 _ (h2 h hh)) as q. rewrite e in q. exact q.
  Qed.

  (** Finite sums of maps continuous at [x] are continuous at [x]. *)
  Lemma continuous_at_vec_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m k : nat} (F : Fin k -> fvec (R := R) n -> fvec (R := R) m)
    (x : fvec n) (cF : forall l, continuous_at_vec (F l) x)
    : continuous_at_vec (fun z i => sum_fin k (fun l => F l z i)) x.
  Proof.
    induction k as [| k IH]; [exact (continuous_at_vec_const (fun _ => 0) x)|].
    exact (continuous_at_vec_plus _ (F (inr tt)) x
             (IH (fun l => F (inl l)) (fun l => cF (inl l))) (cF (inr tt))).
  Qed.

  (** A vector [V z] scaled by a real [a z], both continuous at [x], is
      continuous at [x]. With [t = a (x + h) - a x] and
      [W = V (x + h) - V x], the difference is [t W + (a x) W + t (V x)],
      and each part is small once [t² < 1]. *)
  Lemma continuous_at_vec_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (a : fvec (R := R) n -> R)
    (V : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
    (ca : continuous_at_vec (fun z (_ : Fin 1) => a z) x) (cV : continuous_at_vec V x)
    : continuous_at_vec (fun z i => a z * V z i) x.
  Proof.
    intros eps pe.
    set (c := a x). set (dV := dot (V x) (V x)).
    pose proof (dot_self_nonneg (V x)) as pdV. change (0 ≤ dV) in pdV.
    pose proof (Rle_0_sqr c) as pc.
    assert (cancel : forall q X : R, 0 < X -> X * (q / X) = q)
      by (intros q X pX; cfield_paths; exact (Rlt_neq _ pX)).
    assert (pV : 0 < dV + 1) by linarith. assert (pC : 0 < c * c + 1) by linarith.
    assert (q1 : 0 < eps / 6 / (dV + 1)) by (apply Rdiv_pos; [|exact pV]; linarith).
    assert (q2 : 0 < eps / 12 / (c * c + 1)) by (apply Rdiv_pos; [|exact pC]; linarith).
    pose proof (ca (Rmin 1 (eps / 6 / (dV + 1))) (Rmin_pos _ _ Rlt_0_1 q1)) as hA.
    pose proof (cV _ q2) as hW. strip_truncations.
    destruct hA as [d1 [p1 h1]], hW as [d2 [p2 h2]].
    apply tr; exists (Rmin d1 d2); split; [exact (Rmin_pos _ _ p1 p2)|].
    intros h hh.
    pose proof (h1 h (Rlt_le_trans _ _ _ hh (Rmin_l _ _))) as a1.
    pose proof (h2 h (Rlt_le_trans _ _ _ hh (Rmin_r _ _))) as b.
    change (dot (fun _ : Fin 1 => a (x + h) - c) (fun _ => a (x + h) - c)
            < Rmin 1 (eps / 6 / (dV + 1))) in a1.
    rewrite dot_fin1 in a1.
    set (t := a (x + h) - c) in *. set (W := V (x + h) - V x) in *.
    assert (e : (fun i => a (x + h) * V (x + h) i) - (fun i => c * V x i)
                = (scalar t W + scalar c W) + scalar t (V x)).
    { apply path_forall; intro i.
      change (a (x + h) * V (x + h) i - c * V x i
              = (t * (V (x + h) i - V x i) + c * (V (x + h) i - V x i)) + t * V x i :> R).
      unfold t. cring_paths. }
    rewrite e.
    pose proof (dot_plus_le (scalar t W + scalar c W) (scalar t (V x))) as s1.
    pose proof (dot_plus_le (scalar t W) (scalar c W)) as s2.
    repeat rewrite dot_scalar_l in s2. repeat rewrite dot_scalar_r in s2.
    repeat rewrite dot_scalar_l in s1. repeat rewrite dot_scalar_r in s1.
    set (dW := dot W W) in *. change (dot (V x) (V x)) with dV in s1.
    pose proof (dot_self_nonneg W) as pdW. change (0 ≤ dW) in pdW.
    pose proof (Rle_0_sqr t) as pt.
    pose proof (Rlt_le_trans _ _ _ a1 (Rmin_l _ _)) as t1.
    pose proof (Rlt_le_trans _ _ _ a1 (Rmin_r _ _)) as t2.
    assert (u1 : t * t * dW ≤ 1 * dW) by (apply Rmult_le_compat_r; linarith).
    pose proof (Rmult_lt_compat_l _ _ _ pC b) as u2. rewrite cancel in u2 by exact pC.
    assert (u4 : (dV + 1) * (t * t) ≤ (dV + 1) * (eps / 6 / (dV + 1)))
      by (apply Rmult_le_compat_l; linarith).
    rewrite cancel in u4 by exact pV.
    pose proof (Rmult_le_pos _ _ pc pdW) as u6.
    assert (r1 : t * (t * dW) = t * t * dW) by cring_paths.
    assert (r2 : c * (c * dW) = c * c * dW) by cring_paths.
    assert (r3 : t * (t * dV) = t * t * dV) by cring_paths.
    assert (r4 : (c * c + 1) * dW = c * c * dW + dW) by cring_paths.
    assert (r5 : (dV + 1) * (t * t) = t * t * dV + t * t) by cring_paths.
    rewrite r1, r2 in s2. rewrite r3 in s1. rewrite r4 in u2. rewrite r5 in u4.
    linarith.
  Qed.

  (** A map whose coordinates are continuous at [x], each as a map into
      [R¹], is continuous at [x]: it is [Σₗ Fₗ eₗ]. *)
  Lemma continuous_at_vec_of_coords `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (F : fvec (R := R) n -> fvec (R := R) m)
    (x : fvec n) (h : forall i, continuous_at_vec (fun z (_ : Fin 1) => F z i) x)
    : continuous_at_vec F x.
  Proof.
    refine (transport (fun G => continuous_at_vec G x) _
              (continuous_at_vec_sum (fun l z j => F z l * kronecker m j l) x
                 (fun l => continuous_at_vec_scale (fun z => F z l) (fun _ j => kronecker m j l)
                             x (h l) (continuous_at_vec_const _ x)))).
    apply path_forall; intro z. apply path_forall; intro j. apply sum_kronecker.
  Qed.

End ContinuityVec.
