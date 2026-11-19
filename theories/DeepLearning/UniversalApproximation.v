(** Shallow networks are dense in the continuous functions on a box of
    [R]ᵈ, for any activation whose one-variable networks are dense on
    intervals ([IsUniversal1]): sigmoidal ones, the logistic function
    and ReLU. Given [f] continuous on the box and [ε > 0], the
    exponential span is dense ([ExpSpan.exp_span_dense]), so some
    [Σ c e^{a · x}] is within [ε / 2] of [f]. On the box [a · x] stays
    in [[-B, B]], [B = Σᵢ |aᵢ| (|loᵢ| + |hiᵢ|)] ([dot_box_bound]), so a
    one-variable network in [t] is near [c e^t] there, and composing
    it with [x ↦ a · x] is again a shallow network ([shallow_ridge]).
    The networks for the terms are summed ([shallow_plus]), each term
    taking half of what the rest leaves ([exp_sum_approx]).

    Original, following Telgarsky, *Deep learning theory lecture
    notes*, version 2021-10-27 v0.0-e7150f2d, Theorem 2.3 (Hornik,
    Stinchcombe and White) and its proof sketch, p. 14, which states it
    on [[0, 1]]ᵈ for a continuous sigmoidal [σ] and replaces each
    exponential by a network of one variable. Here the box is any
    [vec_box lo hi], and [σ] need only be sigmoidal and bounded, as in
    [SigmoidalDensity]. The notes' Remark 2.6, p. 14, reduces ReLU to the
    sigmoid [σ(z) - σ(z - 1)]; here ReLU's one-variable density is
    [ReluDensity]'s.

    Contents:
    1. One-variable density and ridge networks
    2. Networks on the box
    3. Density

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List FinSets FinBlocks Notations CRingTactic.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import ExtremeValue Continuity Sequences Exp ExpDerivative.
From Quince.Topology Require Import Space RealMetric.
From Quince.DeepLearning Require Import Feedforward ReluDensity Sigmoidal SigmoidalDensity ExpSpan.

Local Open Scope hierarchy_scope.

#[local] Existing Instance open_R.

(** * 1. One-variable density and ridge networks *)

(** [σ]'s shallow networks of one input are dense in the continuous
    functions on every interval. *)
Definition IsUniversal1 `{lem : ExcludedMiddle} `{ua : Univalence} (sigma : R -> R) : Type
  := forall (f : R -> R) (a b : R), a < b -> continuous_on f a b -> forall eps, 0 < eps ->
     merely {m : nat & {u : fvec (R := R) m & {w : matrix (R := R) m 1 & {t : fvec (R := R) m &
       {c : R & forall x, a ≤ x -> x ≤ b
         -> Rabs (shallow sigma u w t c (fun _ => x) - f x) < eps}}}}}.

Corollary sigmoidal_universal1 `{lem : ExcludedMiddle} `{ua : Univalence}
    (sigma : R -> R) (hs : IsSigmoidal sigma)
  (hb : IsBoundedFun sigma) : IsUniversal1 sigma.
Proof. exact (sigmoidal_universal_1d_shallow sigma hs hb). Qed.

Corollary logistic_universal1 `{lem : ExcludedMiddle} `{ua : Univalence} : IsUniversal1 logistic.
Proof. exact logistic_universal_1d_shallow. Qed.

Corollary relu_universal1 `{lem : ExcludedMiddle} `{ua : Univalence} : IsUniversal1 relu.
Proof. exact relu_universal_1d_shallow. Qed.

Lemma dot_vec_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (a lo hi x : fvec (R := R) n)
  (hx : forall i, ((lo i ≤ x i) * (x i ≤ hi i))%type)
  : Rabs (dot a x) ≤ sum_fin n (fun i => Rabs (a i) * (Rabs (lo i) + Rabs (hi i))).
Proof.
  induction n as [|n IH]; cbn.
  - rewrite Rabs_R0. apply Rle_refl.
  - refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
    pose proof (IH (fun i => a (inl i)) (fun i => lo (inl i)) (fun i => hi (inl i))
                  (fun i => x (inl i)) (fun i => hx (inl i))) as k.
    assert (k2 : Rabs (x (inr tt)) ≤ Rabs (lo (inr tt)) + Rabs (hi (inr tt))).
    { destruct (hx (inr tt)) as [h1 h2]. apply Rabs_le.
      - pose proof (Rle_abs (- lo (inr tt))). rewrite Rabs_Ropp in *.
        pose proof (Rabs_pos (hi (inr tt))). linarith.
      - pose proof (Rle_abs (hi (inr tt))). pose proof (Rabs_pos (lo (inr tt))). linarith. }
    pose proof (Rabs_mult_le _ _ _ _ (Rle_refl (Rabs (a (inr tt)))) k2).
    unfold dot in k. linarith.
Qed.

(** A network of one input fed [a · x] is a network of [x]. *)
Lemma shallow_ridge `{ua : Univalence}
    (sigma : R -> R) {d m : nat} (u : fvec (R := R) m) (w : matrix (R := R) m 1)
  (t : fvec (R := R) m) (c : R) (a x : fvec (R := R) d)
  : shallow sigma u w t c (fun _ => dot a x)
    = shallow sigma u (fun j i => w j fin_last * a i) t c x.
Proof.
  unfold shallow. apply (ap (fun s => s + c)). apply sum_fin_ext. intro j.
  cbn. unfold dot. change (fin_last (n := 0)) with (inr tt : Fin 1).
  rewrite (sum_fin_mult_l (w j (inr tt))).
  rewrite (sum_fin_ext d _ (fun i => w j (inr tt) * a i * x i)).
  2:{ intro i. cring_paths. }
  apply (ap (fun s => u j * sigma (s + t j))). cring_paths.
Qed.

(** * 2. Networks on the box *)

Section Box.

  #[local] Existing Instance open_box.

  (** A bound for [a · x] on the box. *)
  Definition box_radius `{lem : ExcludedMiddle} `{ua : Univalence}
      {d : nat} (lo hi : fvec (R := R) d) (a : fvec (R := R) d) : R
    := sum_fin d (fun i => Rabs (a i) * (Rabs (lo i) + Rabs (hi i))).

  Example box_radius_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {d : nat} (lo hi : fvec (R := R) d) (a : fvec (R := R) d)
    : box_radius lo hi a = sum_fin d (fun i => Rabs (a i) * (Rabs (lo i) + Rabs (hi i)))
    := idpath.

  Lemma box_radius_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {d : nat} (lo hi : fvec (R := R) d) (a : fvec (R := R) d) : 0 ≤ (box_radius lo hi) a.
  Proof.
    unfold box_radius. apply sum_fin_nonneg. intro i.
    pose proof (Rabs_pos (lo i)). pose proof (Rabs_pos (hi i)).
    apply (Rmult_le_pos _ _ (Rabs_pos _)). linarith.
  Qed.

  Lemma dot_box_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (lo hi : fvec (R := R) d) (a : fvec (R := R) d) (x : box_space lo hi)
    : Rabs (dot a x.1) ≤ (box_radius lo hi) a.
  Proof. exact (dot_vec_bound a lo hi x.1 x.2). Qed.

  (** Some shallow network with activation [σ] is within [ε] of [g] on
      the box. *)
  Definition shallow_approx `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (lo hi : fvec (R := R) d)
      (sigma : R -> R) (g : box_space lo hi -> R) (eps : R) : Type
    := merely {m : nat & {u : fvec (R := R) m & {W : matrix (R := R) m d & {t : fvec (R := R) m &
         {c : R & forall x : box_space lo hi, Rabs (shallow sigma u W t c x.1 - g x) < eps}}}}}.

  Example shallow_approx_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (lo hi : fvec (R := R) d)
      (sigma : R -> R) (g : box_space lo hi -> R) (eps : R)
    : shallow_approx lo hi sigma g eps
      = merely {m : nat & {u : fvec (R := R) m & {W : matrix (R := R) m d & {t : fvec (R := R) m &
          {c : R & forall x : box_space lo hi, Rabs (shallow sigma u W t c x.1 - g x) < eps}}}}}
    := idpath.

  (** The network of no hidden units is [0]. *)
  Lemma shallow_approx_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (lo hi : fvec (R := R) d) (sigma : R -> R) (eps : R) (he : 0 < eps)
    : shallow_approx lo hi sigma (fun _ => 0) eps.
  Proof.
    apply tr.
    refine (0%nat; (fun i => Empty_rec i; (fun i => Empty_rec i; (fun i => Empty_rec i;
              (0; fun x => _))))).
    unfold shallow. cbn. assert (e : (0 : R) + 0 - 0 = 0) by cring_paths. rewrite e, Rabs_R0.
    exact he.
  Qed.

  Lemma shallow_approx_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (lo hi : fvec (R := R) d)
      (sigma : R -> R) (g1 g2 : box_space lo hi -> R) (e1 e2 : R)
    (h1 : shallow_approx lo hi sigma g1 e1) (h2 : shallow_approx lo hi sigma g2 e2)
    : shallow_approx lo hi sigma (fun x => g1 x + g2 x) (e1 + e2).
  Proof.
    strip_truncations. apply tr.
    destruct h1 as [m1 [u1 [W1 [t1 [c1 k1]]]]], h2 as [m2 [u2 [W2 [t2 [c2 k2]]]]].
    refine (_; (fin_app m1 m2 u1 u2; (fin_app m1 m2 W1 W2; (fin_app m1 m2 t1 t2;
              (c1 + c2; fun x => _))))).
    rewrite shallow_plus.
    pose proof (Rabs_triang (shallow sigma u1 W1 t1 c1 x.1 - g1 x)
                  (shallow sigma u2 W2 t2 c2 x.1 - g2 x)).
    pose proof (k1 x). pose proof (k2 x).
    assert (e : shallow sigma u1 W1 t1 c1 x.1 + shallow sigma u2 W2 t2 c2 x.1 - (g1 x + g2 x)
                = (shallow sigma u1 W1 t1 c1 x.1 - g1 x) + (shallow sigma u2 W2 t2 c2 x.1 - g2 x))
      by cring_paths.
    rewrite e. linarith.
  Qed.

  (** One term [c e^{a · x}], through a network of [t] on
      [[-B - 1, B + 1]], [B] the box radius of [a]. *)
  Lemma ridge_exp_approx `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (lo hi : fvec (R := R) d)
      (sigma : R -> R) (hu : IsUniversal1 sigma) (c : R)
    (a : fvec (R := R) d) (eps : R) (he : 0 < eps)
    : shallow_approx lo hi sigma (fun x => c * exp (dot a x.1)) eps.
  Proof.
    pose proof (box_radius_nonneg lo hi a) as hB.
    assert (hab : - (box_radius lo hi) a - 1 < (box_radius lo hi) a + 1) by linarith.
    refine (Trunc_functor (-1) _ (hu (fun s => c * exp s) _ _ hab
              (fun s _ _ => continuity_pt_scal c exp s (continuity_exp s)) eps he)).
    intros [m [u [w [t [c0 h]]]]].
    refine (m; (u; (fun j i => w j fin_last * a i; (t; (c0; fun x => _))))).
    rewrite <- shallow_ridge.
    destruct (Rabs_le_bounds _ _ (dot_box_bound lo hi a x)) as [h1 h2].
    exact (h (dot a x.1) ltac:(linarith) ltac:(linarith)).
  Qed.

  (** A sum of exponentials, each term within half of what the rest
      leaves. *)
  Lemma exp_sum_approx `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (lo hi : fvec (R := R) d) (sigma : R -> R) (hu : IsUniversal1 sigma)
    (l : list (R * fvec (R := R) d)) (eps : R) (he : 0 < eps)
    : shallow_approx lo hi sigma (fun x => exp_sum l x.1) eps.
  Proof.
    revert eps he. induction l as [|[c a] l IH]; intros eps he.
    - exact (shallow_approx_zero lo hi sigma eps he).
    - rewrite <- (Rhalf_sum eps).
      exact (shallow_approx_plus lo hi sigma _ _ _ _
               (ridge_exp_approx lo hi sigma hu c a _ (Rhalf_pos eps he)) (IH _ (Rhalf_pos eps he))).
  Qed.

  (** * 3. Density *)

  Theorem universal_approximation `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (lo hi : fvec (R := R) d) (sigma : R -> R) (hu : IsUniversal1 sigma)
    (f : box_space lo hi -> R) (cf : IsContinuous f) (eps : R) (he : 0 < eps)
    : merely {m : nat & {u : fvec (R := R) m & {W : matrix (R := R) m d & {t : fvec (R := R) m &
        {c : R & forall x : box_space lo hi, Rabs (shallow sigma u W t c x.1 - f x) < eps}}}}}.
  Proof.
    pose proof (Rhalf_pos eps he) as h2.
    pose proof (exp_span_dense lo hi f cf (eps / 2) h2) as k. strip_truncations.
    destruct k as [g [hg kg]]. strip_truncations. destruct hg as [l el].
    refine (Trunc_functor (-1) _ (exp_sum_approx lo hi sigma hu l (eps / 2) h2)).
    intros [m [u [W [t [c k]]]]]. refine (m; (u; (W; (t; (c; fun x => _))))).
    pose proof (k x) as k1. pose proof (kg x) as k2. rewrite (el x) in k2.
    pose proof (Rabs_triang (shallow sigma u W t c x.1 - exp_sum l x.1) (exp_sum l x.1 - f x)).
    assert (e : shallow sigma u W t c x.1 - f x
                = (shallow sigma u W t c x.1 - exp_sum l x.1) + (exp_sum l x.1 - f x))
      by cring_paths.
    rewrite e. pose proof (Rhalf_sum eps). linarith.
  Qed.

  Corollary sigmoidal_universal_approximation `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (lo hi : fvec (R := R) d) (sigma : R -> R)
    (hs : IsSigmoidal sigma) (hb : IsBoundedFun sigma)
    (f : box_space lo hi -> R) (cf : IsContinuous f) (eps : R) (he : 0 < eps)
    : merely {m : nat & {u : fvec (R := R) m & {W : matrix (R := R) m d & {t : fvec (R := R) m &
        {c : R & forall x : box_space lo hi, Rabs (shallow sigma u W t c x.1 - f x) < eps}}}}}.
  Proof. exact (universal_approximation lo hi sigma (sigmoidal_universal1 sigma hs hb) f cf eps he). Qed.

  Corollary logistic_universal_approximation `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (lo hi : fvec (R := R) d)
    (f : box_space lo hi -> R) (cf : IsContinuous f) (eps : R) (he : 0 < eps)
    : merely {m : nat & {u : fvec (R := R) m & {W : matrix (R := R) m d & {t : fvec (R := R) m &
        {c : R & forall x : box_space lo hi, Rabs (shallow logistic u W t c x.1 - f x) < eps}}}}}.
  Proof. exact (universal_approximation lo hi logistic logistic_universal1 f cf eps he). Qed.

  Corollary relu_universal_approximation `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d : nat} (lo hi : fvec (R := R) d)
    (f : box_space lo hi -> R) (cf : IsContinuous f) (eps : R) (he : 0 < eps)
    : merely {m : nat & {u : fvec (R := R) m & {W : matrix (R := R) m d & {t : fvec (R := R) m &
        {c : R & forall x : box_space lo hi, Rabs (shallow relu u W t c x.1 - f x) < eps}}}}}.
  Proof. exact (universal_approximation lo hi relu relu_universal1 f cf eps he). Qed.

End Box.
