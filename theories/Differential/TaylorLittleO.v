(** Taylor's formula with a little-o remainder for a derivative tower:
    if [D] is a tower of order [n + 1] for [f : E -> F]
    ([Differential/DerivTower]), then
    [‖f (x + h) - Σ_{i ≤ n + 1} D i x (h, …, h) / i!‖ ≤ ε ‖h‖ⁿ⁺¹] for [h]
    small enough ([taylor_little_o]).

    The proof bounds more: for fixed first arguments [ws : Fin j -> E],
    along the curve [t ↦ x + t h],
    [‖D j (x + t h) ws - Σ_{i ≤ m} tⁱ / i! D (j + i) x (ws, h, …, h)‖
     ≤ ε ‖h‖ᵐ ‖ws₁‖ ⋯ ‖ws_j‖] for [t ∈ [0, 1]] ([taylor_curve_bound]), by
    induction on [m ≥ 1]. For [m = 1] it is the derivative of [D j] at
    [x]. For [m + 1], the derivative in [t] of the curve's difference is
    the difference of order [m] for [D (j + 1)] at the arguments
    [(ws, h)], and the mean value inequality along [t]
    (Differential/MeanValueCurve) bounds the increment. The constants
    shift by one place definitionally ([Differential/TaylorCurve]). The
    proof needs no symmetry of the derivatives.

    The results take [ExcludedMiddle] and, through the reals,
    [Univalence], but no choice.

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National
    Taiwan University (dated 2012-04-26), 2.3.3, p. 8, for the
    expansion [f (x + h) = Σ_{k ≤ p} f⁽ᵏ⁾(x) h⁽ᵏ⁾ / k! + R], there with
    an integral remainder for [f] in [Cᵖ⁺¹]. Here the remainder is
    little-o of [‖h‖ⁿ⁺¹] for a tower of order [n + 1], with no
    continuity of the derivatives.

    Contents:
    1. The bound along the curve
    2. Taylor's formula

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations Monoid Group CRingTactic
  CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Inequalities Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import TaylorPoly.
From Quince.Algebra Require Import Module ModuleHom Bilinear.
From Quince.Functional Require Import Normed NormedInstances BoundedMultilinear
  BoundedMultilinearSpace BoundedMultilinearCurry.
From Quince.Differential Require Import FDeriv FDerivChain MeanValueCurve MeanValueIneq TaylorCurve
  DerivTower Schwarz.

Local Open Scope hierarchy_scope.

(** * 1. The bound along the curve *)

Section Towers.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    `{lem : ExcludedMiddle} `{ua : Univalence}
    (nE : E -> R) (nF : F -> R) `{!IsNormed E nE} `{!IsNormed F nF}.

  Local Notation L k := (BoundedMultilinear R nE nF k).

  (** [m = 1]: the derivative of [D j] at [x], along [t ↦ x + t h]. *)
  Lemma taylor_curve_one (n : nat) (f : E -> F) (D : forall k : nat, E -> L k)
      (hD : IsDerivTower nE nF n f D) (x : E) (j : nat) (hj : (S j <= n)%nat)
      (eps : R) (pe : 0 < eps)
    : merely {d : R & prod (0 < d) (forall h, nE h < d -> forall t, 0 ≤ t -> t ≤ 1 ->
        forall ws : Fin j -> E,
        nF (D j (x + scalar t h) ws
            - taylor_curve (fun i => D (add_tail i j) x (snoc_rep i ws h)) 1 t)
          ≤ eps * pow (nE h) 1 * ml_prod nE ws)}.
  Proof.
    refine (Trunc_functor _ _ (snd (snd hD j x hj) eps pe)). intros [d [pd hd]].
    refine (d; (pd, fun h sh t t0 t1 ws => _)).
    assert (sth : nE (scalar t h) ≤ nE h).
    { rewrite normed_scalar, (Rabs_pos_eq t t0).
      pose proof (Rmult_le_compat_r _ _ _ (normed_nonneg (abs := Rabs) h) t1) as q.
      rewrite Rmult_1_l in q. exact q. }
    pose proof (bml_le Rabs nE nF j
                  (fremainder (D j) x (bml_curry Rabs nE nF (D (S j) x)) (scalar t h)) ws) as b.
    pose proof (hd (scalar t h) (Rle_lt_trans _ _ _ sth sh)) as b2.
    assert (e : D j (x + scalar t h) ws
                - taylor_curve (fun i => D (add_tail i j) x (snoc_rep i ws h)) 1 t
                = fremainder (D j) x (bml_curry Rabs nE nF (D (S j) x)) (scalar t h) ws).
    { change (D j (x + scalar t h) ws - (D j x ws + scalar (tcoef 1 t) (D (S j) x (fin_snoc ws h)))
              = D j (x + scalar t h) ws - D j x ws - D (S j) x (fin_snoc ws (scalar t h))).
      pose proof (ismodulehom_bml_last nE nF (D (S j) x) ws) as mh.
      refine (_ @ ap (fun z => D j (x + scalar t h) ws - D j x ws - z)
                    (modulehom_scalar (fun h' => D (S j) x (fin_snoc ws h')) t h)^).
      assert (et : tcoef 1 t = t).
      { unfold tcoef. rewrite pow_1. change (t / Rfact (S 0) = t). rewrite Rfact_S, Rfact_O.
        change (t / ((1 + 0) * 1) = t). cfield_paths. positivity. }
      rewrite et, (abgroup_inv_op (A := F) (op := plus)). exact (sg_assoc (op := plus) _ _ _). }
    rewrite e. refine (Rle_trans _ _ _ b _).
    pose proof (ml_prod_nonneg nE (normed_nonneg (abs := Rabs)) ws) as mp.
    rewrite (pow_1 (nE h)).
    refine (Rmult_le_compat_r _ _ _ mp (Rle_trans _ _ _ b2 _)).
    exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pe) sth).
  Qed.

  (** For every [m ≥ 1] and fixed first arguments [ws], with [m + j ≤ n]:
      [‖D j (x + t h) ws - Σ_{i ≤ m} tⁱ / i! D (j + i) x (ws, h, …, h)‖
       ≤ ε ‖h‖ᵐ ‖ws₁‖ ⋯ ‖ws_j‖] for small [h] and [t ∈ [0, 1]]. *)
  Lemma taylor_curve_bound (n : nat) (f : E -> F) (D : forall k : nat, E -> L k)
      (hD : IsDerivTower nE nF n f D) (x : E)
    : forall (m j : nat), (add_tail (S m) j <= n)%nat -> forall eps : R, 0 < eps ->
      merely {d : R & prod (0 < d) (forall h, nE h < d -> forall t, 0 ≤ t -> t ≤ 1 ->
        forall ws : Fin j -> E,
        nF (D j (x + scalar t h) ws
            - taylor_curve (fun i => D (add_tail i j) x (snoc_rep i ws h)) (S m) t)
          ≤ eps * pow (nE h) (S m) * ml_prod nE ws)}.
  Proof.
    intro m; induction m as [| m IH]; intros j hj eps pe.
    - exact (taylor_curve_one n f D hD x j hj eps pe).
    - refine (Trunc_functor _ _ (IH (S j) hj eps pe)). intros [d [pd hd]].
      refine (d; (pd, fun h sh t0 t0a t0b ws => _)).
      pose proof (leq_trans (leq_add_tail (S m) (S j)) hj) as hj'.
      set (c := fun i => D (add_tail i j) x (snoc_rep i ws h)).
      set (g := fun t => D j (x + scalar t h) ws - taylor_curve c (S (S m)) t).
      set (M := eps * pow (nE h) (S m) * ml_prod nE (fin_snoc ws h)).
      assert (hg : forall t, 0 ≤ t -> t ≤ 1 -> HasFDerivAt Rabs nF g t
                (fun r => D (S j) (x + scalar t h) (fin_snoc ws (scalar r h))
                          - scalar r (taylor_curve (fun i => c (S i)) (S m) t))).
      { intros t _ _.
        exact (fderiv_minus Rabs nF _ _ t _ _
                 (fderiv_compose Rabs nE nF (fun s => x + scalar s h) (fun y => D j y ws) t _ _
                    (fderiv_line nE x h t)
                    (fderiv_bml_apply nE nF (D j) _ _ (snd hD j _ hj') ws))
                 (fderiv_taylor_curve nF c (S m) t)). }
      assert (hM : forall t, 0 ≤ t -> t ≤ 1 ->
                nF (D (S j) (x + scalar t h) (fin_snoc ws (scalar 1 h))
                    - scalar 1 (taylor_curve (fun i => c (S i)) (S m) t)) ≤ M).
      { intros t ta tb. rewrite !scalar_one. exact (hd h sh t ta tb (fin_snoc ws h)). }
      pose proof (mvi_curve nF g _ M hM hg t0 t0a t0b) as mv.
      assert (g0 : g 0 = 0).
      { unfold g.
        rewrite (taylor_curve_zero nF), scalar_zero_l, (monoid_unit_r (op := plus) (unit := 0) x).
        exact (group_inv_r (op := plus) (unit := 0) _). }
      rewrite g0, (group_inv_unit (A := F) (op := plus) (unit := 0) (inv := neg)),
        (monoid_unit_r (op := plus) (unit := 0) (g t0)) in mv.
      refine (Rle_trans _ _ _ mv _).
      assert (eM : M = eps * pow (nE h) (S (S m)) * ml_prod nE ws).
      { unfold M. change (ml_prod nE (fin_snoc ws h)) with (ml_prod nE ws * nE h).
        rewrite (pow_S (nE h) (S m)). cring_paths. }
      assert (pM : 0 ≤ M).
      { rewrite eM. pose proof (ml_prod_nonneg nE (normed_nonneg (abs := Rabs)) ws).
        pose proof (normed_nonneg (abs := Rabs) h). positivity. }
      rewrite <- eM. pose proof (Rmult_le_compat_l _ _ _ pM t0b) as q.
      rewrite Rmult_1_r in q. exact q.
  Qed.

  (** * 2. Taylor's formula *)

  (** [Σ_{i ≤ m} D i x (h, …, h) / i!]. *)
  Definition taylor_sum (D : forall k : nat, E -> L k) (x h : E) (m : nat) : F
    := taylor_curve (fun i => D i x (fun _ => h)) m 1.

  (** Taylor's formula with a little-o remainder: for a tower of order
      [n + 1], [f (x + h)] is its Taylor sum of order [n + 1] up to
      [ε ‖h‖ⁿ⁺¹] for small [h]. *)
  Theorem taylor_little_o (n : nat) (f : E -> F) (D : forall k : nat, E -> L k)
      (hD : IsDerivTower nE nF (S n) f D) (x : E) (eps : R) (pe : 0 < eps)
    : merely {d : R & prod (0 < d) (forall h, nE h < d ->
        nF (f (x + h) - taylor_sum D x h (S n)) ≤ eps * pow (nE h) (S n))}.
  Proof.
    assert (hn : (add_tail (S n) 0 <= S n)%nat).
    { rewrite add_tail_zero. exact (leq_refl _). }
    refine (Trunc_functor _ _ (taylor_curve_bound (S n) f D hD x n 0 hn eps pe)).
    intros [d [pd hd]]. refine (d; (pd, fun h sh => _)).
    pose proof (hd h sh 1 (Rlt_le_incl _ _ Rlt_0_1) (Rle_refl 1) fin_zero_vec) as b.
    assert (e1 : D 0%nat (x + scalar 1 h) fin_zero_vec = f (x + h)).
    { rewrite scalar_one. exact (fst hD (x + h)). }
    assert (e2 : (fun i => D (add_tail i 0) x (snoc_rep i fin_zero_vec h))
                 = (fun i => D i x (fun _ => h))).
    { apply path_forall; intro i.
      assert (z : (fin_zero_vec : Fin 0 -> E) = (fun _ => h)) by (apply path_forall; intros []).
      rewrite z, snoc_rep_const. destruct (add_tail_zero i)^. reflexivity. }
    rewrite e1, e2 in b. change (ml_prod nE (fin_zero_vec : Fin 0 -> E)) with 1 in b.
    rewrite Rmult_1_r in b. exact b.
  Qed.

  (** The Taylor sum of order one is [D 0 x + D 1 x (h)], with
      coefficient [1¹ / 1!]. *)
  Example taylor_sum_one (D : forall k : nat, E -> L k) (x h : E)
    : taylor_sum D x h 1 = D 0%nat x (fun _ => h) + scalar (tcoef 1 1) (D 1%nat x (fun _ => h))
    := idpath.

End Towers.
