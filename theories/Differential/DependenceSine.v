(** Differentiable dependence for a nonlinear field: [x' = sin x] on [R¹]. The field is
    [1]-Lipschitz and bounded by [1], so Differential/PicardLindelof gives a solution [φ y] on
    [[0, T₀]] from every [y], with [T₀ = picard_time 1 1 1 1]; from [0] the solution is taken
    to be the constant [0] ([sine_sol], [sine_sol_zero]). Its derivative [z ↦ cos z]
    (Analysis/Gradient's [deriv_lift1]) is [1]-Lipschitz, so [uniform_deriv_along] holds
    along every curve ([sine_uniform_deriv]). Along [φ 0 = 0] the variational equation is
    [Ψ' = cos 0 Ψ = Ψ], solved by [Ψ v t = eᵗ v], so Differential/LinearizeAlong's
    [differentiable_dependence_deriv] gives the derivative [v ↦ eᵗ v] of [y ↦ φ y t] at [0]
    for [t ∈ [0, T₀]] ([sine_dependence]). Every hypothesis of that theorem is discharged
    here, none assumed.

    The constant solution from [0] is chosen by excluded middle on [y = 0] so that
    [t ↦ cos (φ 0 t)] is continuous on all of [R], as [IsContinuousField] asks; Picard's
    solution is only known on [[0, T₀]].

    Original; the example of the variational equation (2.49) of G. Teschl, *Ordinary
    Differential Equations and Dynamical Systems*, the author's preliminary version of the AMS
    book (preface dated April 2012), section 2.4, p. 46, at the equilibrium [0] of
    [x' = sin x].

    Contents:
    1. The field [sin]
    2. Solutions
    3. Differentiable dependence at [0]
    4. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations OrderedRing CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives Exp ExpDerivative TrigSeries TrigDerivative
  TrigBounds FrechetDerivative Gradient.
From Quince.Topology Require Import InnerNorm.
From Quince.Differential Require Import FDeriv FDerivEuclid PicardMap PicardBounds PicardLindelof
  LinearizeAlong.

Local Open Scope hierarchy_scope.

(** * 1. The field [sin] *)

Definition sine_field `{lem : ExcludedMiddle} `{ua : Univalence}
    : R -> fvec (R := R) 1 -> fvec (R := R) 1 := fun _ => lift1 sin.

Definition sine_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
    : R -> fvec (R := R) 1 -> fvec (R := R) 1 -> fvec (R := R) 1
  := fun _ z v => scalar (cos (z fin_last)) v.

Section DependenceSine.

  Context `{Funext}.

  Local Notation V := (fvec (R := R) 1).
  Local Notation nV := (inner_norm (dot (n := 1))).

  Lemma inner_norm_vec1 `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : V) : nV v = Rabs (v fin_last).
  Proof.
    rewrite <- (inner_norm_R (v fin_last)). unfold inner_norm, InnerProductNorm.ip_norm.
    rewrite dot_vec1. reflexivity.
  Qed.

  Lemma sine_field_lipschitz `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) (y z : V)
    : nV (sine_field t y - sine_field t z) ≤ 1 * nV (y - z).
  Proof. rewrite !inner_norm_vec1, Rmult_1_l. exact (sin_lipschitz _ _). Qed.

  Lemma sine_field_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (y : V) : nV (sine_field t y) ≤ 1.
  Proof. rewrite inner_norm_vec1. exact (sin_abs_le _). Qed.

  Lemma iscontinuousfield_sine `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsContinuousField sine_field.
  Proof.
    intros t y e pe. refine (tr (e; (pe, fun s z _ hz => _))).
    pose proof (sine_field_lipschitz t y z) as k.
    change (sine_field s z) with (sine_field t z). linarith.
  Qed.

  Lemma sine_hasfderiv `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (z : V) : HasFDerivAt nV nV (sine_field t) z (sine_deriv t z).
  Proof.
    apply fderiv_iff_deriv.
    assert (e : z = fun _ => z fin_last) by (apply path_vec1; reflexivity).
    pose proof (deriv_lift1 sin (z fin_last) _ (derivable_pt_lim_sin (z fin_last))) as k.
    rewrite <- e in k. exact k.
  Qed.

  (** [|cos z - cos (X t)| ≤ |z - X t|], so [ρ = k] serves for every [k]. *)
  Lemma sine_uniform_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      (X : R -> V) (a b : R) : uniform_deriv_along sine_deriv X a b.
  Proof.
    intros k pk. refine (tr (k; (pk, fun t z v _ _ hz => _))).
    rewrite inner_norm_vec1 in hz. rewrite !inner_norm_vec1.
    change (Rabs (cos (z fin_last) * v fin_last - cos (X t fin_last) * v fin_last)
            ≤ k * Rabs (v fin_last)).
    assert (q : cos (z fin_last) * v fin_last - cos (X t fin_last) * v fin_last
                = (cos (z fin_last) - cos (X t fin_last)) * v fin_last) by cring_paths.
    rewrite q, Rabs_mult. refine (Rmult_le_compat_r _ _ _ (Rabs_pos _) _).
    pose proof (cos_lipschitz (z fin_last) (X t fin_last)).
    change ((z - X t) fin_last) with (z fin_last - X t fin_last) in hz. linarith.
  Qed.

  (** * 2. Solutions *)

  Definition sine_time `{lem : ExcludedMiddle} `{ua : Univalence}
      : R := picard_time (n := 1) 1 1 1 1.

  Definition sine_picard `{lem : ExcludedMiddle} `{ua : Univalence} (y : V) : R -> V
    := (picard_lindelof sine_field iscontinuousfield_sine 0 y 1 1 1 1 Rlt_0_1 Rlt_0_1
          (Rlt_le_incl _ _ Rlt_0_1) (Rlt_le_incl _ _ Rlt_0_1)
          (fun t z _ _ _ => sine_field_bound t z)
          (fun t u w _ _ _ _ => sine_field_lipschitz t u w)).1.

  Definition sine_sol `{lem : ExcludedMiddle} `{ua : Univalence} (y : V) : R -> V
    := match LEM (y = 0) _ with inl _ => fun _ => 0 | inr _ => sine_picard y end.

  Lemma sine_sol_solves `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : V) : solves_ivp sine_field 0 sine_time y (sine_sol y).
  Proof.
    unfold sine_sol. destruct (LEM (y = 0) _) as [p | _].
    - split.
      + exact p^.
      + intros t i _ _.
        assert (q : sine_field t 0 i = 0) by exact sin_0.
        rewrite q. exact (derivable_pt_lim_const 0 t).
    - destruct (picard_lindelof sine_field iscontinuousfield_sine 0 y 1 1 1 1 Rlt_0_1 Rlt_0_1
                  (Rlt_le_incl _ _ Rlt_0_1) (Rlt_le_incl _ _ Rlt_0_1)
                  (fun t z _ _ _ => sine_field_bound t z)
                  (fun t u w _ _ _ _ => sine_field_lipschitz t u w)).2 as [[h0 h1] _].
      split.
      + exact h0.
      + intros t i t1 t2. refine (h1 t i t1 _). unfold sine_time in t2. linarith.
  Qed.

  Lemma sine_sol_zero `{lem : ExcludedMiddle} `{ua : Univalence} : sine_sol 0 = fun _ => 0.
  Proof.
    unfold sine_sol. destruct (LEM (0 = 0) _) as [_ | n0].
    - reflexivity.
    - destruct (n0 idpath).
  Qed.

  (** * 3. Differentiable dependence at [0] *)

  (** The solutions of [x' = sin x] from near [0] move away from [0] at the rate [eᵗ] of the
      linearized equation [x' = x]. *)
  Theorem sine_dependence `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) (t1 : 0 ≤ t) (t2 : t ≤ sine_time)
    : HasDerivativeAt (fun y => sine_sol y t) 0 (fun h => scalar (exp t) h).
  Proof.
    assert (eA : (fun s => sine_deriv s (sine_sol 0 s)) = fun _ v => v).
    { rewrite sine_sol_zero. apply path_forall; intro s; apply path_forall; intro v.
      apply path_forall; intro i. change (cos 0 * v i = v i). rewrite cos_0. cring_paths. }
    pose proof (picard_time_pos (n := 1) 1 1 1 1 Rlt_0_1 Rlt_0_1 (Rlt_le_incl _ _ Rlt_0_1)
                  (Rlt_le_incl _ _ Rlt_0_1)) as p0.
    refine (differentiable_dependence_deriv 0 sine_time sine_field sine_deriv sine_hasfderiv
              (Rlt_le_incl _ _ p0) 1 (Rlt_le_incl _ _ Rlt_0_1) iscontinuousfield_sine
              (fun s y z _ _ => sine_field_lipschitz s y z) sine_sol sine_sol_solves 0
              (sine_uniform_deriv _ _ _) _ 1 (Rlt_le_incl _ _ Rlt_0_1) _
              (fun v s => scalar (exp s) v) _ t t1 t2).
    - rewrite eA. intros s y e pe. exact (tr (e; (pe, fun _ z _ hz => hz))).
    - intros s v _ _. rewrite (ap10 (ap10 eA s) v), Rmult_1_l. exact (Rle_refl _).
    - rewrite eA. intro v. split.
      + apply path_forall; intro i. change (exp 0 * v i = v i). rewrite exp_0. cring_paths.
      + intros s i _ _. change (derivable_pt_lim (fun r => exp r * v i) s (exp s * v i)).
        pose proof (derivable_pt_lim_scal (v i) exp s _ (derivable_pt_lim_exp s)) as k.
        assert (q : (fun y => v i * exp y) = (fun r => exp r * v i))
          by (apply path_forall; intro r; cring_paths).
        rewrite q, (Rmult_comm (v i)) in k. exact k.
  Qed.

End DependenceSine.

(** * 4. Examples *)

Example sine_field_at `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) (y : fvec (R := R) 1)
  : sine_field t y fin_last = sin (y fin_last) := idpath.

Example sine_deriv_at `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) (z v : fvec (R := R) 1)
  : sine_deriv t z v fin_last = cos (z fin_last) * v fin_last := idpath.

Example sine_time_at `{lem : ExcludedMiddle} `{ua : Univalence}
  : sine_time = Rmin 1 (Rmin (1 / (of_nat 1 * 1 + 1)) (1 / (of_nat 1 * 1 + 1))) := idpath.

(** Every [sine_picard y] starts at [y]. *)
Example sine_picard_start `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (y : fvec (R := R) 1)
  : sine_picard y 0 = y.
Proof.
  exact (fst (fst (picard_lindelof sine_field iscontinuousfield_sine 0 y 1 1 1 1 Rlt_0_1 Rlt_0_1
                     (Rlt_le_incl _ _ Rlt_0_1) (Rlt_le_incl _ _ Rlt_0_1)
                     (fun t z _ _ _ => sine_field_bound t z)
                     (fun t u w _ _ _ _ => sine_field_lipschitz t u w)).2)).
Qed.

(** At [t = 0] the derivative is the identity. *)
Example sine_dependence_0 `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext}
  : HasDerivativeAt (fun y => sine_sol y 0) 0 (fun h => scalar (exp 0) h)
  := sine_dependence 0 (Rle_refl 0)
       (Rlt_le_incl _ _ (picard_time_pos (n := 1) 1 1 1 1 Rlt_0_1 Rlt_0_1
                           (Rlt_le_incl _ _ Rlt_0_1) (Rlt_le_incl _ _ Rlt_0_1))).
