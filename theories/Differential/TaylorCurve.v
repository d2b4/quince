(** Polynomial curves [t ↦ Σ_{i ≤ m} tⁱ / i! cᵢ] in a normed space, for
    Taylor's formula. The coefficient [tⁱ⁺¹ / (i + 1)!] has derivative
    [tⁱ / i!] ([fderiv_tcoef]), so the curve of order [m + 1] has as
    derivative the curve of order [m] of the shifted constants
    ([fderiv_taylor_curve]), and at [t = 0] the curve is [c₀]
    ([taylor_curve_zero]).

    Appending [i] copies of a vector [h] to [ws : Fin j -> X]
    ([snoc_rep]) lands in [Fin (add_tail i j)], where [add_tail] is the
    sum [i + j] by a recursion that moves one from [i] to [j], so that
    [i + 1] copies after [ws] are definitionally [i] copies after
    [(ws, h)].

    The results take [ExcludedMiddle] and, through the reals,
    [Univalence], but no choice.

    Original.

    Contents:
    1. The coefficients [tⁱ / i!]
    2. Polynomial curves
    3. Appending copies of a vector
    4. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations Monoid CRingTactic
  CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Inequalities Abs AbsTriangle Pow.
From Quince.Analysis Require Import TaylorPoly.
From Quince.Algebra Require Import Module Bilinear.
From Quince.Functional Require Import Normed NormedInstances.
From Quince.Differential Require Import FDeriv FDerivChain FDerivBilinear MeanValueIneq.

Local Open Scope hierarchy_scope.

(** * 1. The coefficients [tⁱ / i!] *)

Lemma fderiv_pow_R `{lem : ExcludedMiddle} `{ua : Univalence} (i : nat) (t : R)
  : HasFDerivAt Rabs Rabs (fun y => pow y (S i)) t (fun r => r * (INR (S i) * pow t i)).
Proof.
  induction i as [| i IH].
  - assert (e1 : (fun y : R => pow y 1) = (fun y => y))
      by (apply path_forall; intro y; exact (pow_1 y)).
    assert (e2 : (fun r : R => r * (INR 1 * pow t 0)) = (fun r => r))
      by (apply path_forall; intro r; change (r * ((1 + 0) * 1) = r); cring_paths).
    rewrite e1, e2. exact (hasfderivat_id t).
  - refine (transport (fun L => HasFDerivAt Rabs Rabs _ t L) _
              (fderiv_mult_bilinear Rabs Rabs Rabs mult _ Rabs (fun y => y) (fun y => pow y (S i)) t
                 (fun v => v) _ (hasfderivat_id t) IH)).
    2: { refine (tr (1; (Rlt_le_incl _ _ Rlt_0_1, fun u w => _))).
         rewrite Rmult_1_l, Rabs_mult. exact (Rle_refl _). }
    apply path_forall; intro r. rewrite (pow_S t i).
    change (INR (S (S i))) with (1 + INR (S i)). cring_paths.
Qed.

(** The coefficient [tⁱ / i!] of the [i]-th Taylor term. *)
Definition tcoef `{lem : ExcludedMiddle} `{ua : Univalence} (i : nat) (t : R) : R
  := pow t i / Rfact i.

(** The derivative of [tⁱ⁺¹ / (i + 1)!] is [tⁱ / i!]. *)
Lemma fderiv_tcoef `{lem : ExcludedMiddle} `{ua : Univalence} (i : nat) (t : R)
  : HasFDerivAt Rabs Rabs (tcoef (S i)) t (fun r => r * tcoef i t).
Proof.
  pose proof (fderiv_scal Rabs Rabs (/ Rfact (S i)) _ t _ (fderiv_pow_R i t)) as d.
  refine (transport011 (fun g L => HasFDerivAt Rabs Rabs g t L) _ _ d).
  - apply path_forall; intro y. unfold tcoef.
    change (/ Rfact (S i) * pow y (S i) = pow y (S i) / Rfact (S i)). cring_paths.
  - apply path_forall; intro r. unfold tcoef.
    change (/ Rfact (S i) * (r * (INR (S i) * pow t i)) = r * (pow t i / Rfact i)).
    rewrite (Rfact_S i). pose proof (INR_S_pos i). pose proof (Rfact_pos i).
    cfield_paths. split; positivity.
Qed.

(** * 2. Polynomial curves *)

Section Curve.

  Context {F : Type} `{Plus F, Zero F, Neg F, Scalar R F} `{lem : ExcludedMiddle}
    `{ua : Univalence} (nF : F -> R) `{!IsNormed F nF}.

  (** [t ↦ Σ_{i ≤ m} tⁱ / i! cᵢ]. *)
  Fixpoint taylor_curve (c : nat -> F) (m : nat) (t : R) : F :=
    match m with
    | O => c 0%nat
    | S m => taylor_curve c m t + scalar (tcoef (S m) t) (c (S m))
    end.

  Lemma fderiv_tcoef_scalar (i : nat) (v : F) (t : R)
    : HasFDerivAt Rabs nF (fun s => scalar (tcoef (S i) s) v) t
        (fun r => scalar (r * tcoef i t) v).
  Proof.
    pose proof (isboundedlinear_line nF v) as lv.
    exact (fderiv_compose Rabs Rabs nF (tcoef (S i)) (fun a => scalar a v) t _ _ (fderiv_tcoef i t)
             (fderiv_bounded_linear Rabs nF (fun a => scalar a v) _)).
  Qed.

  (** The derivative of the curve of order [m + 1] is the curve of
      order [m] of the shifted constants. *)
  Lemma fderiv_taylor_curve (c : nat -> F) (m : nat) (t : R)
    : HasFDerivAt Rabs nF (taylor_curve c (S m)) t
        (fun r => scalar r (taylor_curve (fun i => c (S i)) m t)).
  Proof.
    revert c; induction m as [| m IH]; intro c.
    - pose proof (fderiv_plus Rabs nF _ _ t _ _ (fderiv_const Rabs nF (c 0%nat) t)
                    (fderiv_tcoef_scalar 0 (c 1%nat) t)) as d.
      refine (transport (fun L => HasFDerivAt Rabs nF _ t L) _ d).
      apply path_forall; intro r. simpl.
      assert (e : tcoef 0 t = 1)
        by (unfold tcoef; change (1 / Rfact 0 = 1); rewrite Rfact_O; cfield_paths).
      rewrite e, Rmult_1_r. exact (monoid_unit_l (op := plus) (unit := 0) _).
    - pose proof (fderiv_plus Rabs nF _ _ t _ _ (IH c)
                    (fderiv_tcoef_scalar (S m) (c (S (S m))) t)) as d.
      refine (transport (fun L => HasFDerivAt Rabs nF _ t L) _ d).
      apply path_forall; intro r. simpl. rewrite scalar_plus_r, scalar_mult. reflexivity.
  Qed.

  Lemma taylor_curve_zero (c : nat -> F) (m : nat) : taylor_curve c m 0 = c 0%nat.
  Proof.
    induction m as [| m IH]; [reflexivity |]. simpl. rewrite IH.
    assert (e : tcoef (S m) 0 = 0)
      by (unfold tcoef; change (0 * pow 0 m / Rfact (S m) = 0); cring_paths).
    rewrite e, scalar_zero_l. exact (monoid_unit_r (op := plus) (unit := 0) _).
  Qed.

End Curve.

(** * 3. Appending copies of a vector *)

(** [i + j], by recursion that moves one from [i] to [j]. *)
Fixpoint add_tail (i j : nat) : nat :=
  match i with
  | O => j
  | S i => add_tail i (S j)
  end.

Lemma add_tail_succ (i j : nat) : add_tail i (S j) = S (add_tail i j).
Proof. revert j; induction i as [| i IH]; intro j; [reflexivity | exact (IH (S j))]. Qed.

Lemma add_tail_zero (i : nat) : add_tail i 0 = i.
Proof. induction i as [| i IH]; [reflexivity |]. exact (add_tail_succ i 0 @ ap S IH). Qed.

Lemma leq_add_tail (i j : nat) : (j <= add_tail i j)%nat.
Proof.
  revert j; induction i as [| i IH]; intro j; [exact (leq_refl j) |].
  exact (leq_trans (leq_succ_r (leq_refl j)) (IH (S j))).
Qed.

(** [(ws, h, …, h)], with [i] copies of [h] after [ws]. *)
Fixpoint snoc_rep {X : Type} (i : nat) : forall {j : nat}, (Fin j -> X) -> X -> Fin (add_tail i j) -> X
  := match i with
     | O => fun j ws h => ws
     | S i => fun j ws h => snoc_rep i (fin_snoc ws h) h
     end.

(** Copies of [h] after copies of [h] are copies of [h]. *)
Lemma snoc_rep_const `{Funext} {X : Type} (i j : nat) (h : X)
  : snoc_rep i (fun _ : Fin j => h) h = (fun _ => h).
Proof.
  revert j; induction i as [| i IH]; intro j; [reflexivity |].
  change (snoc_rep i (fin_snoc (fun _ : Fin j => h) h) h = (fun _ => h)).
  assert (e : fin_snoc (fun _ : Fin j => h) h = (fun _ => h))
    by (apply path_forall; intros [l | []]; reflexivity).
  rewrite e. exact (IH (S j)).
Qed.

(** * 4. Examples *)

Example tcoef_two `{lem : ExcludedMiddle} `{ua : Univalence} (t : R)
  : tcoef 2 t = t * (t * 1) / INR 2
  := idpath.

Example taylor_curve_two {F : Type} `{Plus F, Zero F, Neg F, Scalar R F}
    `{lem : ExcludedMiddle} `{ua : Univalence} (c : nat -> F) (t : R)
  : taylor_curve c 2 t = c 0%nat + scalar (tcoef 1 t) (c 1%nat) + scalar (tcoef 2 t) (c 2%nat)
  := idpath.

Example add_tail_two_three : add_tail 2 3 = 5%nat := idpath.

(** [snoc_rep 2 ws h] is [(ws, h, h)]. *)
Example snoc_rep_two {X : Type} (j : nat) (ws : Fin j -> X) (h : X)
  : snoc_rep 2 ws h = fin_snoc (fin_snoc ws h) h
  := idpath.
