(** The variational equation [Y' = A (t) Y] of a solution: a linear field, with [A (t)] a
    linear map of [Rⁿ] bounded by [K] on [[a, b]]. Such a field is [K]-Lipschitz
    ([linfield_lipschitz]), so its solutions are unique (Differential/PicardDependence).
    A sum and a multiple of solutions solve it from the sum and the multiple of their initial
    values, so the solution [Ψ v] from [v] is linear in [v] at each time ([variational_hom]),
    and [‖Ψ v t‖ ≤ ‖v‖ e^{n K (t - a)}] ([variational_bound]). The solutions [Ψ v] are
    assumed, one for each [v], not constructed here, and they are vectors, where Teschl's
    (2.50) solves for the matrix [∂φ/∂x] from [I]. [A] is any such linear field, of which his
    [A (t) = ∂f/∂x (t, φ (t))] is one.

    Original; G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the author's
    preliminary version of the AMS book (preface dated April 2012), section 2.4, the first
    variational equation (2.49) and its integral form (2.50), p. 46, which Teschl calls linear
    without proof.

    Contents:
    1. Linear fields
    2. Solutions linear in the initial value
    3. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Monoid OrderedRing CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule ModuleHom GroupHom.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Exp Derivatives.
From Quince.Topology Require Import InnerNorm.
From Quince.Differential Require Import PicardMap PicardBounds PicardDependence.

Local Open Scope hierarchy_scope.

Section VariationalEquation.

  Context `{Funext} {n : nat} (a b : R) (hab : a ≤ b).

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  (** * 1. Linear fields *)

  Lemma linfield_minus `{ua : Univalence}
      (A : R -> V -> V) (hA : forall t, IsModuleHom (A t))
      (t : R) (y z : V) : A t (y - z) = A t y - A t z.
  Proof.
    pose proof (hA t). rewrite (modulehom_plus (A t)). apply ap. exact (grouphom_inv (A t) z).
  Qed.

  Lemma linfield_lipschitz `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : R -> V -> V) (hA : forall t, IsModuleHom (A t)) (K : R)
      (hK : forall t v, a ≤ t -> t ≤ b -> nV (A t v) ≤ K * nV v)
      (t : R) (y z : V) (t1 : a ≤ t) (t2 : t ≤ b)
    : nV (A t y - A t z) ≤ K * nV (y - z).
  Proof. rewrite <- (linfield_minus A hA). exact (hK t _ t1 t2). Qed.

  (** * 2. Solutions linear in the initial value *)

  Context (Psi : V -> R -> V).

  Lemma variational_plus_solves `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : R -> V -> V) (hA : forall t, IsModuleHom (A t))
      (hPsi : forall v, solves_ivp A a b v (Psi v)) (v w : V)
    : solves_ivp A a b (v + w) (fun t => Psi v t + Psi w t).
  Proof.
    split.
    - rewrite (fst (hPsi v)), (fst (hPsi w)). reflexivity.
    - intros t i t1 t2. pose proof (hA t). rewrite (modulehom_plus (A t)).
      exact (derivable_pt_lim_plus _ _ t _ _ (snd (hPsi v) t i t1 t2) (snd (hPsi w) t i t1 t2)).
  Qed.

  Lemma variational_scalar_solves `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : R -> V -> V) (hA : forall t, IsModuleHom (A t))
      (hPsi : forall v, solves_ivp A a b v (Psi v)) (r : R) (v : V)
    : solves_ivp A a b (scalar r v) (fun t => scalar r (Psi v t)).
  Proof.
    split.
    - rewrite (fst (hPsi v)). reflexivity.
    - intros t i t1 t2. pose proof (hA t). rewrite (modulehom_scalar (A t)).
      exact (derivable_pt_lim_scal r _ t _ (snd (hPsi v) t i t1 t2)).
  Qed.

  Theorem variational_hom `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : R -> V -> V) (hA : forall t, IsModuleHom (A t)) (cA : IsContinuousField A) (K : R)
      (K0 : 0 ≤ K) (hK : forall t v, a ≤ t -> t ≤ b -> nV (A t v) ≤ K * nV v)
      (hPsi : forall v, solves_ivp A a b v (Psi v))
      (t : R) (t1 : a ≤ t) (t2 : t ≤ b) : IsModuleHom (fun v => Psi v t).
  Proof.
    split.
    - intros v w.
      exact (ivp_unique_lipschitz a b hab A cA K K0 (linfield_lipschitz A hA K hK) (v + w) _ _
               (hPsi (v + w)) (variational_plus_solves A hA hPsi v w) t t1 t2).
    - intros r v.
      exact (ivp_unique_lipschitz a b hab A cA K K0 (linfield_lipschitz A hA K hK) (scalar r v) _ _
               (hPsi (scalar r v)) (variational_scalar_solves A hA hPsi r v) t t1 t2).
  Qed.

  Theorem variational_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : R -> V -> V) (hA : forall t, IsModuleHom (A t)) (cA : IsContinuousField A) (K : R)
      (K0 : 0 ≤ K) (hK : forall t v, a ≤ t -> t ≤ b -> nV (A t v) ≤ K * nV v)
      (hPsi : forall v, solves_ivp A a b v (Psi v)) (v : V) (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : nV (Psi v t) ≤ nV v * exp (of_nat n * K * (t - a)).
  Proof.
    pose proof (lipschitz_dependence a b hab A cA K K0 (linfield_lipschitz A hA K hK) v 0 (Psi v) (Psi 0)
                  (hPsi v) (hPsi 0) t t1 t2) as k.
    assert (z : Psi 0 t = 0).
    { pose proof (@modulehom_scalar _ _ _ _ _ _ _ _ (variational_hom A hA cA K K0 hK hPsi t t1 t2) 0 0) as e. cbn beta in e.
      assert (s0 : forall u : V, scalar (R := R) 0 u = 0).
      { intro u. apply path_forall. intro i. change (0 * u i = 0). cring_paths. }
      rewrite !s0 in e. exact e. }
    rewrite z in k.
    assert (e0 : forall u : V, u - 0 = u).
    { intro u. apply path_forall. intro i. change (u i + - 0 = u i). cring_paths. }
    rewrite !e0 in k. exact k.
  Qed.

End VariationalEquation.

(** * 3. Examples *)

(** The zero field: its solutions are the constants, and [Ψ v t = v]. *)
Example variational_zero_const `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (a b : R) (v : fvec (R := R) n)
  : solves_ivp (fun _ (y : fvec (R := R) n) => 0) a b v (fun _ => v).
Proof.
  split.
  - reflexivity.
  - intros t i _ _. exact (derivable_pt_lim_const (v i) t).
Qed.
