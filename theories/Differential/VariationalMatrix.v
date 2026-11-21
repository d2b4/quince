(** The first variational equation solved for the matrix: for a field [A] of linear maps of
    [Rⁿ], jointly continuous and bounded by [K] on [[a, b]], the solution of [y' = A(t) y]
    from every [v] on all of [[a, b]] ([linear_solution], by global existence for a Lipschitz
    field), and the matrix [Ψ] whose column [j] is the solution from the [j]-th basis vector
    ([variational_matrix]). It starts at the identity ([variational_matrix_start]), acts on
    [v] as the solution from [v] ([variational_matrix_apply]), solves [Ψ' = A(t) Ψ] entrywise
    ([variational_matrix_deriv]) and its integral form [Ψ(t) = I + ∫ₐᵗ A(s) Ψ(s) ds]
    ([variational_matrix_integral]), and is the only matrix function that starts at [I] and
    solves it ([variational_matrix_unique]).

    Original; G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the author's
    preliminary version of the AMS book (preface dated April 2012), section 2.4, the first
    variational equation (2.49) and its integral equation (2.50), p. 46 (text, 2026-11-20),
    where Teschl says a solution exists by "similar fixed point techniques as before"; here
    by his Corollary 2.6, p. 41 (Differential/PicardGlobal). As in
    Differential/VariationalEquation, [A] is any such field, of which Teschl's
    [A(t, x) = ∂f/∂x (t, φ(t, t₀, x))] is one, and [t₀ = a], so the matrix is solved forward
    on [[a, b]]; the Examples check [A = 0], where [Ψ = I].

    Contents:
    1. The solution from every initial value
    2. The matrix
    3. The variational equation and its integral form
    4. Uniqueness
    5. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Reals Require Import Axioms Derived Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule ModuleHom Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Continuity Derivatives Integral IntegralContinuous FTC.
From Quince.Topology Require Import InnerNorm Hilbert.
From Quince.Differential Require Import PicardMap PicardBounds PicardDependence PicardUnique
  PicardGlobal VariationalEquation.

Local Open Scope hierarchy_scope.

Section VariationalMatrix.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (a b : R) (hab : a ≤ b)
    (A : R -> fvec (R := R) n -> fvec (R := R) n) (hA : forall t, IsModuleHom (A t))
    (cA : IsContinuousField A) (K : R) (K0 : 0 ≤ K)
    (hK : forall t v, a ≤ t -> t ≤ b -> inner_norm dot (A t v) ≤ K * inner_norm dot v).

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  (** * 1. The solution from every initial value *)

  (** Teschl's Corollary 2.6 for the linear field: a solution of [y' = A(t) y] from [v] on
      all of [[a, b]]. *)
  Definition linear_solution (v : V) : {Y : R -> V & solves_ivp A a b v Y}
    := picard_global a b hab A cA (a; (Rle_refl a, hab)) v K K0 (linfield_lipschitz a b A hA K hK).

  (** * 2. The matrix *)

  (** Column [j] of [Ψ t] is the solution from the [j]-th basis vector. *)
  Definition variational_matrix (t : R) : matrix (R := R) n n
    := fun i j => (linear_solution (fbasis n j)).1 t i.

  Theorem variational_matrix_start : variational_matrix a = identity_matrix n.
  Proof.
    apply path_forall; intro i. apply path_forall; intro j.
    exact (ap (fun w => w i) (fst (linear_solution (fbasis n j)).2)).
  Qed.

  (** [Ψ t v] is the solution from [v]. *)
  Theorem variational_matrix_apply (v : V) (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : matrix_apply (variational_matrix t) v = (linear_solution v).1 t.
  Proof.
    pose proof (variational_hom a b hab (fun w => (linear_solution w).1) A hA cA K K0 hK
                  (fun w => (linear_solution w).2) t t1 t2) as h.
    exact (matrix_of_hom_apply (fun w => (linear_solution w).1 t) v)^.
  Qed.

  (** * 3. The variational equation and its integral form *)

  (** The integrand: entry [(i, j)] of [A(s) Ψ(s)] is the [i]-th coordinate of [A(s)] applied
      to column [j]. *)
  Lemma variational_integrand_at (s : R) (i j : Fin n)
    : matrix_mult (matrix_of_hom (A s)) (variational_matrix s) i j
      = A s ((linear_solution (fbasis n j)).1 s) i.
  Proof.
    pose proof (hA s).
    exact (ap (fun w => w i) (matrix_of_hom_apply (A s) ((linear_solution (fbasis n j)).1 s)))^.
  Qed.

  (** Teschl's (2.49) entrywise: [Ψ' = A(t) Ψ]. *)
  Theorem variational_matrix_deriv (t : R) (i j : Fin n) (t1 : a ≤ t) (t2 : t ≤ b)
    : derivable_pt_lim (fun s => variational_matrix s i j) t
        (matrix_mult (matrix_of_hom (A t)) (variational_matrix t) i j).
  Proof.
    rewrite variational_integrand_at.
    exact (snd (linear_solution (fbasis n j)).2 t i t1 t2).
  Qed.

  Lemma variational_integrand_continuous (i j : Fin n) (s : R) (s1 : a ≤ s) (s2 : s ≤ b)
    : continuity_pt (fun s => matrix_mult (matrix_of_hom (A s)) (variational_matrix s) i j) s.
  Proof.
    set (Y := (linear_solution (fbasis n j)).1).
    assert (hY : forall l, continuity_pt (fun s => Y s l) s).
    { intro l. exact (derivable_continuous_pt _ _ _ (snd (linear_solution (fbasis n j)).2 s l s1 s2)). }
    apply continuity_pt_of_full. intros e he.
    pose proof (cA s (Y s) e he) as h1. strip_truncations. destruct h1 as [r1 [hr1 h1]].
    pose proof (coords_continuous a b hab Y s hY r1 hr1) as h2. strip_truncations.
    destruct h2 as [r2 [hr2 h2]].
    refine (tr (Rmin r1 r2; (Rmin_pos _ _ hr1 hr2, fun s' hs => _))).
    rewrite !variational_integrand_at. rewrite Rdist_sym in hs.
    pose proof (Rmin_l r1 r2). pose proof (Rmin_r r1 r2).
    assert (k1 : Rdist s s' < r1) by linarith. assert (k2 : Rdist s s' < r2) by linarith.
    refine (Rle_lt_trans _ _ _ _ (h1 s' (Y s') k1 (h2 s' k2))).
    unfold Rdist. rewrite Rabs_minus_sym.
    exact (coord_le_norm (A s (Y s) - A s' (Y s')) i).
  Qed.

  Lemma variational_integrable (i j : Fin n) (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : Riemann_integrable (fun s => matrix_mult (matrix_of_hom (A s)) (variational_matrix s) i j)
        a t.
  Proof.
    apply (continuity_implies_RiemannInt _ a t t1). intros s s1 s2.
    apply variational_integrand_continuous; linarith.
  Qed.

  (** Teschl's (2.50) entrywise: [Ψ(t) = I + ∫ₐᵗ A(s) Ψ(s) ds]. *)
  Theorem variational_matrix_integral (i j : Fin n) (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : variational_matrix t i j
      = identity_matrix n i j
        + RiemannInt (fun s => matrix_mult (matrix_of_hom (A s)) (variational_matrix s) i j)
            a t (variational_integrable i j t t1 t2).
  Proof.
    rewrite (FTC_Riemann (fun s => variational_matrix s i j) _ a t _
               (fun s s1 s2 => variational_matrix_deriv s i j s1 ltac:(linarith))).
    rewrite variational_matrix_start. cring_paths.
  Qed.

  (** * 4. Uniqueness *)

  (** A matrix function from [I] that solves [Φ' = A(t) Φ] on [[a, b]] is [Ψ] there. *)
  Theorem variational_matrix_unique (Phi : R -> matrix (R := R) n n)
    (h0 : Phi a = identity_matrix n)
    (hd : forall t i j, a ≤ t -> t ≤ b
          -> derivable_pt_lim (fun s => Phi s i j) t (matrix_mult (matrix_of_hom (A t)) (Phi t) i j))
    (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : Phi t = variational_matrix t.
  Proof.
    apply path_forall; intro i. apply path_forall; intro j.
    assert (sol : solves_ivp A a b (fbasis n j) (fun s k => Phi s k j)).
    { split.
      - apply path_forall; intro k. exact (ap (fun w => w k j) h0).
      - intros s k s1 s2. pose proof (hA s).
        refine (transport (derivable_pt_lim _ s) _ (hd s k j s1 s2)).
        exact (ap (fun w => w k) (matrix_of_hom_apply (A s) (fun l => Phi s l j)))^. }
    exact (ap (fun w => w i)
             (ivp_unique_lipschitz a b hab A cA K K0 (linfield_lipschitz a b A hA K hK)
                (fbasis n j) _ _ sol (linear_solution (fbasis n j)).2 t t1 t2)).
  Qed.

End VariationalMatrix.

(** * 5. Examples *)

Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (a b : R) (hab : a ≤ b).

  Local Notation V := (fvec (R := R) n).
  Local Notation Z := (fun (_ : R) (_ : V) => 0 : V).

  Lemma ismodulehom_zero_field (t : R) : IsModuleHom (Z t).
  Proof.
    split.
    - intros v w. apply path_forall; intro i. change (0 = 0 + 0 :> R). cring_paths.
    - intros r v. apply path_forall; intro i. change (0 = r * 0 :> R). cring_paths.
  Qed.

  Lemma zero_field_bound (t : R) (v : V) (t1 : a ≤ t) (t2 : t ≤ b)
    : inner_norm dot (Z t v) ≤ 0 * inner_norm dot v.
  Proof.
    rewrite (inner_norm_zero dot). assert (e : 0 * inner_norm dot v = 0) by cring_paths.
    rewrite e. exact (Rle_refl 0).
  Qed.

  Local Notation Psi0 := (variational_matrix a b hab Z ismodulehom_zero_field
                            iscontinuousfield_zero 0 (Rle_refl 0) zero_field_bound).

  (** For [A = 0], [Ψ t = I]: Teschl's test with [Ψ' = 0]. *)
  Example variational_matrix_zero (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : Psi0 t = identity_matrix n.
  Proof.
    symmetry. refine (variational_matrix_unique a b hab Z ismodulehom_zero_field
                        iscontinuousfield_zero 0 (Rle_refl 0) zero_field_bound
                        (fun _ => identity_matrix n) idpath _ t t1 t2).
    intros s i j _ _.
    refine (transport (derivable_pt_lim _ s) _ (derivable_pt_lim_const _ s)).
    unfold matrix_mult. refine (_ @ ap (sum_fin n) (path_forall _ _ (fun l => _))).
    - exact (sum_fin_zero n)^.
    - change (0 = 0 * identity_matrix n l j). cring_paths.
  Qed.

  (** For [A = 0] the solution from [v] is constant. *)
  Example linear_solution_zero (v : V) (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : (linear_solution a b hab Z ismodulehom_zero_field iscontinuousfield_zero 0 (Rle_refl 0)
         zero_field_bound v).1 t = v.
  Proof.
    refine ((variational_matrix_apply a b hab Z ismodulehom_zero_field iscontinuousfield_zero 0
               (Rle_refl 0) zero_field_bound v t t1 t2)^ @ _).
    rewrite (variational_matrix_zero t t1 t2). exact (matrix_apply_identity v).
  Qed.

End Examples.
