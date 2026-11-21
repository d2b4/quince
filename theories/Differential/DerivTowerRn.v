(** On [Rⁿ], with the Euclidean norm, a derivative tower
    ([Differential/DerivTower]) is section 16's derivative form of the
    iterated partials ([Tensor/HigherDerivative]): if [D] is a tower of
    order [K] for [f : Rⁿ → R] and [P] are iterated partials of [f] up
    to order [K], then [D k y vs = derivative_form P k y vs] for
    [k ≤ K] ([derivtower_derivative_form]). So the form is then
    symmetric under every permutation ([derivative_form_perm]), with no
    continuity of the partials, which section 16's
    [derivative_form_symmetric] asks.

    A Fréchet derivative [A] of [G : Rⁿ → R] at [y] gives the partials
    [A eᵢ] ([rpartial_of_fderiv]). The proof is by induction on [k].
    The form of order [k + 1] on [(vs, v)] is
    [Σᵢ vᵢ · array_form k (P (i :: ·) y) vs]. On the tower's side,
    [D (k + 1) y (vs, v) = Σᵢ vᵢ D (k + 1) y (vs, eᵢ)] by linearity in
    the last argument, and [D (k + 1) y (vs, eᵢ)] is the [i]-th partial
    of [z ↦ D k z vs], which by induction is [z ↦ derivative_form P k z vs].
    Its partial passes through the array form, a finite sum of
    products ([Tensor/IteratedDirectional.derivable_array_form]).

    The results take [ExcludedMiddle] and, through the reals,
    [Univalence], but no choice.

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National
    Taiwan University (dated 2012-04-26), 2.4.1, p. 8: a derivative
    [f'(x)] gives the partial derivatives, [Dᵢ f(x) hᵢ = f'(x)(0, …, hᵢ, …, 0)].
    Here applied at every order of a tower on [Rⁿ].

    Contents:
    1. Partials from a Fréchet derivative
    2. A tower is the derivative form

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets FinSnoc Operations Notations Monoid.
From Quince.Reals Require Import Axioms Abs.
From Quince.Combinatorics Require Import ListSum.
From Quince.Analysis Require Import Derivatives PartialIncrement.
From Quince.Algebra Require Import Module ModuleHom FreeModule SymmetricGroup.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Tensor Require Import Shape TensorArray ArrayForm IteratedPartials IteratedDirectional
  HigherDerivative.
From Quince.Functional Require Import NormedInstances BoundedLinear BoundedMultilinearSpace.
From Quince.Differential Require Import FDeriv FDerivChain FDerivEuclid MeanValueIneq DerivTower
  Schwarz DerivTowerSymmetric TaylorIntegral.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Agreement.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}.

  #[local] Existing Instance isinnerproduct_dot.

  Local Notation V := (fvec (R := R) n).
  Local Notation L k := (BoundedMultilinear R (inner_norm dot) Rabs k).

  (** * 1. Partials from a Fréchet derivative *)

  (** A Fréchet derivative [A] of [G] at [y] has [A eᵢ] as the [i]-th
      partial of [G] at [y]. *)
  Lemma rpartial_of_fderiv (G : V -> R) (y : V) (A : V -> R)
      (hG : HasFDerivAt (inner_norm dot) Rabs G y A) (i : Fin n)
    : rpartial G y i (A (fbasis n i)).
  Proof.
    unfold rpartial. apply derivable_pt_lim_of_fderiv.
    assert (e : y + scalar 0 (fbasis n i) = y).
    { rewrite scalar_zero_l. exact (monoid_unit_r (op := plus) (unit := 0) y). }
    pose proof (fderiv_compose Rabs (inner_norm dot) Rabs (fun s => y + scalar s (fbasis n i)) G 0
                  _ _ (fderiv_line (inner_norm dot) y (fbasis n i) 0)
                  (transport (fun z => HasFDerivAt (inner_norm dot) Rabs G z A) e^ hG)) as d.
    refine (transport (fun M => HasFDerivAt Rabs Rabs _ 0 M) _ d).
    apply path_forall; intro r.
    pose proof (@bounded_hom _ _ _ _ _ _ _ _ _ _ (fst hG)) as mh.
    exact (modulehom_scalar A r (fbasis n i)).
  Qed.

  (** * 2. A tower is the derivative form *)

  Theorem derivtower_derivative_form (K : nat) (f : V -> R) (D : forall k : nat, V -> L k)
      (hD : IsDerivTower (inner_norm dot) Rabs K f D) (P : list (Fin n) -> V -> R)
      (hP : IsIteratedPartials K f P)
    : forall k : nat, (k <= K)%nat -> forall (y : V) (vs : Fin k -> V),
      D k y vs = derivative_form P k y vs.
  Proof.
    intro k; induction k as [| k IH]; intros hk y vs.
    - change (D 0%nat y vs = P nil y). refine (_ @ fst hD y @ (fst hP y)^).
      change (D 0%nat y vs = D 0%nat y fin_zero_vec). apply ap. apply path_forall; intros [].
    - pose proof (IH (leq_trans (leq_succ_r (leq_refl k)) hk)) as IHk.
      rewrite <- (fin_snoc_eta vs).
      enough (hx : forall (ws : Fin k -> V) (v : V),
                D (S k) y (fin_snoc ws v) = derivative_form P (S k) y (fin_snoc ws v))
        by exact (hx _ _).
      intros ws v.
      pose proof (fderiv_bml_apply (inner_norm dot) Rabs (D k) y _ (snd hD k y hk) ws) as d.
      (* [D (k + 1) y (ws, eᵢ)] is the [i]-th partial of [z ↦ D k z ws]. *)
      assert (ei : forall i, D (S k) y (fin_snoc ws (fbasis n i))
                             = array_form k (fun a => P (i :: word_of_idx k a) y) ws).
      { intro i. pose proof (rpartial_of_fderiv _ y _ d i) as p1.
        assert (p2 : rpartial (fun z => D k z ws) y i
                       (array_form k (fun a => P (i :: word_of_idx k a) y) ws)).
        { refine (transport (fun G => rpartial G y i _) (path_forall _ _ (fun z => (IHk z ws)^)) _).
          refine (derivable_array_form k
                    (fun s a => P (word_of_idx k a) (y + scalar s (fbasis n i))) _ 0 _ ws).
          intro a. refine (snd hP (word_of_idx k a) _ y i).
          rewrite length_word_of_idx. exact hk. }
        exact (uniqueness_limite _ 0 _ _ p1 p2). }
      change (D (S k) y (fin_snoc ws v)
              = sum_fin n (fun i => v i * array_form k (fun a => P (i :: word_of_idx k a) y) ws)).
      pose proof (ismodulehom_bml_last (inner_norm dot) Rabs (D (S k) y) ws) as mh.
      set (Lw := fun h => D (S k) y (fin_snoc ws h)).
      change (Lw v = sum_fin n (fun i => v i * array_form k (fun a => P (i :: word_of_idx k a) y) ws)).
      refine (ap Lw (fvec_decompose n v) @ _).
      rewrite (sum_fin_hom Lw (modulehom_zero Lw) (modulehom_plus Lw) n).
      apply sum_fin_ext; intro i. rewrite <- (ei i).
      exact (modulehom_scalar Lw (v i) (fbasis n i)).
  Qed.

  (** Where a tower of order [K] exists, the derivative form of order
      [k ≤ K] is unchanged by every permutation of its arguments, with
      no continuity of the partials ([derivtower_perm]). *)
  Corollary derivative_form_perm (K : nat) (f : V -> R) (D : forall k : nat, V -> L k)
      (hD : IsDerivTower (inner_norm dot) Rabs K f D) (P : list (Fin n) -> V -> R)
      (hP : IsIteratedPartials K f P) (k : nat) (hk : (k <= K)%nat) (s : perm (Fin k))
      (y : V) (vs : Fin k -> V)
    : derivative_form P k y (fun i => vs (s i)) = derivative_form P k y vs.
  Proof.
    rewrite <- !(derivtower_derivative_form K f D hD P hP k hk y).
    exact (derivtower_perm _ _ K f D hD k hk s y vs).
  Qed.

End Agreement.
