(** The contour integral of a map [f : C -> V] into a complex Banach
    space along a path [g] with derivative [g'] on [[a, b]]:
    [∫_g f = ∫_{[a, b]} g'(t) f(g(t))] ([has_vec_path_integral]). It
    exists when [f ∘ g] and [g'] are bounded and uniformly continuous on
    [[a, b]] ([vec_path_integral_exists]); its norm is at most
    [(b − a) L M] when [|g'| ≤ L] and [‖f ∘ g‖ ≤ M] there
    ([has_vec_path_integral_ml]); and a bounded linear functional [φ]
    carries it to section 25's integral of [φ ∘ f] along [g]
    ([has_vec_path_integral_functional]).

    Written here, following Shapiro, MAT520 Lecture Notes (Princeton,
    typeset 2025-12-10), Definition 6.16 and Lemma 6.17, p. 50
    (rendered), read for this file. The differences: the path is given
    by [g] and a map [g'] that the statements do not ask to be its
    derivative, and the integrand is asked to be uniformly continuous
    rather than [g] piecewise smooth and [f] continuous; the
    independence of the parametrization is not proved; and Lemma 6.17's
    length [L(γ)] is replaced by [(b − a) L], which is at least the
    length when [|g'| ≤ L].

    Contents:
    1. The integral along a path
    2. The ML bound
    3. Bounded functionals

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Analysis Require Import Complex.
From Quince.Analysis Require Import ComplexModulus.
From Quince.Complex Require Import CIntegral.
From Quince.Complex Require Import CPathIntegral.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BanachIntegral.
From Quince.Functional Require Import BanachIntegralFunctional.
From Quince.Functional Require Import BanachScalarUniform.

Local Open Scope hierarchy_scope.

Section BanachPathIntegral.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar C V} (nrm : V -> R)
    `{!IsBanachModule V Cmod nrm}.

  (** * 1. The integral along a path *)

  (** [I = ∫_{[a, b]} g'(t) f(g(t))]. *)
  Definition has_vec_path_integral (f : C -> V) (g g' : R -> C) (a b : R) (I : V) : Type
    := has_vec_integral nrm (fun t => scalar (g' t) (f (g t))) a b I.

  (** Along [t ↦ t] on [[0, 1]], a constant [c] integrates to [c]. *)
  Example has_vec_path_integral_const (c : V)
    : has_vec_path_integral (fun _ => c) C_of_R (fun _ => 1) 0 1 c.
  Proof.
    unfold has_vec_path_integral.
    assert (e : (fun _ : R => scalar (1 : C) c) = (fun _ => c))
      by (apply path_forall; intro; exact (scalar_one c)).
    rewrite e.
    assert (e1 : scalar (C_of_R (1 - 0)) c = c).
    { assert (z : C_of_R (1 - 0) = 1) by (apply path_C; cbn; cring_paths).
      rewrite z. exact (scalar_one c). }
    exact (transport (has_vec_integral nrm (fun _ => c) 0 1) e1 (has_vec_integral_const nrm c 0 1)).
  Qed.

  Definition vec_path_integral_exists (f : C -> V) (g g' : R -> C) (a b L M : R) (hab : a ≤ b)
    (hL : forall t, a ≤ t -> t ≤ b -> Cmod (g' t) ≤ L)
    (hM : forall t, a ≤ t -> t ≤ b -> nrm (f (g t)) ≤ M)
    (hg' : vec_uniform_continuity_ab Cmod g' a b)
    (hf : vec_uniform_continuity_ab nrm (fun t => f (g t)) a b)
    : {I : V & has_vec_path_integral f g g' a b I}.
  Proof.
    exact (vec_integral_exists nrm _ a b hab
             (vec_uniform_continuity_scalar nrm g' (fun t => f (g t)) a b L M hL hM hg' hf)).
  Defined. (* data: the integral is its first component *)

  (** * 2. The ML bound *)

  (** [‖∫_g f‖ ≤ (b − a) L M] when [|g'| ≤ L] and [‖f ∘ g‖ ≤ M]. *)
  Theorem has_vec_path_integral_ml (f : C -> V) (g g' : R -> C) (a b L M : R) (I : V)
    (hab : a ≤ b) (hL : forall t, a ≤ t -> t ≤ b -> Cmod (g' t) ≤ L)
    (hM : forall t, a ≤ t -> t ≤ b -> nrm (f (g t)) ≤ M)
    (hI : has_vec_path_integral f g g' a b I)
    : nrm I ≤ (b - a) * (L * M).
  Proof.
    refine (has_vec_integral_bound nrm _ a b (L * M) I hab (fun t k1 k2 => _) hI).
    rewrite (normed_scalar (abs := Cmod)).
    pose proof (Rmult_le_compat_l _ _ _ (Cmod_nonneg (g' t)) (hM t k1 k2)) as r1.
    pose proof (normed_nonneg (abs := Cmod) (f (g t))) as n1.
    pose proof (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ n1 (hM t k1 k2)) (hL t k1 k2)) as r2.
    assert (z1 : M * Cmod (g' t) = Cmod (g' t) * M) by cring_paths.
    assert (z2 : M * L = L * M) by cring_paths.
    linarith.
  Qed.

  (** * 3. Bounded functionals *)

  (** [φ (∫_g f) = ∫_g φ ∘ f] for [|φ x| ≤ K ‖x‖]. *)
  Theorem has_vec_path_integral_functional (phi : V -> C) `{!IsModuleHom (R := C) phi}
    (K : R) (hK : 0 ≤ K) (hphi : forall x, Cmod (phi x) ≤ K * nrm x)
    (f : C -> V) (g g' : R -> C) (a b L M : R) (I : V) (hab : a ≤ b)
    (hL : forall t, a ≤ t -> t ≤ b -> Cmod (g' t) ≤ L)
    (hM : forall t, a ≤ t -> t ≤ b -> nrm (f (g t)) ≤ M)
    (hg' : vec_uniform_continuity_ab Cmod g' a b)
    (hf : vec_uniform_continuity_ab nrm (fun t => f (g t)) a b)
    (hI : has_vec_path_integral f g g' a b I)
    : has_path_integral (fun z => phi (f z)) g g' a b (phi I).
  Proof.
    refine (C_has_integral_ext _ _ a b _ (fun t => _)
              (has_vec_integral_functional nrm phi K hK hphi _ a b I hab
                 (vec_uniform_continuity_scalar nrm g' (fun t => f (g t)) a b L M hL hM hg' hf)
                 hI)).
    cbn beta. rewrite (modulehom_scalar phi).
    change (scalar (g' t) (phi (f (g t)))) with (g' t * phi (f (g t))). cring_paths.
  Qed.

End BanachPathIntegral.
