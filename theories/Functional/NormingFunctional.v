(** A norming functional: for [x ≠ 0] in a complex normed space, under
    the prime filter principle, a complex linear functional [φ] with
    [|φ v| ≤ ‖v‖] for every [v] and [φ x = ‖x‖] ([norming_functional]).

    Axler, *Measure, Integration & Real Analysis* (2020), author's PDF
    dated 12 June 2026, 6.72, p. 181 (page rendered), the case [F = C].
    As there, [ψ (α x) = α ‖x‖] on the line [U = {α x}] ([norming_line],
    [norming_psi]) is extended by Hahn–Banach, here
    [HahnBanachComplex.hahn_banach_complex], with the bound [c = 1]. The
    differences: Axler's [∥φ∥ = 1] is stated as the bound
    [|φ v| ≤ ‖v‖], which with [φ x = ‖x‖] gives it; and the theorem takes
    the prime filter principle, as [hahn_banach_complex] does. [ψ] has
    to be a map on the whole space: the coefficient [α] of a point of
    the line is unique, since [x ≠ 0] ([norming_coef_unique]), so it is
    read off by excluded middle ([norming_coef]), and is [0] off the
    line.

    Contents:
    1. The line through [x]
    2. The functional on the line
    3. The theorem
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import LatticeHom.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import Subgroup.
From Quince.Algebra Require Import Submodule.
From Quince.Algebra Require Import ModuleHom.
From Quince.Analysis Require Import Complex.
From Quince.Analysis Require Import ComplexModulus.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import HahnBanachComplex.

Local Open Scope hierarchy_scope.

Section Norming.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar C V} (nrm : V -> R)
    `{!IsNormedModule (K := C) V Cmod nrm} (x : V) (hx : x <> 0).

  (** * 1. The line through [x] *)

  (** The coefficient of a point of the line is unique. *)
  Lemma norming_coef_unique (l m : C) (e : scalar l x = scalar m x) : l = m.
  Proof.
    assert (nx : nrm x <> 0) by (intros p; exact (hx (normed_zero x p))).
    assert (z : scalar (l - m) x = 0).
    { rewrite scalar_plus_l, scalar_neg_l, e.
      exact (group_inv_r (op := plus) (unit := zero) (inv := neg) _). }
    pose proof (ap nrm z) as n. rewrite normed_scalar, (normed_norm_zero (K := C) Cmod nrm) in n.
    assert (c : Cmod (l - m) = 0).
    { transitivity (Cmod (l - m) * nrm x * / nrm x);
        [cfield_paths; exact nx | rewrite n; cring_paths]. }
    pose proof (Cmod_zero_eq _ c) as d. refine (_ @ ap (fun t => t + m) d @ _); cring_paths.
  Qed.

  (** [U = {α x}]. *)
  Definition norming_line (v : V) : Type := merely {l : C & v = scalar l x}.

  Lemma ishprop_norming_coef (v : V) : IsHProp {l : C & v = scalar l x}.
  Proof.
    apply hprop_allpath. intros [l p] [m q]. apply path_sigma_hprop.
    exact (norming_coef_unique l m (p^ @ q)).
  Qed.

  Global Instance issubmodule_norming_line : IsSubmodule (R := C) norming_line.
  Proof.
    snapply Build_IsSubmodule; [snapply Build_IsSubgroup |].
    - exact _.
    - exact (tr (0; (scalar_zero_l x)^)).
    - intros u v hu hv. strip_truncations. destruct hu as [l p], hv as [m q].
      exact (tr (l + m; ap011 plus p q @ (scalar_plus_l l m x)^)).
    - intros u hu. strip_truncations. destruct hu as [l p].
      exact (tr (- l; ap neg p @ (scalar_neg_l l x)^)).
    - intros r u hu. strip_truncations. destruct hu as [l p].
      exact (tr (r * l; ap (scalar r) p @ (scalar_mult r l x)^)).
  Qed.

  (** * 2. The functional on the line *)

  (** The coefficient [α] of [α x], and [0] off the line. *)
  Definition norming_coef (v : V) : C
    := match LEM (norming_line v) _ with
       | inl h => (Trunc_rec (IsTrunc0 := ishprop_norming_coef v) idmap h).1
       | inr _ => 0
       end.

  Lemma norming_coef_spec (l : C) : norming_coef (scalar l x) = l.
  Proof.
    unfold norming_coef. destruct (LEM (norming_line (scalar l x)) _) as [h | n].
    - set (s := Trunc_rec (IsTrunc0 := ishprop_norming_coef (scalar l x)) idmap h).
      exact (norming_coef_unique _ _ s.2^).
    - destruct (n (tr (l; idpath))).
  Qed.

  (** Axler's [ψ (α x) = α ‖x‖]. *)
  Definition norming_psi (v : V) : C := norming_coef v * C_of_R (nrm x).

  Lemma norming_psi_plus (u v : V) (hu : norming_line u) (hv : norming_line v)
    : norming_psi (u + v) = norming_psi u + norming_psi v.
  Proof.
    strip_truncations. destruct hu as [l p], hv as [m q]. destruct p^, q^. unfold norming_psi.
    rewrite <- scalar_plus_l, !norming_coef_spec. cring_paths.
  Qed.

  Lemma norming_psi_scalar (a : C) (u : V) (hu : norming_line u)
    : norming_psi (scalar a u) = a * norming_psi u.
  Proof.
    strip_truncations. destruct hu as [l p]. destruct p^. unfold norming_psi.
    rewrite <- scalar_mult, !norming_coef_spec. cring_paths.
  Qed.

  Lemma norming_psi_bound (u : V) (hu : norming_line u) : Cmod (norming_psi u) ≤ 1 * nrm u.
  Proof.
    strip_truncations. destruct hu as [l p]. destruct p^. unfold norming_psi.
    rewrite norming_coef_spec, Cmod_mult, Cmod_C_of_R, normed_scalar.
    rewrite (Rabs_right _ (normed_nonneg x)). apply Rle_of_eq. cring_paths.
  Qed.

  (** * 3. The theorem *)

  (** Axler's 6.72, for [F = C]: [|φ| ≤ ‖·‖] and [φ x = ‖x‖]. *)
  Theorem norming_functional `{!HasPrimeFilters ((V -> R) -> HProp)}
    : merely {phi : V -> C & prod (prod (IsModuleHom (R := C) phi) (phi x = C_of_R (nrm x)))
                                  (forall v, Cmod (phi v) ≤ nrm v)}.
  Proof.
    pose proof (hahn_banach_complex nrm 1 (Rlt_le_incl _ _ Rlt_0_1) norming_line norming_psi
                  norming_psi_plus norming_psi_scalar norming_psi_bound) as p.
    strip_truncations. destruct p as [phi [[hphi agree] bound]].
    apply tr. exists phi. refine ((hphi, _), fun v => _).
    - refine (agree x (tr ((1 : C); (scalar_one x)^)) @ _). unfold norming_psi.
      refine (ap (fun v => norming_coef v * _) (scalar_one x)^ @ _).
      rewrite norming_coef_spec, (scalar_one x). cring_paths.
    - refine (Rle_trans _ _ _ (bound v) (Rle_of_eq _ _ _)). cring_paths.
  Qed.

  (** * 4. Examples *)

  Example norming_line_x : norming_line x := tr ((1 : C); (scalar_one x)^).

  Example norming_coef_two : norming_coef (scalar 2 x) = 2 := norming_coef_spec 2.

  Example norming_psi_x : norming_psi (scalar 1 x) = C_of_R (nrm x).
  Proof. unfold norming_psi. rewrite norming_coef_spec. cring_paths. Qed.

End Norming.
