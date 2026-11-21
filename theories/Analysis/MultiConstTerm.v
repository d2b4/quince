(** A family less its constant term, and the partial derivatives of a function of the first
    [n] of [n + 1] variables, for the Cauchy–Kowalevski theorem with general data
    (docs/hints/28-pde.md, The Cauchy–Kowalevski theorem by majorants, sub-node (h1b2)).
    [mps_nc a = a − a_0 · 1] has no constant term ([mps_nc_low]), keeps [a]'s coefficient
    bound ([mps_nc_bound]) and sums to [A − a_0] where [a] sums to [A] ([mps_nc_sum]). If
    [F] has the partial derivative [l] in [x_i] at [x'], then [x ↦ F (x')] has it in
    [x_(inl i)] at [x] ([rpartial_restrict_inl]), and [0] in the last variable
    ([rpartial_restrict_inr]).

    Original: elementary facts, written here.

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import FreeModule.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import PartialIncrement.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiPower.
From Quince.Analysis Require Import MultiPowerSum.
From Quince.Analysis Require Import MultiDelta.
From Quince.Analysis Require Import MultiSubstConst.
From Quince.Analysis Require Import MultiSliceScale.
Local Open Scope hierarchy_scope.

(** * 1. A family less its constant term *)

(** [a − a_0 · 1]. *)
Definition mps_nc {n : nat} (a : (Fin n -> nat) -> R) : (Fin n -> nat) -> R
  := fun β => a β + (- a (fun _ => 0%nat)) * mone β.

Example mps_nc_at_zero `{ua : Univalence} (a : (Fin 2 -> nat) -> R)
  : mps_nc a (fun _ => 0%nat) = 0.
Proof. unfold mps_nc. rewrite mone_at_zero. cring_paths. Qed.

Lemma mps_sum_zero_fam `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (x : Fin n -> R) : mps_sum (fun _ : Fin n -> nat => 0) x 0.
Proof.
  pose proof (mps_sum_scal 0 mone x 1 (mps_sum_mone x)) as h.
  assert (e1 : (fun α : Fin n -> nat => 0 * mone α) = (fun _ => 0))
    by (apply path_forall; intros α; cring_paths).
  assert (e2 : (0 : R) * 1 = 0) by cring_paths.
  rewrite e1, e2 in h. exact h.
Qed.

Section NoConstant.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (a : (Fin n -> nat) -> R).

  Lemma mps_nc_low (δ : Fin n -> nat) (h : (mdeg δ < 1)%nat) : mps_nc a δ = 0.
  Proof.
    rewrite (mdeg_eq_zero δ (leq_antisym (leq_pred' h) (leq_zero_l _))).
    unfold mps_nc. rewrite mone_at_zero. cring_paths.
  Qed.

  Lemma mps_nc_bound (r M : R) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (h : forall β, Rabs (a β) * pow r (mdeg β) ≤ M) (β : Fin n -> nat)
    : Rabs (mps_nc a β) * pow r (mdeg β) ≤ M.
  Proof.
    destruct (dec (mdeg β = 0%nat)) as [h0 | h0].
    - rewrite (mps_nc_low β (transport (fun k => (k < 1)%nat) h0^ (leq_refl 1))), Rabs_R0.
      assert (e : (0 : R) * pow r (mdeg β) = 0) by cring_paths. rewrite e. exact hM.
    - assert (e : mps_nc a β = a β).
      { unfold mps_nc. rewrite mone_mdelta.
        destruct (mdelta_cases n (fun _ => 0%nat) β) as [z | [_ hβ]].
        - rewrite z. cring_paths.
        - destruct (h0 (ap mdeg (path_forall _ _ hβ)^ @ mdeg_zero n)). }
      rewrite e. exact (h β).
  Qed.

  Lemma mps_nc_sum (x : Fin n -> R) (A : R) (h : mps_sum a x A)
    : mps_sum (mps_nc a) x (A + - a (fun _ => 0%nat)).
  Proof.
    pose proof (mps_sum_plus a _ x A _ h (mps_sum_scal (- a (fun _ => 0%nat)) mone x 1
                                            (mps_sum_mone x))) as h1.
    assert (e : - a (fun _ => 0%nat) * 1 = - a (fun _ => 0%nat)) by cring_paths.
    rewrite e in h1. exact h1.
  Qed.

End NoConstant.

(** * 2. Partial derivatives of a function of [x'] *)

Section Restrict.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (F : fvec (R := R) n -> R)
    (x : fvec (R := R) (S n)).

  Lemma rpartial_restrict_inl (i : Fin n) (l : R) (h : rpartial F (fun k => x (inl k)) i l)
    : rpartial (fun y : fvec (S n) => F (fun k => y (inl k))) x (inl i) l.
  Proof.
    unfold rpartial in *.
    assert (e : (fun t => F (fun k => (x + scalar t (fbasis (S n) (inl i))) (inl k)))
                = (fun t => F ((fun k => x (inl k)) + scalar t (fbasis n i)))).
    { apply path_forall; intros t. apply ap, path_forall; intros k.
      change (x (inl k) + t * kronecker (S n) (inl k) (inl i)
              = x (inl k) + t * kronecker n k i).
      rewrite kronecker_inl_inl. reflexivity. }
    rewrite e. exact h.
  Qed.

  Lemma rpartial_restrict_inr
    : rpartial (fun y : fvec (S n) => F (fun k => y (inl k))) x (inr tt) 0.
  Proof.
    unfold rpartial.
    assert (e : (fun t => F (fun k => (x + scalar t (fbasis (S n) (inr tt))) (inl k)))
                = (fun _ => F (fun k => x (inl k)))).
    { apply path_forall; intros t. apply ap, path_forall; intros k.
      change (x (inl k) + t * kronecker (S n) (inl k) (inr tt) = x (inl k)).
      rewrite kronecker_inl_inr. cring_paths. }
    rewrite e. exact (derivable_pt_lim_const _ _).
  Qed.

End Restrict.
