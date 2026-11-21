(** The constant coefficient of a composite power series in several
    variables: [(a ∘ g)_γ = a_0] for every multi-index [γ] of degree [0]
    ([mps_subst_const]), with no hypothesis on the inner families. The
    composite's coefficient at degree [0] is a sum over the outer indices
    of degree [0], so over [β = 0] alone ([msum_deg0]), and the power
    [g^0] is the unit family, [1] at the zero index
    ([mps_mpower_at_zero]).

    Original, written in docs/hints/28-pde.md, The Cauchy–Kowalevski
    theorem by majorants, step 11: the shifted right sides there have
    [(f̃_j)_0 = 0].

    Contents:
    1. Sums and products at the zero index
    2. The constant coefficient of a composite

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import FinSnoc.
From Quince.Reals Require Import Axioms.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPower.
From Quince.Analysis Require Import MultiCauchyProduct.
From Quince.Analysis Require Import MultiSubst.
From Quince.Analysis Require Import MultiPowerSum.
Local Open Scope hierarchy_scope.

(** * 1. Sums and products at the zero index *)

Lemma fin_snoc_zero `{Funext} (n : nat)
  : fin_snoc (fun _ : Fin n => 0%nat) 0%nat = (fun _ => 0%nat).
Proof. apply path_forall. intros [i | []]; reflexivity. Qed.

(** The only multi-index of degree [0] is [0]. *)
Lemma mdeg_eq_zero `{Funext} {n : nat} (β : Fin n -> nat) (h : mdeg β = 0%nat)
  : β = (fun _ => 0%nat).
Proof.
  apply path_forall. induction n as [| n IH].
  - intros [].
  - pose proof h as h'. unfold mdeg in h'. cbn in h'.
    assert (hl : mdeg (fun i => β (inl i)) = 0%nat).
    { revert h'. generalize (β (inr tt)). intros k. destruct k as [| k]; intros hk.
      - exact ((Nat.Core.nat_add_zero_r _)^ @ hk).
      - destruct (Nat.Core.neq_nat_zero_succ _ ((Nat.Core.nat_add_succ_r _ _)^ @ hk)^). }
    assert (hn : β (inr tt) = 0%nat).
    { revert h'.
      change (Nat.Core.nat_add (mdeg (fun i => β (inl i))) (β (inr tt)) = 0%nat
              -> β (inr tt) = 0%nat).
      rewrite hl. intros hk. exact hk. }
    intros [i | []]; [exact (IH _ hl i) | exact hn].
Qed.

Lemma msum_deg0 `{ua : Univalence} (n : nat) (F : (Fin n -> nat) -> R)
  : msum n 0 F = F (fun _ => 0%nat).
Proof.
  induction n as [| n IH].
  - cbn. apply ap. apply path_forall. intros [].
  - cbn. rewrite IH, (fin_snoc_zero n). apply Rplus_0_l.
Qed.

Lemma mconv_at_zero `{ua : Univalence} (n : nat) (a b : (Fin n -> nat) -> R)
  : mconv n a b (fun _ => 0%nat) = a (fun _ => 0%nat) * b (fun _ => 0%nat).
Proof.
  induction n as [| n IH].
  - reflexivity.
  - cbn. rewrite IH, (fin_snoc_zero n). apply Rplus_0_l.
Qed.

Lemma mone_at_zero (n : nat) : mone (fun _ : Fin n => 0%nat) = 1.
Proof. unfold mone. rewrite mdeg_zero. reflexivity. Qed.

Lemma mps_mpower_at_zero `{ua : Univalence} (N : nat) {n : nat}
  (g : Fin N -> (Fin n -> nat) -> R)
  : mps_mpower N g (fun _ => 0%nat) (fun _ => 0%nat) = 1.
Proof.
  induction N as [| N IH].
  - exact (mone_at_zero n).
  - cbn. rewrite mconv_at_zero, (IH (fun i => g (inl i)) ), mone_at_zero. apply Rmult_1_l.
Qed.

(** * 2. The constant coefficient of a composite *)

Theorem mps_subst_const `{ua : Univalence} (N n : nat) (a : (Fin N -> nat) -> R)
  (g : Fin N -> (Fin n -> nat) -> R) (γ : Fin n -> nat) (hγ : mdeg γ = 0%nat)
  : mps_subst N n a g γ = a (fun _ => 0%nat).
Proof.
  unfold mps_subst. rewrite hγ, (mdeg_eq_zero γ hγ). cbn.
  rewrite msum_deg0, mps_mpower_at_zero. cring_paths.
Qed.

(** In two outer and one inner variable, [(a ∘ g)_0 = a_0]. *)
Example mps_subst_const_test `{ua : Univalence} (a : (Fin 2 -> nat) -> R)
  (g : Fin 2 -> (Fin 1 -> nat) -> R)
  : mps_subst 2 1 a g (fun _ => 0%nat) = a (fun _ => 0%nat)
  := mps_subst_const 2 1 a g _ (mdeg_zero 1).
