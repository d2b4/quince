(** Families in some of the variables as families in all of them: for a map of variables
    [e : Fin n → Fin N], the lift of a family [a] in [n] variables is the composite
    [a ∘ (y_(e 1), …, y_(e n))] ([mps_lift]), a family in [N] variables. Its coefficient at
    degree [0] is [a_0] ([mps_lift_const]); it is majorised by the lift of a majorant
    ([mps_lift_majorises]); where [|x_j| ≤ s / 2] and a majorant of [a] converges at
    [(s, …, s)], it sums at [x] to the sum of [a] at [x ∘ e] ([mps_lift_sum]); and its
    coefficients are then bounded at [s / 2] by that majorant's sum ([mps_lift_coef_le]).

    Original, written for docs/hints/28-pde.md, The Cauchy–Kowalevski theorem by majorants,
    sub-node (h1b1): the data of the Cauchy problem are families in the spatial variables
    [x'], and the right sides for general data take them as families in all the arguments
    of [f_j]. The lemmas are [MultiSubstSum.mps_subst_sum] and
    [MultiSubstBound.mps_subst_coef_le] with coordinate families as the inner families.

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiMajorant.
From Quince.Analysis Require Import MultiPower.
From Quince.Analysis Require Import MultiSumExchange.
From Quince.Analysis Require Import MultiSubst.
From Quince.Analysis Require Import MultiSubstSum.
From Quince.Analysis Require Import MultiSubstBound.
From Quince.Analysis Require Import MultiSubstConst.
From Quince.Analysis Require Import MultiVar.
From Quince.PDE Require Import CauchyKowalevskiSums.
From Quince.PDE Require Import CauchyKowalevskiShift.
From Quince.PDE Require Import CauchyKowalevskiShiftBound.
Local Open Scope hierarchy_scope.

(** [a ∘ (y_(e 1), …, y_(e n))]. *)
Definition mps_lift {n N : nat} (e : Fin n -> Fin N) (a : (Fin n -> nat) -> R)
  : (Fin N -> nat) -> R
  := mps_subst n N a (fun i => mvar (e i)).

(** At the zero index the lift has [a]'s constant coefficient. *)
Example mps_lift_zero `{ua : Univalence} (e : Fin 1 -> Fin 2) (a : (Fin 1 -> nat) -> R)
  : mps_lift e a (fun _ => 0%nat)
    = 0 + msum 1 0 (fun β => a β * mps_mpower 1 (fun i => mvar (e i)) β (fun _ => 0%nat))
  := idpath.

Section Lift.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n N : nat} (e : Fin n -> Fin N).

  Lemma mps_lift_const (a : (Fin n -> nat) -> R) (γ : Fin N -> nat) (hγ : mdeg γ = 0%nat)
    : mps_lift e a γ = a (fun _ => 0%nat).
  Proof. exact (mps_subst_const n N a _ γ hγ). Qed.

  Lemma mps_lift_majorises (a A : (Fin n -> nat) -> R) (hA : mps_majorises A a)
    : mps_majorises (mps_lift e A) (mps_lift e a).
  Proof.
    intros γ. refine (mps_subst_le n N a A hA _ _ γ (fun i δ _ => _)).
    exact (Rle_of_path _ _ (Rabs_right _ (mvar_nonneg (e i) δ))).
  Qed.

  Context (a A : (Fin n -> nat) -> R) (hA : mps_majorises A a) (s : R) (hs : 0 ≤ s)
    (SA : R) (hSA : mps_sum A (fun _ => s) SA).

  Let hh : (0:R) < 1 / 2 := fst (fst (ck_half (lem := lem))).
  Let hh1 : 1 / 2 < (1:R) := snd (fst (ck_half (lem := lem))).
  Let hG (i : Fin n) : mps_majorises (mvar (e i)) (mvar (e i))
    := fun δ => Rle_of_path _ _ (Rabs_right _ (mvar_nonneg (e i) δ)).
  Let hG0 (i : Fin n) (δ : Fin N -> nat) (h : (mdeg δ < 1)%nat) : mvar (e i) δ = 0
    := mvar_low (e i) δ h.

  (** Where [|x_j| ≤ s / 2], the lift sums at [x] to the sum of [a] at [x ∘ e]. *)
  Theorem mps_lift_sum (x : Fin N -> R) (hx : forall j, Rabs (x j) ≤ 1 / 2 * s) (L : R)
    (hL : mps_sum a (fun i => x (e i)) L)
    : mps_sum (mps_lift e a) x L.
  Proof.
    exact (mps_subst_sum a A hA _ _ hG hG0 (fun _ => s) (fun _ => hs) (1 / 2)
             (Rlt_le_incl _ _ hh) hh1 (fun _ => s) (fun i => mps_sum_mvar (e i) (fun _ => s))
             SA hSA x hx (fun i => x (e i)) (fun i => mps_sum_mvar (e i) x) L hL).
  Qed.

  (** The lift's coefficients are bounded at [s / 2] by [SA]. *)
  Lemma mps_lift_coef_le (γ : Fin N -> nat)
    : Rabs (mps_lift e a γ) * pow (1 / 2 * s) (mdeg γ) ≤ SA.
  Proof.
    exact (mps_subst_coef_le a A _ _ hG0 s hs (1 / 2) (Rlt_le_incl _ _ hh) hh1 (fun _ => s) SA
             hA hG (fun i => mps_sum_mvar (e i) (fun _ => s)) hSA γ).
  Qed.

End Lift.
