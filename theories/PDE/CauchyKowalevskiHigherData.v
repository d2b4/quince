(** The data of the first-order system of a higher-order Cauchy–Kowalevski problem
    (docs/hints/28-pde.md, The Cauchy–Kowalevski theorem by majorants, sub-node (h1c2b)).
    Given the Cauchy data [ψ_(i,k)] of [∂_n^k u_i] on [x_n = 0], as coefficient families
    in the spatial variables, the datum of the unknown [u_(α,i)], [α = (α', k)], is
    [∂'^(α') ψ_(i,k)] ([ck_hi_data], by [MultiDerivIter.mps_dmulti]). If
    [|(ψ_(i,k))_β| r^|β| ≤ M] and every order [q i] is at most [Q], all these data, and the
    right sides [f_i], are bounded at the radius [ρ_Q] by the constant [M_Q] of
    [MultiDerivIter] ([ck_hi_data_hyps]): these are the hypotheses
    [CauchyKowalevskiHigher.cauchy_kowalevski_higher_system] takes. The data are
    compatible, [∂_ℓ ψ_(i,(α',k)) = ψ_(i,(α' + e_ℓ,k))] ([ck_hi_data_step], sub-node
    (h1c2c1), by [MultiDerivComm.mps_dmulti_minc]).

    Original, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), proof of Corollary 20, p. 11: "The initial condition for
    [u_(α,i)] is obtained from that of [∂_n^(α_n) u_i] by applying the 'spatial'
    differential operator [∂_1^(α_1) ⋯ ∂_(n−1)^(α_(n−1))]". The notes give no bound; the one
    here is from [MultiPartial.mps_deriv_coef_bound], once for each unit of [α'].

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
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiDerivIter.
From Quince.Analysis Require Import MultiDerivComm.
From Quince.PDE Require Import CauchyKowalevskiHigher.
Local Open Scope hierarchy_scope.

(** The datum of [u_(α,i)], [α = (α', k)]: [∂'^(α') ψ_(i,k)]. *)
Definition ck_hi_data {n' m : nat} {q : Fin m -> nat}
  (ψ : Fin m -> nat -> (Fin n' -> nat) -> R) (x : ck_hi_ix n' q) : (Fin n' -> nat) -> R
  := mps_dmulti x.2.1 (ψ x.1 x.2.2.1).

(** The unknown [u_((0, k), i)] takes the datum [ψ_(i,k)] itself. *)
Example ck_hi_data_top (ψ : Fin 1 -> nat -> (Fin 1 -> nat) -> R)
  : ck_hi_data (q := fun _ : Fin 1 => 1%nat) ψ
      (inr tt; ((fun _ : Fin 1 => 0%nat); (1%nat; leq_refl 1))) = ψ (inr tt) 1%nat
  := idpath.

(** The data are compatible: [∂_ℓ ψ_(i,(α',k)) = ψ_(i,(α' + e_ℓ,k))], whatever the
    proofs of [|α'| + k ≤ q i] and [|α' + e_ℓ| + k ≤ q i]. *)
Theorem ck_hi_data_step `{ua : Univalence} {n' m : nat} {q : Fin m -> nat}
  (ψ : Fin m -> nat -> (Fin n' -> nat) -> R) (i : Fin m) (α' : Fin n' -> nat) (k : nat)
  (l : Fin n') (h : (nat_add (mdeg α') k <= q i)%nat)
  (h' : (nat_add (mdeg (minc l α')) k <= q i)%nat)
  : ck_hi_data ψ (i; (minc l α'; (k; h'))) = mps_deriv n' l (ck_hi_data ψ (i; (α'; (k; h)))).
Proof. exact (mps_dmulti_minc (ψ i k) α' l). Qed.

Section Data.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat} (q : Fin m -> nat)
    (Q : nat) (hQ : forall i, (q i <= Q)%nat) (M r : R) (hM : 0 < M) (hr : 0 < r)
    (f : Fin m -> (Fin N -> nat) -> R)
    (hfM : forall i β, Rabs (f i β) * pow r (mdeg β) ≤ M)
    (ψ : Fin m -> nat -> (Fin n' -> nat) -> R)
    (hψ : forall i k β, Rabs (ψ i k β) * pow r (mdeg β) ≤ M).

  Lemma ck_hi_data_bound (x : ck_hi_ix n' q) (β : Fin n' -> nat)
    : Rabs (ck_hi_data ψ x β) * pow (mps_rad r Q) (mdeg β) ≤ mps_bd r M Q.
  Proof.
    destruct x as [i [α' [k h]]].
    exact (mps_dmulti_bound r M hr hM (ψ i k) (hψ i k) Q α'
             (leq_trans (leq_trans (leq_add_r (mdeg α') k) h) (hQ i)) β).
  Qed.

  (** The hypotheses of [cauchy_kowalevski_higher_system] at the radius [ρ_Q] and the
      constant [M_Q], for the right sides [f_i] and the data [ck_hi_data ψ]. *)
  Theorem ck_hi_data_hyps
    : (0 < mps_bd r M Q) * (0 < mps_rad r Q)
      * (forall i β, Rabs (f i β) * pow (mps_rad r Q) (mdeg β) ≤ mps_bd r M Q)
      * (forall (x : ck_hi_ix n' q) β,
           Rabs (ck_hi_data ψ x β) * pow (mps_rad r Q) (mdeg β) ≤ mps_bd r M Q).
  Proof.
    refine (mps_bd_pos r M hr hM Q, mps_rad_pos r hr Q, _, ck_hi_data_bound).
    intros i β.
    refine (Rle_trans _ _ _ _ (Rle_trans _ _ _ (hfM i β)
                                 (mps_bd_le r M hr hM (leq_zero_l Q)))).
    apply Rmult_le_compat_l; [exact (Rabs_pos _) |].
    exact (pow_incr _ _ _ (Rlt_le_incl _ _ (mps_rad_pos r hr Q))
             (mps_rad_le r hr (leq_zero_l Q))).
  Qed.

End Data.
