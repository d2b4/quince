(** Powers of power series in several variables, the formal part of
    substitution. With the product [mconv] of [MultiCauchyProduct.v],
    [a^k] is [a · a^(k-1)] from the unit family [mone] ([mps_pow]), and
    for families [g_1, …, g_N] in [n] variables and [β : Fin N -> nat],
    [g^β = g_1^(β_1) ⋯ g_N^(β_N)] ([mps_mpower]).

    Three facts about the coefficients, each first for one product:
    - order: if [a] vanishes below degree [p] and [b] below [q], then
      [a · b] vanishes below [p + q] ([mconv_low]); so a power [g^β] of
      families without constant term vanishes below degree [|β|]
      ([mps_mpower_low]);
    - locality: [(a · b)_γ] reads [a] and [b] only at indices [δ ≤ γ],
      coordinatewise ([mconv_local]); so does [(g^β)_γ]
      ([mps_mpower_local]);
    - majorants, at the indices [δ ≤ γ] only: [|(g^β)_γ| ≤ (G^β)_γ] when
      [|(g_i)_δ| ≤ (G_i)_δ] for every [i] and every [δ ≤ γ]
      ([mps_mpower_le]).

    Original, written in docs/hints/05-analysis.md, Power series (d),
    form G3 and route step 4; T. Gantumur, MATH 580 Lecture Notes 2:
    The Cauchy-Kovalevskaya theorem (2011), pp. 5 and 7, substitutes one
    series in another without a statement.

    Contents:
    1. Indices below an index
    2. One product
    3. Powers

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Sum.
From Quince.Combinatorics Require Import NatNormalize.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Analysis Require Import MultiIndex MultiCauchyProduct.
Local Open Scope hierarchy_scope.

(** * 1. Indices below an index *)

(** [δ ≤ γ] coordinatewise. *)
Definition mle {n : nat} (δ γ : Fin n -> nat) : Type := forall i, (δ i <= γ i)%nat.

Example mle_zero_one : mle (fun _ : Fin 2 => 0%nat) (fun _ => 1%nat)
  := fun _ => leq_zero_l 1.

Lemma mle_refl {n : nat} (γ : Fin n -> nat) : mle γ γ.
Proof. intros i. exact (leq_refl _). Qed.

Lemma mle_trans {n : nat} (ε δ γ : Fin n -> nat) (h1 : mle ε δ) (h2 : mle δ γ) : mle ε γ.
Proof. intros i. exact (leq_trans (h1 i) (h2 i)). Qed.

Lemma mle_snoc {n : nat} (δ : Fin n -> nat) (γ : Fin (S n) -> nat) (j : nat)
  (h : mle δ (fun i => γ (inl i))) (hj : (j <= γ (inr tt))%nat)
  : mle (fin_snoc δ j) γ.
Proof. intros [i | []]; [exact (h i) | exact hj]. Qed.

(** * 2. One product *)

(** [(a · b)_γ] is zero when every pair of degrees adding up to [|γ|]
    has a zero product. *)
Lemma mconv_zero `{ua : Univalence}
  (n : nat) : forall (a b : (Fin n -> nat) -> R) (γ : Fin n -> nat),
  (forall δ ε, (mdeg δ + mdeg ε)%nat = mdeg γ -> a δ * b ε = 0) -> mconv n a b γ = 0.
Proof.
  induction n as [| n IH]; intros a b γ h.
  - exact (h γ γ idpath).
  - change (sum_f_R0 (fun j => mconv n (fun α => a (fin_snoc α j))
                                 (fun β => b (fin_snoc β (γ (inr tt) - j)%nat))
                                 (fun i => γ (inl i))) (γ (inr tt)) = 0).
    transitivity (sum_f_R0 (fun _ => 0) (γ (inr tt))).
    + apply sum_eq; intros j hj. apply IH; intros δ ε e.
      apply h. change ((mdeg δ + j + (mdeg ε + (γ (inr tt) - j)))%nat
                       = (mdeg (fun i => γ (inl i)) + γ (inr tt))%nat).
      rewrite <- e, <- (nat_add_sub_l_cancel hj), nat_add_sub_cancel_r. nat_norm.
    + rewrite sum_cte. cring_paths.
Qed.

(** Order: a product vanishes below the sum of the orders. *)
Lemma mconv_low `{ua : Univalence} (n : nat) (a b : (Fin n -> nat) -> R) (p q : nat)
  (ha : forall δ, (mdeg δ < p)%nat -> a δ = 0) (hb : forall ε, (mdeg ε < q)%nat -> b ε = 0)
  (γ : Fin n -> nat) (hγ : (mdeg γ < p + q)%nat)
  : mconv n a b γ = 0.
Proof.
  apply mconv_zero; intros δ ε e.
  destruct (dec (mdeg δ < p)%nat) as [l | nl].
  - rewrite (ha δ l). cring_paths.
  - destruct (dec (mdeg ε < q)%nat) as [l2 | nl2].
    + rewrite (hb ε l2). cring_paths.
    + pose proof (nat_add_monotone (fst geq_iff_not_lt nl) (fst geq_iff_not_lt nl2)) as K.
      rewrite e in K. destruct (lt_irrefl _ (leq_trans hγ K)).
Qed.

(** Locality: [(a · b)_γ] reads [a] and [b] at indices [δ ≤ γ] only. *)
Lemma mconv_local (n : nat) : forall (a a' b b' : (Fin n -> nat) -> R) (γ : Fin n -> nat),
  (forall δ, mle δ γ -> a δ = a' δ) -> (forall δ, mle δ γ -> b δ = b' δ)
  -> mconv n a b γ = mconv n a' b' γ.
Proof.
  induction n as [| n IH]; intros a a' b b' γ ha hb.
  - change (a γ * b γ = a' γ * b' γ).
    rewrite (ha γ (mle_refl γ)), (hb γ (mle_refl γ)). reflexivity.
  - apply sum_eq; intros j hj. apply IH; intros δ hδ.
    + apply ha. exact (mle_snoc δ γ _ hδ hj).
    + apply hb. exact (mle_snoc δ γ _ hδ (leq_sub_l _ _)).
Qed.

(** Majorants at the indices below [γ]. *)
Lemma mconv_le_local `{ua : Univalence}
  (n : nat) : forall (a A b B : (Fin n -> nat) -> R) (γ : Fin n -> nat),
  (forall δ, mle δ γ -> 0 ≤ a δ) -> (forall δ, mle δ γ -> a δ ≤ A δ)
  -> (forall δ, mle δ γ -> 0 ≤ b δ) -> (forall δ, mle δ γ -> b δ ≤ B δ)
  -> mconv n a b γ ≤ mconv n A B γ.
Proof.
  induction n as [| n IH]; intros a A b B γ ha0 ha hb0 hb.
  - change (a γ * b γ ≤ A γ * B γ). pose proof (mle_refl γ) as r.
    refine (Rle_trans _ (A γ * b γ) _ _ _).
    + apply Rmult_le_compat_r; [exact (hb0 γ r) | exact (ha γ r)].
    + apply Rmult_le_compat_l; [exact (Rle_trans _ _ _ (ha0 γ r) (ha γ r)) | exact (hb γ r)].
  - apply sum_Rle; intros j hj. apply IH; intros δ hδ;
      pose proof (mle_snoc δ γ _ hδ hj) as L1;
      pose proof (mle_snoc δ γ _ hδ (leq_sub_l (γ (inr tt)) j)) as L2.
    + exact (ha0 _ L1).
    + exact (ha _ L1).
    + exact (hb0 _ L2).
    + exact (hb _ L2).
Qed.

Lemma mconv_abs_le_local `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (a A b B : (Fin n -> nat) -> R) (γ : Fin n -> nat)
  (ha : forall δ, mle δ γ -> Rabs (a δ) ≤ A δ) (hb : forall δ, mle δ γ -> Rabs (b δ) ≤ B δ)
  : Rabs (mconv n a b γ) ≤ mconv n A B γ.
Proof.
  refine (Rle_trans _ _ _ (mconv_abs_le n a b γ) _).
  apply mconv_le_local; intros δ hδ; [apply Rabs_pos | exact (ha δ hδ)
                                    | apply Rabs_pos | exact (hb δ hδ)].
Qed.

(** * 3. Powers *)

(** The unit family: the constant series [1]. *)
Definition mone {n : nat} (α : Fin n -> nat) : R := if dec (mdeg α = 0%nat) then 1 else 0.

Example mone_zero : mone (fun _ : Fin 2 => 0%nat) = 1 := idpath.

Example mone_one : mone (fun _ : Fin 2 => 1%nat) = 0 := idpath.

Lemma mone_abs `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (α : Fin n -> nat) : Rabs (mone α) ≤ mone α.
Proof.
  unfold mone. destruct (dec (mdeg α = 0%nat)).
  - rewrite Rabs_R1. exact (Rle_refl _).
  - rewrite Rabs_R0. exact (Rle_refl _).
Qed.

(** [a^k], by [a^(k+1) = a · a^k]. *)
Fixpoint mps_pow {n : nat} (a : (Fin n -> nat) -> R) (k : nat) : (Fin n -> nat) -> R
  := match k with
     | O => mone
     | S k => mconv n a (mps_pow a k)
     end.

Example mps_pow_one {n : nat} (a : (Fin n -> nat) -> R)
  : mps_pow a 1 = mconv n a mone := idpath.

(** [g^β = g_1^(β_1) ⋯ g_N^(β_N)], by recursion on [N]. *)
Fixpoint mps_mpower (N : nat) {n : nat}
  : (Fin N -> (Fin n -> nat) -> R) -> (Fin N -> nat) -> (Fin n -> nat) -> R
  := match N with
     | O => fun _ _ => mone
     | S N => fun g β => mconv n (mps_mpower N (fun i => g (inl i)) (fun i => β (inl i)))
                                 (mps_pow (g (inr tt)) (β (inr tt)))
     end.

Example mps_mpower_one {n : nat} (g : Fin 1 -> (Fin n -> nat) -> R) (k : nat)
  : mps_mpower 1 g (fin_snoc (fun i : Fin 0 => Empty_rec i) k)
    = mconv n mone (mps_pow (g (inr tt)) k)
  := idpath.

(** Order: without constant terms, [g^β] vanishes below degree [|β|]. *)
Lemma mps_pow_low `{ua : Univalence} {n : nat} (a : (Fin n -> nat) -> R)
  (ha : forall δ, (mdeg δ < 1)%nat -> a δ = 0) (k : nat)
  : forall γ, (mdeg γ < k)%nat -> mps_pow a k γ = 0.
Proof.
  induction k as [| k IH]; intros γ hγ.
  - destruct (not_lt_zero_r _ hγ).
  - exact (mconv_low n a (mps_pow a k) 1 k ha IH γ hγ).
Qed.

Lemma mps_mpower_low `{ua : Univalence} (N : nat) {n : nat}
  : forall (g : Fin N -> (Fin n -> nat) -> R),
    (forall i δ, (mdeg δ < 1)%nat -> g i δ = 0)
    -> forall β γ, (mdeg γ < mdeg β)%nat -> mps_mpower N g β γ = 0.
Proof.
  induction N as [| N IH]; intros g hg β γ hγ.
  - destruct (not_lt_zero_r _ hγ).
  - exact (mconv_low n _ _ _ _ (IH (fun i => g (inl i)) (fun i => hg (inl i)) _)
             (mps_pow_low _ (hg (inr tt)) _) γ hγ).
Qed.

(** Locality: [(g^β)_γ] reads each [g_i] at indices [δ ≤ γ] only. *)
Lemma mps_pow_local {n : nat} (a a' : (Fin n -> nat) -> R) (γ : Fin n -> nat)
  (h : forall δ, mle δ γ -> a δ = a' δ) (k : nat)
  : forall δ, mle δ γ -> mps_pow a k δ = mps_pow a' k δ.
Proof.
  induction k as [| k IH]; intros δ hδ.
  - reflexivity.
  - apply mconv_local; intros ε hε.
    + exact (h ε (mle_trans _ _ _ hε hδ)).
    + exact (IH ε (mle_trans _ _ _ hε hδ)).
Qed.

Lemma mps_mpower_local (N : nat) {n : nat} (γ : Fin n -> nat)
  : forall (g g' : Fin N -> (Fin n -> nat) -> R),
    (forall i δ, mle δ γ -> g i δ = g' i δ)
    -> forall β δ, mle δ γ -> mps_mpower N g β δ = mps_mpower N g' β δ.
Proof.
  induction N as [| N IH]; intros g g' h β δ hδ.
  - reflexivity.
  - apply mconv_local; intros ε hε.
    + exact (IH _ _ (fun i => h (inl i)) _ ε (mle_trans _ _ _ hε hδ)).
    + exact (mps_pow_local _ _ γ (h (inr tt)) _ ε (mle_trans _ _ _ hε hδ)).
Qed.

(** Majorants at the indices below [γ]. *)
Lemma mps_pow_le `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (a A : (Fin n -> nat) -> R) (γ : Fin n -> nat)
  (h : forall δ, mle δ γ -> Rabs (a δ) ≤ A δ) (k : nat)
  : forall δ, mle δ γ -> Rabs (mps_pow a k δ) ≤ mps_pow A k δ.
Proof.
  induction k as [| k IH]; intros δ hδ.
  - apply mone_abs.
  - apply mconv_abs_le_local; intros ε hε.
    + exact (h ε (mle_trans _ _ _ hε hδ)).
    + exact (IH ε (mle_trans _ _ _ hε hδ)).
Qed.

Lemma mps_mpower_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (N : nat) {n : nat} (γ : Fin n -> nat)
  : forall (g G : Fin N -> (Fin n -> nat) -> R),
    (forall i δ, mle δ γ -> Rabs (g i δ) ≤ G i δ)
    -> forall β δ, mle δ γ -> Rabs (mps_mpower N g β δ) ≤ mps_mpower N G β δ.
Proof.
  induction N as [| N IH]; intros g G h β δ hδ.
  - apply mone_abs.
  - apply mconv_abs_le_local; intros ε hε.
    + exact (IH _ _ (fun i => h (inl i)) _ ε (mle_trans _ _ _ hε hδ)).
    + exact (mps_pow_le _ _ γ (h (inr tt)) _ ε (mle_trans _ _ _ hε hδ)).
Qed.
