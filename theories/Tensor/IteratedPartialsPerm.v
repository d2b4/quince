(** Iterated partials on an open set are unchanged by any permutation
    of the letters of their word. Tensor/IteratedPartialsOpen exchanges
    two adjacent letters ([partials_swap_on]); a permutation in the
    sense of Combinatorics/Permutation is built from such exchanges, so
    induction on it, with the prefix before the exchanged letters free,
    gives the same partial at each point of [U] for two words that are
    permutations of each other ([partials_perm_on]). Lebl permutes the
    positions of a word [ℓ₁, ..., ℓ_k] by a permutation [σ] of
    [{1, ..., k}]: with the word the list [fin_list k ℓ] of a family
    [ℓ : Fin k → Fin n], reindexing by an equivalence [σ] of [Fin k] is
    such a permutation (Combinatorics/PermutationFin), which gives
    Lebl's exercise ([partials_permute_on]). Over the whole space these
    are Tensor/IteratedPartials' hypotheses ([partials_perm],
    [partials_permute]). Example: the exchange of the two positions of
    a word of length 2 is [partials_swap_on] at the empty prefix.

    Original; Lebl, *Basic Analysis II*, version 6.3, Exercise 8.6.3
    (page 62), for the statement. Lebl's [f] is [Cᵏ] on [U] and defined
    on [U] only; here [f] is total and [P] is a family of its iterated
    partials up to order [K ≥ k] on [U] with continuous partials there,
    which Differential/CkOn's [IsCkOn] asks to exist. Lebl's word
    [ℓ₁, ..., ℓ_k], whose partial takes [∂x_{ℓ₁}] first, is the list
    [fin_list k ℓ = ℓ (k - 1) :: ... :: ℓ 0], read from its last letter,
    with Lebl's [ℓ_{i+1}] at [ℓ i].

    Contents:
    1. Permutations of a word
    2. Lebl's permutation of positions
    3. Over the whole space
    4. Example

    Layer: Tensor.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength ListPairs FinSets.
From Quince.Combinatorics Require Import Permutation PermutationFin.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Analysis Require Import OpenVec.
From Quince.Tensor Require Import IteratedPartials IteratedPartialsOpen.

Local Open Scope list_scope.

Section Permute.

  (** * 1. Permutations of a word *)

  (** After any prefix [u], the letters may be permuted. *)
  Theorem partials_perm_app_on `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (K : nat) (f : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R)
    (hP : IsIteratedPartialsOn U K f P) (hc : PartialsContinuousOn U K P)
    {l l' : list (Fin n)} (p : Permutation l l')
    : forall u, (length (u ++ l) <= K)%nat -> forall y, U y -> P (u ++ l) y = P (u ++ l') y.
  Proof.
    induction p as [| x l l' p IH | x x' l | l l' l'' p IHp q IHq]; intros u hl y v.
    - reflexivity.
    - pose proof (app_assoc u (x :: nil) l) as e. pose proof (app_assoc u (x :: nil) l') as e'.
      cbn in e, e'. rewrite e, e'. rewrite e in hl. exact (IH _ hl y v).
    - exact (partials_swap_on U oU K f P hP hc u x' x l hl y v).
    - refine (IHp u hl y v @ IHq u _ y v).
      refine (transport (fun m => (m <= K)%nat) _ hl).
      rewrite !length_app. exact (ap _ (perm_length p)).
  Qed.

  (** Two words that are permutations of each other have the same
      partial at each point of [U]. *)
  Corollary partials_perm_on `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (K : nat) (f : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R)
    (hP : IsIteratedPartialsOn U K f P) (hc : PartialsContinuousOn U K P)
    {l l' : list (Fin n)} (p : Permutation l l') (hl : (length l <= K)%nat)
    (y : fvec n) (v : U y)
    : P l y = P l' y.
  Proof. exact (partials_perm_app_on U oU K f P hP hc p nil hl y v). Qed.

  (** * 2. Lebl's permutation of positions *)

  (** Lebl's Exercise 8.6.3: permuting the positions of a word of
      length [k ≤ K] by [σ] leaves its partial at a point of [U]
      unchanged. *)
  Theorem partials_permute_on `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (K : nat) (f : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R)
    (hP : IsIteratedPartialsOn U K f P) (hc : PartialsContinuousOn U K P)
    (k : nat) (hk : (k <= K)%nat) (ℓ : Fin k -> Fin n) (σ : Fin k <~> Fin k)
    (y : fvec n) (v : U y)
    : P (fin_list k ℓ) y = P (fin_list k (fun i => ℓ (σ i))) y.
  Proof.
    refine (partials_perm_on U oU K f P hP hc (perm_fin_list_equiv k σ ℓ) _ y v).
    exact (transport (fun m => (m <= K)%nat) (length_fin_list k ℓ)^ hk).
  Qed.

  (** * 3. Over the whole space *)

  Corollary partials_perm `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {n : nat} (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
    (hc : PartialsContinuous K P)
    {l l' : list (Fin n)} (p : Permutation l l') (hl : (length l <= K)%nat) (y : fvec n)
    : P l y = P l' y.
  Proof.
    exact (partials_perm_on _ isopenvec_full K f P (isiteratedpartials_on_full K f P hP)
             (partialscontinuous_on_full K P hc) p hl y tt).
  Qed.

  Corollary partials_permute `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {n : nat} (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
    (hc : PartialsContinuous K P)
    (k : nat) (hk : (k <= K)%nat) (ℓ : Fin k -> Fin n) (σ : Fin k <~> Fin k) (y : fvec n)
    : P (fin_list k ℓ) y = P (fin_list k (fun i => ℓ (σ i))) y.
  Proof.
    exact (partials_permute_on _ isopenvec_full K f P (isiteratedpartials_on_full K f P hP)
             (partialscontinuous_on_full K P hc) k hk ℓ σ y tt).
  Qed.

  (** * 4. Example *)

  (** Exchanging the two positions of a word of length 2. *)
  Example partials_permute_two `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (f : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R)
    (hP : IsIteratedPartialsOn U 2 f P) (hc : PartialsContinuousOn U 2 P)
    (i j : Fin n) (y : fvec n) (v : U y)
    : P (i :: j :: nil) y = P (j :: i :: nil) y.
  Proof.
    exact (partials_permute_on U oU 2 f P hP hc 2 (leq_refl 2)
             (fun a => match a with inl _ => j | inr _ => i end)
             (fin_transpose_last_two 0) y v).
  Qed.

End Permute.
