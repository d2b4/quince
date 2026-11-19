(** Iterated partial derivatives on an open subset of [Rⁿ], and their
    symmetry: Tensor/IteratedPartials restated on an open set [U]. A
    set is open when each of its points is the centre of a ball
    [dot k k < r] inside it (Analysis/OpenVec's [IsOpenVec],
    the Euclidean open sets by Topology/EuclideanCompact). Maps stay
    total on [Rⁿ], and the iterated partials and their continuity are
    asked only at points of [U]. Maps equal on a ball around [y] have
    the same partials at [y] (Analysis/PartialIncrement's
    [rpartial_local]), so the iterated partials on [U] are fixed by the
    map's values on [U]. Exchanging two adjacent letters of a word of
    length at most [K] does not change its partial at a point of [U]:
    at the front this is Schwarz's theorem on a ball inside [U]
    (Analysis/SecondPartials), and a prefix takes partials of two maps
    equal on that ball. So the array of partials of order [k] at a
    point of [U] is fixed by the transposition of any two adjacent
    indices. Over the whole space these are Tensor/IteratedPartials'
    hypotheses, so section 5 gets row (b)'s whole-space theorems
    ([partials_swap], [partials_array_at_symmetric],
    [partials_array_symmetric]) from the ones on [U]. Examples: the two
    predicates unfold to their statements.

    Original; Lebl, *Basic Analysis II*, version 6.3, Definition 8.6.1,
    Proposition 8.6.2 and Exercise 8.6.3 (pages 60 to 62), for the
    statements. Exercise 8.6.3 permutes the letters of a word by any
    permutation; this file proves it only for the exchange of two
    adjacent letters; Tensor/IteratedPartialsPerm composes such
    exchanges into an arbitrary permutation. Lebl's [f] is defined on
    [U] only.

    Contents:
    1. Iterated partials on an open set
    2. The partials on [U] are fixed by the map on [U]
    3. Exchanging two adjacent letters
    4. The array of partials of order [k]
    5. Over the whole space

    Layer: Tensor.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory FinSets Operations
  Notations Orders.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives FrechetDerivative OpenVec
  PartialIncrement SecondPartials.
From Quince.Tensor Require Import Shape TensorArray IteratedPartials.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Iterated partials on an open set *)

(** [P] is the family of iterated partials of [f] on [U] up to order [K]. *)
Definition IsIteratedPartialsOn `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (f : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R) : Type
  := (forall y, U y -> P nil y = f y)
     * (forall w, (length w < K)%nat -> forall y, U y -> forall i,
          rpartial (P w) y i (P (i :: w) y)).

(** The partials [i ↦ P (i :: w)] of order at most [K] are continuous
    at the points of [U]. *)
Definition PartialsContinuousOn {n : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (P : list (Fin n) -> fvec (R := R) n -> R) : Type
  := forall w, (length w < K)%nat -> forall y, U y
     -> continuous_at_vec (fun z i => P (i :: w) z) y.

Example isiteratedpartialson_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (f : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R)
  : IsIteratedPartialsOn U K f P
    = ((forall y, U y -> P nil y = f y)
       * (forall w, (length w < K)%nat -> forall y, U y -> forall i,
            derivable_pt_lim (fun t => P w (y + scalar t (fbasis n i))) 0 (P (i :: w) y)))
  := idpath.

Example partialscontinuouson_at {n : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (P : list (Fin n) -> fvec (R := R) n -> R)
  : PartialsContinuousOn U K P
    = forall w, (length w < K)%nat -> forall y, U y
      -> continuous_at_vec (fun z i => P (i :: w) z) y
  := idpath.

(** Over the whole space these are Tensor/IteratedPartials' hypotheses. *)
Lemma isiteratedpartials_on_full `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (K : nat) (f : fvec (R := R) n -> R)
  (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
  : IsIteratedPartialsOn (fun _ => Build_HProp Unit) K f P.
Proof. exact (fun y _ => fst hP y, fun w hw y _ i => snd hP w hw y i). Qed.

Lemma partialscontinuous_on_full {n : nat} (K : nat) (P : list (Fin n) -> fvec (R := R) n -> R)
  (hc : PartialsContinuous K P) : PartialsContinuousOn (fun _ => Build_HProp Unit) K P.
Proof. exact (fun w hw y _ => hc w hw y). Qed.

(** * 2. The partials on [U] are fixed by the map on [U] *)

Lemma iterated_partials_on_unique `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (K : nat) (f g : fvec (R := R) n -> R) (P Q : list (Fin n) -> fvec (R := R) n -> R)
  (hfg : forall y, U y -> f y = g y)
  (hP : IsIteratedPartialsOn U K f P) (hQ : IsIteratedPartialsOn U K g Q)
  : forall w, (length w <= K)%nat -> forall y, U y -> P w y = Q w y.
Proof.
  intro w; induction w as [| i w IH]; intros hl y u.
  - exact (fst hP y u @ hfg y u @ (fst hQ y u)^).
  - refine (Trunc_rec _ (oU y u)). intros [r [pr hr]].
    assert (hloc : forall k, dot k k < r -> P w (y + k) = Q w (y + k))
      by (intros k hk; exact (IH (leq_succ_l hl) (y + k) (hr k hk))).
    exact (uniqueness_limite _ 0 _ _ (rpartial_local (P w) (Q w) y i _ r pr hloc
                                        (snd hP w hl y u i))
             (snd hQ w hl y u i)).
Qed.

(** * 3. Exchanging two adjacent letters *)

Section Swap.

  (** At the front: Schwarz's theorem on a ball inside [U]. *)
  Lemma partials_swap_front_on `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (K : nat) (f : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R)
    (hP : IsIteratedPartialsOn U K f P) (hc : PartialsContinuousOn U K P)
    (i j : Fin n) (w : list (Fin n)) (hl : (length (i :: j :: w) <= K)%nat)
    (y : fvec n) (u : U y)
    : P (i :: j :: w) y = P (j :: i :: w) y.
  Proof.
    refine (Trunc_rec _ (oU y u)). intros [r [pr hr]].
    exact (ap (fun A => A i j)
             (hessian_symmetric (P w) y (fun z j' => P (j' :: w) z)
                (fun z j' i' => P (i' :: j' :: w) z) r pr
                (fun k hk j' => snd hP w (leq_succ_l hl) (y + k) (hr k hk) j')
                (fun k hk i' j' => snd hP (j' :: w) hl (y + k) (hr k hk) i')
                (fun j' => hc (j' :: w) hl y u))).
  Qed.

  (** Lebl's Exercise 8.6.3, for adjacent transpositions. *)
  Theorem partials_swap_on `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (K : nat) (f : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R)
    (hP : IsIteratedPartialsOn U K f P) (hc : PartialsContinuousOn U K P)
    : forall u i j w, (length (u ++ i :: j :: w) <= K)%nat
      -> forall y, U y -> P (u ++ i :: j :: w) y = P (u ++ j :: i :: w) y.
  Proof.
    intro v; induction v as [| a v IH]; intros i j w hl y u.
    - exact (partials_swap_front_on U oU K f P hP hc i j w hl y u).
    - refine (Trunc_rec _ (oU y u)). intros [r [pr hr]].
      assert (hloc : forall k, dot k k < r
                               -> P (v ++ i :: j :: w) (y + k) = P (v ++ j :: i :: w) (y + k))
        by (intros k hk; exact (IH i j w (leq_succ_l hl) (y + k) (hr k hk))).
      pose proof (snd hP (v ++ i :: j :: w) hl y u a) as p1.
      pose proof (snd hP (v ++ j :: i :: w)
                    (transport (fun l => (S l <= K)%nat) (length_swap v i j w) hl) y u a) as p2.
      exact (uniqueness_limite _ 0 _ _ (rpartial_local _ _ y a _ r pr hloc p1) p2).
  Qed.

End Swap.

(** * 4. The array of partials of order [k] *)

Section Symmetric.

  (** The array of partials of order [p + 2 + k ≤ K] at a point of [U]
      is fixed by the transposition of its indices [p] and [p + 1]. *)
  Theorem partials_array_at_symmetric_on `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {n : nat} (U : fvec (R := R) n -> HProp)
    (oU : IsOpenVec U) (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartialsOn U K f P)
    (hc : PartialsContinuousOn U K P) (p k : nat) (hl : (p + S (S k) <= K)%nat)
    (y : fvec n) (u : U y)
    : array_transpose_at n n (shape_repeat k n) (shape_repeat p n) (partials_array_at P p k y)
      = partials_array_at P p k y.
  Proof.
    apply path_forall; intro x.
    unfold array_transpose_at, array_reindex, partials_array_at.
    rewrite equiv_idx_app_swap.
    destruct (equiv_idx_app (shape_repeat p n) (n :: n :: shape_repeat k n) x) as [b [i [j a]]].
    cbn.
    refine (partials_swap_on U oU K f P hP hc _ j i _ _ y u).
    refine (transport (fun l => (l <= K)%nat) (length_app _ _ @ _)^ hl).
    exact (ap011 (fun l l' => (l + S (S l'))%nat) (length_word_of_idx p b)
             (length_word_of_idx k a)).
  Qed.

  (** At the front; at [k = 0], Lebl's Proposition 8.6.2 in array form. *)
  Corollary partials_array_symmetric_on `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {n : nat} (U : fvec (R := R) n -> HProp)
    (oU : IsOpenVec U) (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartialsOn U K f P)
    (hc : PartialsContinuousOn U K P) (k : nat) (hl : (S (S k) <= K)%nat)
    (y : fvec n) (u : U y)
    : array_transpose_at n n (shape_repeat k n) nil (partials_array P (S (S k)) y)
      = partials_array P (S (S k)) y.
  Proof. exact (partials_array_at_symmetric_on U oU K f P hP hc 0 k hl y u). Qed.

End Symmetric.

(** * 5. Over the whole space *)

(** The theorems of row (b), over all of [Rⁿ]: the open set is the
    whole space, at which Tensor/IteratedPartials' hypotheses are the
    ones on [U]. *)
Section Full.

  Theorem partials_swap `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {n : nat} (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
    (hc : PartialsContinuous K P)
    : forall u i j w, (length (u ++ i :: j :: w) <= K)%nat
      -> forall y, P (u ++ i :: j :: w) y = P (u ++ j :: i :: w) y.
  Proof.
    intros u i j w hl y.
    exact (partials_swap_on _ isopenvec_full K f P (isiteratedpartials_on_full K f P hP)
             (partialscontinuous_on_full K P hc) u i j w hl y tt).
  Qed.

  (** The array of partials of order [p + 2 + k ≤ K] is fixed by the
      transposition of its indices [p] and [p + 1]. *)
  Theorem partials_array_at_symmetric `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {n : nat} (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
    (hc : PartialsContinuous K P) (p k : nat) (hl : (p + S (S k) <= K)%nat) (y : fvec n)
    : array_transpose_at n n (shape_repeat k n) (shape_repeat p n) (partials_array_at P p k y)
      = partials_array_at P p k y.
  Proof.
    exact (partials_array_at_symmetric_on _ isopenvec_full K f P
             (isiteratedpartials_on_full K f P hP) (partialscontinuous_on_full K P hc)
             p k hl y tt).
  Qed.

  (** At the front: the array of partials of order [k + 2 ≤ K] is fixed
      by transposing its first two indices. *)
  Corollary partials_array_symmetric `{lem : ExcludedMiddle} `{ua : Univalence}
      `{fe : Funext} {n : nat} (K : nat) (f : fvec (R := R) n -> R)
    (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
    (hc : PartialsContinuous K P) (k : nat) (hl : (S (S k) <= K)%nat) (y : fvec n)
    : array_transpose_at n n (shape_repeat k n) nil (partials_array P (S (S k)) y)
      = partials_array P (S (S k)) y.
  Proof. exact (partials_array_at_symmetric K f P hP hc 0 k hl y). Qed.

End Full.
