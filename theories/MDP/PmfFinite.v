(** A finitely supported mass function as a finite probability space on
    the positions of its outcome list. The positions of a list of length
    [n] are [Fin n]; the mass at a position is the weight there, and the
    outcome map sends a position to the outcome there. The expectation of
    [f] under the mass function is the finite-space expectation of [f]
    composed with the outcome map, and the mass of an event is its
    finite-space probability.

    Re-proved from FormalML CertRL/pmf_prob ([pmf_PMF_fun],
    [pmf_infinite_sum_finite], [pmf_PMF]; the module names no author;
    IBM's FormalML project).
    Changes: the finite space on the positions of the list rather than a
    mass function on a countable type with decidable equality, so no
    duplicate outcomes are merged and no infinite sum is formed.

    Contents:
    1. Positions of a list
    2. The finite probability space of a mass function

    Layer: MDP.
    Dependencies: Pmf, PmfExpectation; Probability FiniteSpace,
    Expectation; Combinatorics ListSum, FiniteSum; Reals Axioms, Ring;
    Hierarchy Operations, Notations, Orders, Ring, OrderedRing; HoTT
    Basics, Types, Spaces.List, Spaces.Finite.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Spaces.List.Core Spaces.List.Theory
  Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Reals Require Import Axioms Ring.
From Quince.Probability Require Import FiniteSpace Expectation.
From Quince.MDP Require Import Pmf PmfExpectation.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Instance issemiring_R : IsSemiRing R := issemiring_isring.

(** * 1. Positions of a list *)

Fixpoint list_at {X : Type} (l : list X) : Fin (length l) -> X
  := match l with
     | nil => fun k => Empty_rec k
     | x :: l' => fun k => match k with
                           | inl k' => list_at l' k'
                           | inr _ => x
                           end
     end.

Example list_at_last : list_at (3%nat :: 5%nat :: nil) (inr tt) = 3%nat := idpath.

Example list_at_first : list_at (3%nat :: 5%nat :: nil) (inl (inr tt)) = 5%nat := idpath.

Lemma sum_fin_list_at {X : Type} (h : X -> R) (l : list X)
  : sum_fin (length l) (fun k => h (list_at l k)) = list_sum (list_map h l).
Proof.
  induction l as [| x l IH]; [reflexivity |].
  change (sum_fin (length l) (fun k => h (list_at l k)) + h x = h x + list_sum (list_map h l)).
  rewrite IH. exact (Rplus_comm _ _).
Qed.

Lemma for_all_list_at {X : Type} (P : X -> Type) (l : list X) (hl : for_all P l)
  : forall k, P (list_at l k).
Proof.
  induction l as [| x l IH]; [intros [] |].
  destruct hl as [hx hl]. intros [k | []]; [exact (IH hl k) | exact hx].
Qed.

(** * 2. The finite probability space of a mass function *)

Section FiniteSpace.

  Context {A : Type} (p : Pmf A).

  Definition pmf_position : Type := Fin (length (pmf_outcomes p)).

  Definition pmf_at (k : pmf_position) : R * A := list_at (pmf_outcomes p) k.

  Lemma pmf_mass_sum : fsum (fun k : pmf_position => fst (pmf_at k)) = 1.
  Proof.
    refine (fsum_fin _ _ @ _). exact (sum_fin_list_at fst _ @ pmf_sum p).
  Qed.

  Definition pmf_fin_space : FinProbSpace
    := Build_FinProbSpace pmf_position _ (fun k => fst (pmf_at k))
         (for_all_list_at _ _ (pmf_nonneg p)) pmf_mass_sum.

  Definition pmf_fin_outcome (k : fp_outcome pmf_fin_space) : A := snd (pmf_at k).

  Theorem expect_pmf_fin_space (f : A -> R)
    : expect pmf_fin_space (fun k => f (pmf_fin_outcome k)) = pmf_expect p f.
  Proof.
    refine (fsum_fin _ _ @ _).
    exact (sum_fin_list_at (fun y => f (snd y) * fst y) _).
  Qed.

  Corollary prob_pmf_fin_space (b : A -> Bool)
    : prob pmf_fin_space (fun k => b (pmf_fin_outcome k))
      = pmf_expect p (fun a => if b a then 1 else 0).
  Proof.
    refine ((expect_indicator pmf_fin_space _)^ @ _).
    exact (expect_pmf_fin_space (fun a => if b a then 1 else 0)).
  Qed.

End FiniteSpace.

Example pmf_fin_space_ret_mass (a : nat)
  : fp_mass (pmf_fin_space (pmf_ret a)) (inr tt) = 1
  := idpath.
