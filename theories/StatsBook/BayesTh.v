(** Bayes' theorem. P(A_i|B) = P(B|A_i) P(A_i) / sum_j P(B|A_j) P(A_j),
    from conditional probability and the law of total probability; the
    likelihoods and priors are lists paired by the kernel's [list_map2].
    StatProofBook P4 (bayes-th).

    Source: StatProofBook P4 (bayes-th), "Bayes' theorem", Joram Soch, 2019-09-27,
    https://statproofbook.github.io/P/bayes-th.
    Layer: StatsBook.
    Dependencies: Combinatorics/ListSum, ListSumMap, ListMap2; Reals/Axioms,
    Ring, Order.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring OrderedRing.
From Quince.Combinatorics Require Import ListSum ListSumMap ListMap2.
From Quince.Reals Require Import Axioms Ring Order.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Instance issemiring_R : IsSemiRing R := issemiring_isring.

(** The joint probabilities P(B|A_j) P(A_j); unequal lengths truncate. *)
Definition joints (likelihoods priors : list R) : list R
  := list_map2 mult (fun _ => nil) (fun _ => nil) likelihoods priors.

(** The evidence P(B) = sum_j P(B|A_j) P(A_j). *)
Definition evidence (likelihoods priors : list R) : R := list_sum (joints likelihoods priors).

Example joints_single (l p : R) : joints (l :: nil) (p :: nil) = (l * p) :: nil := idpath.
Example evidence_single (l p : R) : evidence (l :: nil) (p :: nil) = l * p + 0 := idpath.

(** The posterior P(A_i|B), the i-th joint probability over the
    evidence, is the i-th likelihood times the i-th prior over the
    evidence. *)
Theorem bayes_theorem (likelihoods priors : list R) (i : nat)
  (Hl : (i < length likelihoods)%nat) (Hp : (i < length priors)%nat)
  (Hj : (i < length (joints likelihoods priors))%nat)
  (Hlen : length likelihoods = length priors)
  : 0 < evidence likelihoods priors
    -> nth' (joints likelihoods priors) i Hj / evidence likelihoods priors
       = nth' likelihoods i Hl * nth' priors i Hp / evidence likelihoods priors.
Proof.
  intros _.
  exact (ap (fun w => w / evidence likelihoods priors)
            (nth'_list_map2 mult likelihoods priors i _ _ Hl Hp Hj Hlen)^).
Qed.

(** The posteriors sum to one. *)
Theorem posterior_normalizes (likelihoods priors : list R)
  : 0 < evidence likelihoods priors
    -> list_sum (list_map2 (fun l p => l * p / evidence likelihoods priors)
                   (fun _ => nil) (fun _ => nil) likelihoods priors) = 1.
Proof.
  intro Hev.
  refine (ap list_sum (list_map2_map mult (fun w => w / evidence likelihoods priors) _ _) @ _).
  refine (list_sum_map_mult_r (/ evidence likelihoods priors) idmap _ @ _).
  rewrite (list_map_id idmap _ (fun _ _ => idpath)).
  unfold evidence, joints in *. field_lra.
Qed.
