(** Probability mass function of the discrete uniform distribution:
    P(X = k) = 1 / (n + 1) on {0, ..., n}, non-negative and summing to
    one; with the mean n / 2 of the shared library.
    StatProofBook P140 (duni-pmf), whose theorem is that a variable
    X ~ U(a, b), equally likely on each integer of {a, ..., b}, has
    mass function 1 / (b - a + 1). This file models no variable: the
    formula, with a = 0 and b = n, is the definition [duni_pmf], and
    what is proved, which P140 does not state, is that it is a
    probability mass function.

    Source: StatProofBook P140 (duni-pmf), "Probability mass function of the discrete uniform distribution", Joram Soch, 2020-07-28,
    https://statproofbook.github.io/P/duni-pmf.
    Layer: StatsBook.
    Provenance: StatProofBook; module P140 (duni-pmf); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 15 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a fact about the stated theorem's formula);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Hierarchy Require Import RangeSum.
From Quince.Reals Require Import Axioms Order Inequalities Sum.
From Quince.StatsBook Require Import StatsLibPMF.
Local Open Scope hierarchy_scope.

(** The mass function: every outcome in {0, ..., n} has mass 1 / (n + 1). *)
Definition duni_pmf `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (_ : nat) : R := 1 / INR (S n).

Example duni_pmf_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
  (n k : nat) : duni_pmf n k = 1 / INR (S n) := idpath.

Lemma duni_pmf_sum_1 `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) : sum_f_R0 (duni_pmf n) n = 1.
Proof.
  pose proof (INR_S_pos n) as Hn. unfold duni_pmf. rewrite (sum_cte (1 / INR (S n)) n).
  cfield_lra.
Qed.

Lemma duni_pmf_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (n k : nat) : 0 ≤ duni_pmf n k.
Proof. unfold duni_pmf. left. exact (Rdiv_pos _ _ Rlt_0_1 (INR_S_pos n)). Qed.

Theorem duni_pmf_valid `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  : ((forall k, 0 ≤ duni_pmf n k) * (sum_f_R0 (duni_pmf n) n = 1))%type.
Proof. exact (duni_pmf_nonneg n, duni_pmf_sum_1 n). Qed.

(** The sum of the first naturals, 0 + 1 + ... + k = k (k + 1) / 2. *)
Lemma sum_f_R0_INR `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) : sum_f_R0 (fun i => INR i) k = INR k * (INR k + 1) / 2.
Proof.
  pose proof Rlt_0_2 as H2.
  induction k as [| k IH]; [change (0 + 0 = 0 * (0 + 1) / 2); cfield_lra |].
  rewrite (tech5 (fun i => INR i) k), IH. change (INR (S k)) with (1 + INR k). cfield_lra.
Qed.

(** The mean of the discrete uniform distribution is n / 2. *)
Lemma duni_mean `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) : E_disc (duni_pmf n) n (fun i => INR i) = INR n / 2.
Proof.
  pose proof (INR_S_pos n) as Hn. pose proof Rlt_0_2 as H2. unfold E_disc, duni_pmf.
  refine (sum_eq _ (fun i => (1 / INR (S n) * INR i)%hierarchy) n (fun i _ => _) @ _); [cring_paths |].
  rewrite sum_f_R0_scal, sum_f_R0_INR. change (INR (S n)) with (1 + INR n). cfield_lra.
Qed.
