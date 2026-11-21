(** Discrete probability over {0, ..., n}: the expectation [E_disc] of a
    function under a probability mass function, the variance
    [Var_disc], and their laws (extensionality, additivity, scalars,
    linearity, constants, non-negativity of the expectation and of the
    variance). Unbundled: the definitions take the mass function and
    the bound; the lemmas take normalisation and non-negativity as
    hypotheses.

    Source: StatProofBook, definitions shared by the discrete
    distribution proofs in this directory (P96, P22, P301, P140, P97,
    P23, P302); no single page.
    Layer: StatsBook.
    Provenance: StatProofBook; module (shared library); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 115 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Order Inequalities Sum.
Local Open Scope hierarchy_scope.

(** * 1. Expectation and variance *)

(** The expectation of g(X) under a mass function on {0, ..., n}. *)
Definition E_disc (pmf : nat -> R) (n : nat) (g : nat -> R) : R
  := sum_f_R0 (fun i => g i * pmf i) n.

(** The variance of X: E[X^2] - E[X]^2. *)
Definition Var_disc (pmf : nat -> R) (n : nat) : R
  := E_disc pmf n (fun i => INR i * INR i)
     - E_disc pmf n (fun i => INR i) * E_disc pmf n (fun i => INR i).

Example E_disc_O (pmf g : nat -> R) : E_disc pmf O g = 0 + g O * pmf O := idpath.
Example Var_disc_unfold (pmf : nat -> R) (n : nat)
  : Var_disc pmf n = E_disc pmf n (fun i => INR i * INR i)
                     - E_disc pmf n (fun i => INR i) * E_disc pmf n (fun i => INR i)
  := idpath.

(** * 2. Laws of the expectation *)

Lemma E_disc_ext (pmf : nat -> R) (n : nat) (f g : nat -> R)
  (h : forall i, (i <= n)%nat -> f i = g i)
  : E_disc pmf n f = E_disc pmf n g.
Proof. exact (sum_eq _ _ n (fun i p => ap (fun w => w * pmf i) (h i p))). Qed.

Lemma E_disc_add `{ua : Univalence} (pmf : nat -> R) (n : nat) (f g : nat -> R)
  : E_disc pmf n (fun i => f i + g i) = E_disc pmf n f + E_disc pmf n g.
Proof.
  unfold E_disc.
  refine (sum_eq _ (fun i => f i * pmf i + g i * pmf i) n (fun i _ => _) @ plus_sum _ _ n).
  cring_paths.
Qed.

Lemma E_disc_scal `{ua : Univalence} (pmf : nat -> R) (n : nat) (c : R) (f : nat -> R)
  : E_disc pmf n (fun i => c * f i) = c * E_disc pmf n f.
Proof.
  unfold E_disc.
  refine (sum_eq _ (fun i => c * (f i * pmf i)) n (fun i _ => _) @ sum_f_R0_scal _ n c).
  cring_paths.
Qed.

Lemma E_disc_linear `{ua : Univalence} (pmf : nat -> R) (n : nat) (f g : nat -> R) (a b : R)
  : E_disc pmf n (fun i => a * f i + b * g i) = a * E_disc pmf n f + b * E_disc pmf n g.
Proof.
  exact (E_disc_add pmf n _ _ @ ap011 plus (E_disc_scal pmf n a f) (E_disc_scal pmf n b g)).
Qed.

(** The expectation of a constant scales by the total mass. *)
Lemma E_disc_const_gen `{ua : Univalence} (pmf : nat -> R) (n : nat) (c : R)
  : E_disc pmf n (fun _ => c) = c * sum_f_R0 pmf n.
Proof. exact (sum_f_R0_scal pmf n c). Qed.

Lemma E_disc_const `{ua : Univalence} (pmf : nat -> R) (n : nat) (c : R)
  : sum_f_R0 pmf n = 1 -> E_disc pmf n (fun _ => c) = c.
Proof. intro h. rewrite E_disc_const_gen, h. cring_paths. Qed.

Lemma E_disc_nonneg `{ua : Univalence} (pmf : nat -> R) (n : nat) (g : nat -> R)
  : (forall i, (i <= n)%nat -> 0 ≤ pmf i)
    -> (forall i, (i <= n)%nat -> 0 ≤ g i)
    -> 0 ≤ E_disc pmf n g.
Proof.
  intros Hp Hg.
  exact (sum_f_R0_nonneg_bounded _ n (fun i p => Rmult_le_pos _ _ (Hg i p) (Hp i p))).
Qed.

(** * 3. The variance is non-negative *)

(** Var(X) = E[(X - mu)^2] with mu = E[X]. *)
Lemma Var_disc_centered `{ua : Univalence} (pmf : nat -> R) (n : nat)
  : sum_f_R0 pmf n = 1
    -> Var_disc pmf n
       = E_disc pmf n (fun i => (INR i - E_disc pmf n (fun i => INR i))
                                 * (INR i - E_disc pmf n (fun i => INR i))).
Proof.
  intro Hs. unfold Var_disc. symmetry.
  refine (E_disc_ext _ _ _
            (fun i => INR i * INR i
                      + ((- (2 * E_disc pmf n (fun i => INR i))) * INR i
                         + E_disc pmf n (fun i => INR i) * E_disc pmf n (fun i => INR i)))
            (fun i _ => _) @ _); [cring_paths |].
  refine (E_disc_add _ _ _ _
          @ ap (plus _) (E_disc_add _ _ _ _
                         @ ap011 plus (E_disc_scal _ _ _ _) (E_disc_const _ _ _ Hs)) @ _).
  change (E_disc pmf n INR) with (E_disc pmf n (fun i => INR i)). cring_paths.
Qed.

Lemma Var_disc_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (pmf : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 ≤ pmf i) -> sum_f_R0 pmf n = 1 -> 0 ≤ Var_disc pmf n.
Proof.
  intros Hp Hs. rewrite (Var_disc_centered pmf n Hs).
  exact (E_disc_nonneg pmf n _ Hp (fun i _ => Rle_0_sqr _)).
Qed.
