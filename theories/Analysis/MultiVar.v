(** The coordinates as power series in several variables, and their
    substitution. The coordinate [x_i] is the family [mvar i], the
    monomial family [mdelta e_i] of [MultiDelta.v]. A power of the
    coordinates is a monomial: [(mvar^β)_γ = [β = γ]]
    ([mps_mpower_mvar]); so substituting the coordinates changes
    nothing: [a ∘ (x_1, …, x_n) = a] ([mps_subst_var], under [Funext]).

    Original, written in docs/hints/05-analysis.md, Power series (d),
    lemmas 6 and 7; T. Gantumur, MATH 580 Lecture Notes 2: The
    Cauchy-Kovalevskaya theorem (2011), pp. 5 and 7, substitutes one
    series in another without a statement.

    Contents:
    1. The coordinates
    2. Substituting the coordinates

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc.
From Quince.Reals Require Import Axioms Derived Sum.
From Quince.Combinatorics Require Import ListSum NatNormalize.
From Quince.Analysis Require Import MultiIndex MultiPower MultiSubst MultiDelta.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The coordinates *)

(** [munit n i] is the multi-index [e_i]. *)
Fixpoint munit (n : nat) : Fin n -> Fin n -> nat
  := match n with
     | O => fun i _ => Empty_rec i
     | S n => fun i => match i with
                       | inl i => fin_snoc (munit n i) 0%nat
                       | inr _ => fin_snoc (fun _ => 0%nat) 1%nat
                       end
     end.

Example munit_last : munit 2 (inr tt) (inr tt) = 1%nat := idpath.
Example munit_other : munit 2 (inl (inr tt)) (inr tt) = 0%nat := idpath.

(** The coordinate [x_i] as a family. *)
Definition mvar {n : nat} (i : Fin n) : (Fin n -> nat) -> R := mdelta (munit n i).

(** In two variables, [x_2] has coefficient [1] at [(0, 1)] and [0]
    at [(1, 0)]. *)
Example mvar_at
  : mvar (n := 2) (inr tt) (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 0%nat) 1%nat) = 1
  := idpath.

Example mvar_off
  : mvar (n := 2) (inr tt) (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 1%nat) 0%nat) = 0
  := idpath.

Lemma sum_fin_nat_mul_zero (n : nat) (f : Fin n -> nat)
  : @sum_fin nat nat_add 0%nat n (fun i => (f i * 0)%nat) = 0%nat.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - change (@sum_fin nat nat_add 0%nat n (fun i => (f (inl i) * 0)%nat) + f (inr tt) * 0
            = 0)%nat.
    rewrite (IH (fun i => f (inl i))). nat_norm.
Qed.

(** [Σ_i β_i e_i = β]. *)
Lemma munit_sum (n : nat)
  : forall (β : Fin n -> nat) (j : Fin n),
    @sum_fin nat nat_add 0%nat n (fun i => (β i * munit n i j)%nat) = β j.
Proof.
  induction n as [| n IH]; intros β j.
  - destruct j.
  - destruct j as [j | []].
    + change (@sum_fin nat nat_add 0%nat n (fun i => (β (inl i) * munit n i j)%nat)
              + β (inr tt) * 0 = β (inl j))%nat.
      rewrite IH. nat_norm.
    + change (@sum_fin nat nat_add 0%nat n (fun i => (β (inl i) * 0)%nat)
              + β (inr tt) * 1 = β (inr tt))%nat.
      rewrite sum_fin_nat_mul_zero. nat_norm.
Qed.

(** [(x_1, …, x_n)^β = x^β]: [(mvar^β)_γ = [β = γ]]. *)
Lemma mps_mpower_mvar {n : nat} (β γ : Fin n -> nat)
  : mps_mpower n mvar β γ = mdelta β γ.
Proof.
  refine (mps_mpower_mdelta n (munit n) β γ @ _).
  apply mdelta_ext; intros; [apply munit_sum | reflexivity].
Qed.

(** Summing against [mdelta] picks one term, for a summand that sees
    multi-indices only pointwise. *)

(** * 2. Substituting the coordinates *)

Theorem mps_subst_var `{Funext} {n : nat} (a : (Fin n -> nat) -> R) (γ : Fin n -> nat)
  : mps_subst n n a mvar γ = a γ.
Proof.
  unfold mps_subst.
  transitivity (sum_f_R0 (fun e => if dec (mdeg γ = e) then a γ else 0) (mdeg γ)).
  - apply sum_eq; intros e _. rewrite <- msum_mdelta.
    + apply msum_ext; intros β _. rewrite mps_mpower_mvar. reflexivity.
    + intros α α' h. apply ap. apply path_forall. exact h.
  - rewrite sum_f_R0_single. destruct (dec (mdeg γ <= mdeg γ)%nat) as [_ | nl];
      [reflexivity | destruct (nl (leq_refl _))].
Qed.

End Classical.
