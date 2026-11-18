(** Formal substitution of power series without constant term. For a
    family [a] in [N] variables and families [g_1, …, g_N] in [n]
    variables, the composite family is
    [(a ∘ g)_γ = Σ_(|β| ≤ |γ|) a_β · (g^β)_γ] ([mps_subst]), with [g^β]
    of [MultiPower.v], the outer sum running over the degree [e = |β|]
    up to [|γ|].

    When no [g_i] has a constant term the sum may run to any [E ≥ |γ|]
    ([mps_subst_trunc]), since [(g^β)_γ = 0] when [|γ| < |β|]; [(a ∘ g)_γ]
    reads each [g_i] only at indices [δ ≤ γ] ([mps_subst_local]); and
    majorants pass through: if [A ≫ a] and [|(g_i)_δ| ≤ (G_i)_δ] at every
    [δ ≤ γ], then [|(a ∘ g)_γ| ≤ (A ∘ G)_γ] ([mps_subst_le]). That the
    composite family sums to the composite of the sums is row (d4).

    Original, written in docs/hints/05-analysis.md, Power series (d),
    form G3 and route step 4 (lemma 7 there); T. Gantumur, MATH 580
    Lecture Notes 2: The Cauchy-Kovalevskaya theorem (2011), pp. 5 and
    7, substitutes one series in another without a statement.

    Contents:
    1. The composite family
    2. Truncation, locality, majorants

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle Sum.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Analysis Require Import MultiIndex MultiMajorant MultiPower.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The composite family *)

Definition mps_subst (N n : nat) (a : (Fin N -> nat) -> R)
  (g : Fin N -> (Fin n -> nat) -> R) (γ : Fin n -> nat) : R
  := sum_f_R0 (fun e => msum N e (fun β => a β * mps_mpower N g β γ)) (mdeg γ).

(** At the index [0] only [β = 0] counts: [(a ∘ g)_0 = a_0 · (g^0)_0]. *)
Example mps_subst_zero (a : (Fin 1 -> nat) -> R) (g : Fin 1 -> (Fin 1 -> nat) -> R)
  : mps_subst 1 1 a g (fun _ => 0%nat)
    = 0 + msum 1 0 (fun β => a β * mps_mpower 1 g β (fun _ => 0%nat))
  := idpath.

Lemma msum_zero (n d : nat) : msum n d (fun _ => 0) = 0.
Proof.
  refine (_ @ msum_scal n d 0 (fun _ => 0) @ _); [apply msum_ext; intros; cring_paths
                                                 | cring_paths].
Qed.

(** * 2. Truncation, locality, majorants *)

(** Without constant terms, the outer sum may run past [|γ|]. *)
Lemma mps_subst_trunc (N n : nat) (a : (Fin N -> nat) -> R)
  (g : Fin N -> (Fin n -> nat) -> R) (hg : forall i δ, (mdeg δ < 1)%nat -> g i δ = 0)
  (γ : Fin n -> nat) (E : nat) (hE : (mdeg γ <= E)%nat)
  : sum_f_R0 (fun e => msum N e (fun β => a β * mps_mpower N g β γ)) E = mps_subst N n a g γ.
Proof.
  rewrite <- (nat_add_sub_l_cancel hE). generalize (E - mdeg γ)%nat as j. intros j.
  induction j as [| j IH].
  - reflexivity.
  - change (sum_f_R0 (fun e => msum N e (fun β => a β * mps_mpower N g β γ)) (S (j + mdeg γ))
            = mps_subst N n a g γ).
    rewrite tech5, IH.
    assert (e : msum N (S (j + mdeg γ)) (fun β => a β * mps_mpower N g β γ) = 0).
    { refine (_ @ msum_zero N _). apply msum_ext; intros β hβ.
      assert (lt : (mdeg γ < mdeg β)%nat) by (rewrite hβ; exact (leq_succ (leq_add_l _ _))).
      rewrite (mps_mpower_low N g hg β γ lt). cring_paths. }
    rewrite e. cring_paths.
Qed.

(** Locality: [(a ∘ g)_γ] reads each [g_i] at indices [δ ≤ γ] only. *)
Lemma mps_subst_local (N n : nat) (a : (Fin N -> nat) -> R)
  (g g' : Fin N -> (Fin n -> nat) -> R) (γ : Fin n -> nat)
  (h : forall i δ, mle δ γ -> g i δ = g' i δ)
  : mps_subst N n a g γ = mps_subst N n a g' γ.
Proof.
  apply sum_eq; intros e _. apply msum_ext; intros β _.
  rewrite (mps_mpower_local N γ g g' h β γ (mle_refl γ)). reflexivity.
Qed.

(** Majorants: [|(a ∘ g)_γ| ≤ (A ∘ G)_γ] when [A ≫ a] and each [G_i]
    bounds [g_i] at the indices [δ ≤ γ]. *)
Lemma mps_subst_le (N n : nat) (a A : (Fin N -> nat) -> R) (hA : mps_majorises A a)
  (g G : Fin N -> (Fin n -> nat) -> R) (γ : Fin n -> nat)
  (hG : forall i δ, mle δ γ -> Rabs (g i δ) ≤ G i δ)
  : Rabs (mps_subst N n a g γ) ≤ mps_subst N n A G γ.
Proof.
  refine (Rle_trans _ _ _ (sum_f_R0_abs_le _ _) _). apply sum_Rle; intros e _.
  refine (Rle_trans _ _ _ (msum_abs_le _ _ _) _). apply msum_le; intros β.
  rewrite Rabs_mult.
  pose proof (mps_mpower_le N γ g G hG β γ (mle_refl γ)) as P.
  refine (Rle_trans _ (A β * Rabs (mps_mpower N g β γ)) _ _ _).
  - apply Rmult_le_compat_r; [apply Rabs_pos | exact (hA β)].
  - apply Rmult_le_compat_l; [exact (mps_majorises_nonneg A a hA β) | exact P].
Qed.

End Classical.
