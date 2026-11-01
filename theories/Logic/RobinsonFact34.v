(** Fact 34: [EPFµ] implies [CTQ] ([ctq_of_epf_mu]). Given a
    deterministic partial function [f], [EPFµ] gives a µ-recursive
    algorithm computing it, whose graph is Diophantine by the DPRM
    theorem ([mu_graph_diophantine]). Solvability of the equation is
    derivability in Q of [∃ … ∃ p = q] at the numerals
    ([dio_weak_repr]), and the prefix merges to one quantifier over a
    positive [Δ₁] matrix [ψ] ([positive_prefix]), so [f]'s graph is
    weakly represented by [∃k. ψ]. Rosser's refinement
    ([rosser_captures]) turns this into a capture. With [EPF] from
    [EPFµ] ([epf_of_epf_mu]), Theorems 29 and 30 then hold under
    [EPFµ] alone ([robinson_essentially_incomplete_mu],
    [robinson_essentially_undecidable_mu]).

    Lemma 32 ([sigma1_prefix]) merges the prefix but does not record
    that the merged matrix stays positive, which the refinement needs,
    so the merge is restated here as a [Fixpoint] ([fmerges]) whose
    positivity is proved by induction. [CTQ] is taken without the
    paper's [Σ₁] condition on the capturing formula, as in
    [RobinsonIncompleteness]; [rosser ψ] is not shown to be [Σ₁].

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, Fact 34 and its proof, pp. 30:12-30:13, and
    Theorems 29 and 30, p. 30:11.

    Contents:
    1. A positive prefix merged
    2. Fact 34
    3. Incompleteness and undecidability under [EPFµ]

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, SyntheticComputability,
    Robinson, RobinsonChurch, RobinsonOpen, RobinsonLeibniz,
    RobinsonBounded, RobinsonMerge, SigmaPrefix, SigmaCompleteness,
    Diophantine, MuRecursive, MuRecursiveEval, MuGraph,
    RobinsonIncompleteness, MuRecursiveEnum, FormalSystem,
    RobinsonRosser; TypeTheory Binding, Substitution; Hierarchy
    FinSets; HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction SyntheticComputability Robinson
  RobinsonChurch RobinsonOpen RobinsonLeibniz RobinsonBounded RobinsonMerge SigmaPrefix
  SigmaCompleteness Diophantine MuRecursive MuRecursiveEval MuGraph RobinsonIncompleteness
  MuRecursiveEnum FormalSystem RobinsonRosser.

Local Open Scope nat_scope.

(** * 1. A positive prefix merged *)

(** [k + 1] existential quantifiers merged into one by [fmerge]. *)
Fixpoint fmerges (k : nat) {n : nat} : form pa_sig (S k + n) -> form pa_sig (S n)
  := match k return form pa_sig (S k + n) -> form pa_sig (S n) with
     | 0 => idmap
     | S k => fun φ => fmerges k (fmerge φ)
     end.

Example fmerges_zero {n : nat} (φ : form pa_sig (S n)) : fmerges 0 φ = φ := idpath.

Example fmerges_one {n : nat} (φ : form pa_sig (S (S n))) : fmerges 1 φ = fmerge φ := idpath.

Section Fact34.

  Context `{Funext}.

  Local Notation h0 := (inlist_here _ _).

  Lemma fpositive_fmerge {n : nat} (φ : form pa_sig (S (S n))) (h : fpositive φ)
    : fpositive (fmerge φ).
  Proof.
    exact (tt, (tt, fpositive_fsubst φ merge_sub h)).
  Qed.

  Lemma delta1_fmerges (k : nat) : forall {n : nat} (φ : form pa_sig (S k + n)),
    delta1 φ -> delta1 (fmerges k φ).
  Proof.
    induction k as [| k IH]; intros n φ h.
    - exact h.
    - exact (IH n (fmerge φ) (delta1_fmerge φ h)).
  Qed.

  Lemma fpositive_fmerges (k : nat) : forall {n : nat} (φ : form pa_sig (S k + n)),
    fpositive φ -> fpositive (fmerges k φ).
  Proof.
    induction k as [| k IH]; intros n φ h.
    - exact h.
    - exact (IH n (fmerge φ) (fpositive_fmerge φ h)).
  Qed.

  Lemma qequiv_fmerges (k : nat) : forall {n : nat} (φ : form pa_sig (S k + n)),
    qequiv (fexs (S k) φ) (fex (fmerges k φ)).
  Proof.
    induction k as [| k IH]; intros n φ.
    - exact (qequiv_refl _).
    - exact (qequiv_trans (qequiv_fexs k (qequiv_fmerge φ)) (IH n (fmerge φ))).
  Qed.

  (** Lemma 32 for a positive matrix: the merged matrix is positive. *)
  Theorem positive_prefix (k : nat) {n : nat} (χ : form pa_sig (k + n)) (hd : delta1 χ)
    (hp : fpositive χ)
    : {ψ : form pa_sig (S n) & (delta1 ψ * fpositive ψ * qequiv (fexs k χ) (fex ψ))%type}.
  Proof.
    destruct k as [| k].
    - refine (fshift χ; ((delta1_fsubst _ _ hd, fpositive_fsubst _ _ hp), _)). split; apply nd_impI.
      + refine (nd_exI tzero _). rewrite finst_fshift. exact (nd_ax h0).
      + exact (nd_exE (nd_ax h0) (nd_ax h0)).
    - exact (fmerges k χ; ((delta1_fmerges k χ hd, fpositive_fmerges k χ hp), qequiv_fmerges k χ)).
  Qed.

  (** Q-equivalent formulas are derivable at the same closed instances. *)
  Lemma tprv_qequiv {n : nat} {φ ψ : form pa_sig n} (e : qequiv φ ψ) (σ : Fin n -> term pa_sig 0)
    : tprv robinson (fsubst φ σ) <-> tprv robinson (fsubst ψ σ).
  Proof.
    pose proof (transport (fun Δ => nd clas Δ _) (qctx_subst σ) (nd_subst clas (fst e) σ)) as d.
    pose proof (transport (fun Δ => nd clas Δ _) (qctx_subst σ) (nd_subst clas (snd e) σ)) as d'.
    exact (tprv_mp robinson (tprv_of_nd d), tprv_mp robinson (tprv_of_nd d')).
  Qed.

  (** * 2. Fact 34 *)

  (** Fact 34: [EPFµ] implies [CTQ]. *)
  Theorem ctq_of_epf_mu (e : EPF_mu) : CTQ.
  Proof.
    intros f hf. pose proof (e f hf) as hg. strip_truncations. destruct hg as [g hg].
    destruct (mu_graph_diophantine g) as [m [p [q hdio]]].
    destruct (positive_prefix m (dio_matrix p q) (delta1_feq _ _) tt) as [ψ [[hd hp] he]].
    pose (v := fun x y : nat => (fun i : Fin 2 => match i with inl _ => x | inr _ => y end)).
    assert (hw : forall x y, pf_returns f x y
                 <-> tprv robinson (fsubst (fex ψ) (sub2 (num x) (num y)))).
    { intros x y.
      refine (iff_compose (iff_inverse (hg x y)) _).
      refine (iff_compose (mu_theta_returns g x y) _).
      refine (iff_compose (hdio (v x y)) _).
      refine (iff_compose (dio_weak_repr p q (v x y)) _).
      refine (iff_compose (tprv_qequiv he (nums (v x y))) _).
      assert (r : nums (v x y) = sub2 (num x) (num y)).
      { apply path_forall. intros [[[] | []] | []]; reflexivity. }
      rewrite r. exact (idmap, idmap). }
    refine (tr (rosser ψ; rosser_captures ψ hp hd (pf_returns f) _ hw)).
    intros x y y' r r'. strip_truncations. destruct r as [k ek], r' as [k' ek'].
    exact (hf x k k' y y' ek ek').
  Qed.

  (** * 3. Incompleteness and undecidability under [EPFµ] *)

  (** Theorem 29 with [EPF] and [CTQ] both from [EPFµ]. *)
  Corollary robinson_essentially_incomplete_mu (e : EPF_mu) (T : theory)
    (hQ : forall φ, robinson φ -> T φ) (hcons : tprv T fbot -> Empty)
    (hsemi : {f : form pa_sig 0 -> nat -> Bool & semi_decider (fun φ => tprv T φ) f})
    : hexists (fun φ => fs_independent fneg (tprv T) φ).
  Proof.
    exact (@robinson_essentially_incomplete _ (epf_of_epf_mu e) (ctq_of_epf_mu e) T hQ hcons hsemi).
  Qed.

  (** Theorem 30 with [EPF] and [CTQ] both from [EPFµ]. *)
  Corollary robinson_essentially_undecidable_mu (e : EPF_mu) (T : theory)
    (hQ : forall φ, robinson φ -> T φ) (hcons : tprv T fbot -> Empty)
    (d : form pa_sig 0 -> Bool) (hd : decider (fun φ => tprv T φ) d)
    : Empty.
  Proof.
    exact (@robinson_essentially_undecidable _ (epf_of_epf_mu e) (ctq_of_epf_mu e) T hQ hcons d hd).
  Qed.

End Fact34.
