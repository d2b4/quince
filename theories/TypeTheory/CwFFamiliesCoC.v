(** The set-theoretic model of the Calculus of Constructions. Over a
    universe [(U, El)] of sets with Π-codes, as in [CwFFamiliesPi], and
    with codes for the booleans, a one-element set and an empty set, the
    families model supports the Calculus of Constructions: [Prop] is the
    constant family of the two truth values, [Prf x] is the code of the
    one-element set when [x] is true and of the empty set when it is
    false, and [∀_σ(p)(γ)] is true exactly when [p(γ, x)] is true for
    every [x] in [σ(γ)] ([fam_forall_true]). Deciding that needs excluded
    middle, which the model takes as a hypothesis; Hofmann works in
    classical set theory. Abstraction holds because both its sides are
    propositions: all proofs of a proposition are equal
    ([fam_coc_proof_irrelevant]), which Hofmann notes must hold in any
    set-theoretic model, by Reynolds' paradox.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, page 36: the set-theoretic
    model after Definition 3.20, with [Prop = {ff, tt}],
    [Prf_x = [x = tt]] and [∀_σ(p)(γ) = ["p(γ, x) = tt for all x ∈ σ_γ"]].
    Differences: Hofmann's model has all sets; here the families model
    of [CwFFamilies] is over a universe of codes, so the truth values,
    the one-element set and the empty set are codes given as
    hypotheses, with the truth values a code whose elements are in
    bijection with [Bool].

    Contents:
    1. The structure
    2. Computations

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Categories Require Import Functor.
From Quince.TypeTheory Require Import CwF CwFFamilies CwFPi CwFFamiliesPi CwFCoC.

Section FamiliesCoC.

  Context `{Funext} `{ExcludedMiddle} (U : HSet) (El : U -> HSet)
    (pic : forall u : U, (El u -> U) -> U)
    (El_pic : forall (u : U) (b : El u -> U), El (pic u b) <~> forall x : El u, El (b x))
    (bc : U) (El_bc : El bc <~> Bool)
    (tc fc : U) (contr_tc : Contr (El tc)) (empty_fc : El fc -> Empty).

  Local Notation M := (fam_cwf U El).

  (** * 1. The structure *)

  (** The code of the proofs of a truth value: [[x = tt]]. *)
  Definition fam_truth_code (b : Bool) : U := if b then tc else fc.

  Lemma ishprop_fam_truth (b : Bool) : IsHProp (El (fam_truth_code b)).
  Proof.
    destruct b; cbn.
    - exact _.
    - apply hprop_allpath. intro x. destruct (empty_fc x).
  Defined. (* data: an instance *)

  Local Existing Instance ishprop_fam_truth.

  (** A proof of the truth value [b] makes [b] true. *)
  Definition fam_truth_true (b : Bool) : El (fam_truth_code b) -> b = true.
  Proof.
    destruct b; intro x.
    - reflexivity.
    - destruct (empty_fc x).
  Defined. (* data: a path *)

  Definition fam_true_truth (b : Bool) : b = true -> El (fam_truth_code b).
  Proof. intro e. destruct e^. exact (center _). Defined. (* data: the proof of [tt] *)

  Definition fam_prop : cwf_ty M (cwf_empty M) := fun _ => bc.

  Local Notation PropC := (cwf_ext M (cwf_empty M) fam_prop).

  Definition fam_prf : cwf_ty M PropC := fun z => fam_truth_code (El_bc z.2).

  (** The truth value of a proposition, by excluded middle. *)
  Definition fam_decide (P : Type) `{IsHProp P} : Bool
    := match LEM P _ with inl _ => true | inr _ => false end.

  Lemma fam_decide_true (P : Type) `{IsHProp P} : fam_decide P = true <-> P.
  Proof.
    unfold fam_decide. destruct (LEM P _) as [p | n].
    - exact (fun _ => p, fun _ => idpath).
    - split.
      + intro e. destruct (false_ne_true e).
      + intro p. destruct (n p).
  Qed.

  (** [∀_σ(p)(γ)], true when [p(γ, x)] is for every [x] in [σ(γ)]. *)
  Definition fam_forall (Γ : HSet) (σ : cwf_ty M Γ) (p : cwf_ext M Γ σ -> PropC)
    : Γ -> PropC
    := fun γ => (tt; El_bc^-1 (fam_decide (forall x : El (σ γ), El_bc (p (γ; x)).2 = true))).

  Theorem fam_forall_true (Γ : HSet) (σ : cwf_ty M Γ) (p : cwf_ext M Γ σ -> PropC) (γ : Γ)
    : El_bc (fam_forall Γ σ p γ).2 = true <-> forall x : El (σ γ), El_bc (p (γ; x)).2 = true.
  Proof.
    unfold fam_forall; cbn. rewrite eisretr. apply fam_decide_true.
  Qed.

  Local Notation Prf p := (closed_ext_ty M fam_prf p).

  (** The terms of [Prf{q}] form a proposition. *)
  Lemma ishprop_fam_prf_tm (Γ : HSet) (q : Γ -> PropC) : IsHProp (cwf_tm M (Γ; Prf q)).
  Proof. exact (istrunc_forall (n := -1) (A := Γ) (P := fun γ => El (fam_prf (q γ)))). Defined. (* data: an instance *)

  Local Existing Instance ishprop_fam_prf_tm.

  Definition fam_lam (Γ : HSet) (σ : cwf_ty M Γ) (p : cwf_ext M Γ σ -> PropC)
    : cwf_tm M (cwf_ext M Γ σ; Prf p) -> cwf_tm M (Γ; Prf (fam_forall Γ σ p)).
  Proof.
    intros b γ. apply fam_true_truth. apply (snd (fam_forall_true Γ σ p γ)).
    intro x. exact (fam_truth_true _ (b (γ; x))).
  Defined. (* data: the proof of [tt] *)

  Definition fam_unlam (Γ : HSet) (σ : cwf_ty M Γ) (p : cwf_ext M Γ σ -> PropC)
    : cwf_tm M (Γ; Prf (fam_forall Γ σ p)) -> cwf_tm M (cwf_ext M Γ σ; Prf p).
  Proof.
    intros c [γ x]. apply fam_true_truth.
    exact (fst (fam_forall_true Γ σ p γ) (fam_truth_true _ (c γ)) x).
  Defined. (* data: the proof of [tt] *)

  Lemma isequiv_fam_lam (Γ : HSet) (σ : cwf_ty M Γ) (p : cwf_ext M Γ σ -> PropC)
    : IsEquiv (fam_lam Γ σ p).
  Proof. exact (equiv_isequiv (equiv_iff_hprop _ (fam_unlam Γ σ p))). Defined. (* computes: its inverse is fam_unlam *)

  Definition fam_coc : CoCStr M.
  Proof.
    snapply (Build_CoCStr M (fam_pi_str U El pic El_pic) fam_prop fam_prf fam_forall _
               fam_lam isequiv_fam_lam).
    - intros Γ Δ s σ p. reflexivity.
    - intros Γ Δ s σ p b. apply path_ishprop.
  Defined. (* data: the Calculus of Constructions structure *)

  (** The model is proof-irrelevant: any two proofs of a proposition are
      equal. *)
  Theorem fam_coc_proof_irrelevant (Γ : HSet) (q : Γ -> PropC)
    (a b : cwf_tm M (Γ; closed_ext_ty M (coc_prf fam_coc) q))
    : a = b.
  Proof. apply path_ishprop. Qed.

  (** * 2. Computations *)

  Example fam_coc_prop (z : cwf_empty M) : coc_prop fam_coc z = bc := idpath.

  Example fam_coc_prf (z : PropC) : coc_prf fam_coc z = fam_truth_code (El_bc z.2) := idpath.

  Example fam_truth_code_true : fam_truth_code true = tc := idpath.

  Example fam_coc_all (Γ : HSet) (σ : cwf_ty M Γ) (p : cwf_ext M Γ σ -> PropC) (γ : Γ)
    : (coc_all fam_coc σ p γ).2
      = El_bc^-1 (fam_decide (forall x : El (σ γ), El_bc (p (γ; x)).2 = true))
    := idpath.

  Example fam_coc_pi (Γ : HSet) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A)) (γ : Γ)
    : pi_ty (coc_pi fam_coc) A B γ = pic (A γ) (fun x => B (γ; x)) := idpath.

  Example fam_true_truth_true : fam_true_truth true idpath = center (El tc) := idpath.

  Example fam_lam_at (Γ : HSet) (σ : cwf_ty M Γ) (p : cwf_ext M Γ σ -> PropC)
    (b : cwf_tm M (cwf_ext M Γ σ; Prf p)) (γ : Γ)
    : fam_lam Γ σ p b γ
      = fam_true_truth _ (snd (fam_forall_true Γ σ p γ) (fun x => fam_truth_true _ (b (γ; x))))
    := idpath.

  Example fam_unlam_at (Γ : HSet) (σ : cwf_ty M Γ) (p : cwf_ext M Γ σ -> PropC)
    (c : cwf_tm M (Γ; Prf (fam_forall Γ σ p))) (γ : Γ) (x : El (σ γ))
    : fam_unlam Γ σ p c (γ; x)
      = fam_true_truth _ (fst (fam_forall_true Γ σ p γ) (fam_truth_true _ (c γ)) x)
    := idpath.

  (** The decision of a proposition already proved. *)
  Example fam_decide_unit : fam_decide Unit = true := snd (fam_decide_true Unit) tt.

End FamiliesCoC.
