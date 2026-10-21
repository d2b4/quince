(** The families model has Σ-types when its universe does. Over a
    universe [(U, El)] of sets with codes [σ(u, b)] for families
    [b : El u -> U] whose decoding is the dependent sum
    [{x : El u & El (b x)}], the family
    [γ ↦ σ(A γ, x ↦ B (γ, x))] is a Σ-structure: pairing is pointwise,
    [⟨a, b⟩ γ = (a γ, b γ)], and both stability equations hold by
    computation, the second up to a transport along a loop in a set of
    types.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 26 (page 36), for the families model of
    section 2.2 (pages 6-7) over a universe.

    Contents:
    1. The Σ-structure
    2. Computations

    Layer: TypeTheory.
    Dependencies: CwF, CwFFamilies, CwFWeaken, CwFSigma; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.TypeTheory Require Import CwF CwFFamilies CwFWeaken CwFSigma.

Section FamiliesSigma.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (sigc : forall u : U, (El u -> U) -> U)
    (El_sigc : forall (u : U) (b : El u -> U), El (sigc u b) <~> {x : El u & El (b x)}).

  Local Notation M := (fam_cwf U El).

  (** * 1. The Σ-structure *)

  Definition fam_sig_ty (Γ : HSet) (A : Γ -> U) (B : fam_ext U El Γ A -> U) : Γ -> U
    := fun γ => sigc (A γ) (fun x => B (γ; x)).

  Definition fam_sig_pair (Γ : HSet) (A : Γ -> U) (B : fam_ext U El Γ A -> U)
    (x : sig_tm_pairs M A B) : forall γ, El (fam_sig_ty Γ A B γ)
    := fun γ => (El_sigc _ _)^-1 (x.1 γ; x.2 γ).

  Lemma isequiv_fam_sig_pair (Γ : HSet) (A : Γ -> U) (B : fam_ext U El Γ A -> U)
    : IsEquiv (fam_sig_pair Γ A B).
  Proof.
    refine (isequiv_homotopic
              (equiv_functor_forall_id (fun γ => (El_sigc (A γ) (fun x => B (γ; x)))^-1)
                 oE equiv_sig_coind (fun γ => El (A γ)) (fun γ x => El (B (γ; x)))) _).
    intro x. reflexivity.
  Defined. (* computes: its inverse, the projections, is pointwise El_sigc *)

  Lemma fam_sig_pair_subst (Γ Δ : HSet) (s : Δ -> Γ) (A : Γ -> U) (B : fam_ext U El Γ A -> U)
    (x : sig_tm_pairs M A B)
    : fam_sig_pair Γ A B x o s
      = fam_sig_pair Δ (A o s) (B o cwf_weaken M s A) (sig_tm_pairs_subst M s x).
  Proof.
    unfold sig_tm_pairs_subst.
    destruct (path_ishprop idpath (cwf_inst_subst_ty M s x.1 B)). reflexivity.
  Qed.

  Definition fam_sig_str : SigmaStr M.
  Proof.
    snapply (@Build_SigmaStr _ _ M fam_sig_ty fam_sig_pair isequiv_fam_sig_pair).
    - intros Γ Δ s A B. reflexivity.
    - exact fam_sig_pair_subst.
  Defined. (* data: Σ-types are the pointwise codes *)

  (** * 2. Computations *)

  Example fam_sig_ty_at (Γ : HSet) (A : Γ -> U) (B : fam_ext U El Γ A -> U) (γ : Γ)
    : sig_ty fam_sig_str A B γ = sigc (A γ) (fun x => B (γ; x)) := idpath.

  Example fam_sig_pair_at (Γ : HSet) (A : Γ -> U) (B : fam_ext U El Γ A -> U)
    (x : sig_tm_pairs M A B) (γ : Γ)
    : sig_pair fam_sig_str x γ = (El_sigc _ _)^-1 (x.1 γ; x.2 γ) := idpath.

  Example fam_sig_fst_at (Γ : HSet) (A : Γ -> U) (B : fam_ext U El Γ A -> U)
    (c : forall γ, El (sig_ty fam_sig_str A B γ)) (γ : Γ)
    : sig_fst fam_sig_str c γ = (El_sigc _ _ (c γ)).1 := idpath.

End FamiliesSigma.
