(** The families model has Π-types when its universe does. Over a
    universe [(U, El)] of sets with codes [π(u, b)] for families
    [b : El u -> U] whose decoding is the dependent functions
    [forall x : El u, El (b x)], the family [γ ↦ π(A γ, x ↦ B (γ, x))]
    is a Π-structure: abstraction is currying,
    [λ(b) γ = x ↦ b (γ, x)], application is evaluation,
    [ap(c, a) γ = c γ (a γ)], and both stability equations hold by
    computation.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 28 (page 40), for the families model of
    section 2.2 (pages 6-7) over a universe.

    Contents:
    1. The Π-structure
    2. Computations

    Layer: TypeTheory.
    Dependencies: CwF, CwFFamilies, CwFWeaken, CwFPi; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.TypeTheory Require Import CwF CwFFamilies CwFWeaken CwFPi.

Section FamiliesPi.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (pic : forall u : U, (El u -> U) -> U)
    (El_pic : forall (u : U) (b : El u -> U), El (pic u b) <~> forall x : El u, El (b x)).

  Local Notation M := (fam_cwf U El).

  (** * 1. The Π-structure *)

  Definition fam_pi_ty (Γ : HSet) (A : Γ -> U) (B : fam_ext U El Γ A -> U) : Γ -> U
    := fun γ => pic (A γ) (fun x => B (γ; x)).

  Definition fam_pi_lam (Γ : HSet) (A : Γ -> U) (B : fam_ext U El Γ A -> U)
    (b : forall z : fam_ext U El Γ A, El (B z)) : forall γ, El (fam_pi_ty Γ A B γ)
    := fun γ => (El_pic _ _)^-1 (fun x => b (γ; x)).

  Lemma isequiv_fam_pi_lam (Γ : HSet) (A : Γ -> U) (B : fam_ext U El Γ A -> U)
    : IsEquiv (fam_pi_lam Γ A B).
  Proof.
    refine (isequiv_homotopic
              (equiv_functor_forall_id (fun γ => (El_pic (A γ) (fun x => B (γ; x)))^-1)
                 oE (equiv_sig_ind (fun z : fam_ext U El Γ A => El (B z)))^-1) _).
    intro b. reflexivity.
  Defined. (* computes: its inverse is uncurrying through El_pic, so application evaluates *)

  Definition fam_pi_str : PiStr M.
  Proof.
    snapply (@Build_PiStr _ _ M fam_pi_ty fam_pi_lam isequiv_fam_pi_lam).
    - intros Γ Δ s A B. reflexivity.
    - intros Γ Δ s A B b. reflexivity.
  Defined. (* data: Π-types are the pointwise codes *)

  (** * 2. Computations *)

  Example fam_pi_ty_at (Γ : HSet) (A : Γ -> U) (B : fam_ext U El Γ A -> U) (γ : Γ)
    : pi_ty fam_pi_str A B γ = pic (A γ) (fun x => B (γ; x)) := idpath.

  Example fam_pi_lam_at (Γ : HSet) (A : Γ -> U) (B : fam_ext U El Γ A -> U)
    (b : forall z : fam_ext U El Γ A, El (B z)) (γ : Γ)
    : pi_lam fam_pi_str b γ = (El_pic _ _)^-1 (fun x => b (γ; x)) := idpath.

  (** Application is evaluation. *)
  Example fam_pi_app_at (Γ : HSet) (A : Γ -> U) (B : fam_ext U El Γ A -> U)
    (c : forall γ, El (pi_ty fam_pi_str A B γ)) (a : forall γ, El (A γ)) (γ : Γ)
    : pi_app fam_pi_str c a γ = El_pic _ _ (c γ) (a γ) := idpath.

End FamiliesPi.
