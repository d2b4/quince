(** Morphisms of families models along maps of universes. A map
    [f : U -> U'] of codes, with [U] decoded through [f] by the decoding
    [El'] of [U'], gives a strict morphism from the families model over
    [(U, El' ∘ f)] to the families model over [(U', El')]: the identity
    on contexts and on terms, and [A ↦ f ∘ A] on types. All its
    equations hold by computation. The inclusion of the codes of level
    at most [n] in those of level at most [n + 1] is such a map, so the
    families models over the levels of [CwFFamiliesUniverse] form a
    chain of morphisms.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 4 (pages 9-10), for the families model of
    section 2.2 over a universe of sets.

    Contents:
    1. Maps of universes
    2. The levels of the codes

    Layer: TypeTheory.
    Dependencies: CwF, CwFFamilies, CwFMorphism, CwFFamiliesUniverse;
    Categories Category, Functor; Hierarchy Operations, Notations; HoTT
    Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF CwFFamilies CwFMorphism CwFFamiliesUniverse.

(** * 1. Maps of universes *)

Section FamiliesMorphism.

  Context `{Funext} (U U' : HSet) (El' : U' -> HSet) (f : U -> U').

  Definition fam_cwf_mor : CwFMor (fam_cwf U (fun u => El' (f u))) (fam_cwf U' El')
    := @Build_CwFMor _ _ _ (fam_cwf U (fun u => El' (f u))) (fam_cwf U' El')
         (functor_identity hset_precategory) (fun Γ A => f o A) (fun Γ Δ s A => idpath)
         (fun Γ A a => a) (fun Γ Δ s A a => idpath) idpath (fun Γ A => idpath)
         (fun Γ A => idpath).

  Example fam_cwf_mor_ty (Γ : HSet) (A : Γ -> U) (γ : Γ)
    : cm_ty fam_cwf_mor (Γ := Γ) A γ = f (A γ) := idpath.

  Example fam_cwf_mor_tm (Γ : HSet) (A : Γ -> U) (a : forall γ, El' (f (A γ))) (γ : Γ)
    : cm_tm fam_cwf_mor (Γ := Γ) (A := A) a γ = a γ := idpath.

End FamiliesMorphism.

(** * 2. The levels of the codes *)

(** The inclusion of [Uₙ] in [Uₙ₊₁]. *)
Definition ucode_lift (n : nat) : ucode n -> ucode (S n)
  := fun c => (c.1; leq_succ_r c.2).

Definition ucode_cwf `{Funext} (n : nat) : CwF hset_precategory
  := fam_cwf (ucode n) (fun c => code_el c.1).

Definition ucode_cwf_mor `{Funext} (n : nat) : CwFMor (ucode_cwf n) (ucode_cwf (S n))
  := fam_cwf_mor (ucode n) (ucode (S n)) (fun c => code_el c.1) (ucode_lift n).

(** The type [nat] of [U₀], sent to [U₂]. *)
Example ucode_cwf_mor_nat `{Funext} (Γ : HSet) (γ : Γ)
  : (cm_ty (ucode_cwf_mor 1) (cm_ty (ucode_cwf_mor 0) (Γ := Γ) (fun _ => (cnat; leq_refl 0))) γ).1
    = cnat
  := idpath.

(** The composite of two steps is a morphism from [U₀] to [U₂]. *)
Example ucode_cwf_mor_two `{Funext} (Γ : HSet) (A : Γ -> ucode 0) (γ : Γ)
  : (cm_ty (cwfmor_compose (ucode_cwf_mor 0) (ucode_cwf_mor 1)) A γ).1 = (A γ).1
  := idpath.
