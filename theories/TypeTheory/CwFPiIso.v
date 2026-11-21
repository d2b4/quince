(** Π-types respect isomorphisms of types. In a category with families
    with a Π-structure, an isomorphism [K : Γ.A.B ≅ Γ.A'.B'] of
    comprehensions over an isomorphism [h : A ≅ A'] of types over [Γ]
    ([K · p = p · h]) gives an isomorphism [Π(A, B) ≅ Π(A', B')]
    ([pi_iso_ext]). Read as maps [g : Δ.A[s] -> Γ.A.B] over [s⁺]
    ([CwFPiMaps.pi_tm_map]), a term of [Π(A, B)[s]] goes to
    [h⁻¹[s] · g · K] ([pi_transfer]), which commutes with substitution
    ([pi_transfer_restr]), so [CwFTyHomTm.ty_iso_of_nat] makes the
    family a morphism of types; on the maps of the terms it acts by
    [g ↦ h⁻¹[s] · g · K] ([pi_iso_ext_map]). [CwFPiIsoTy] builds [K]
    from isomorphisms of the domains and of the codomains.

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules:
    the glued Π-type's isomorphism is built from [ψ] on the domain and on
    the codomain by this construction.

    Contents:
    1. Moving the maps of terms along an isomorphism of comprehensions
    2. The isomorphism of Π-types

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFTypeCat CwFTySubst CwFPi
  CwFTyHomTm CwFPiMaps.

Section Transfer.

  Context `{Funext} {C : PreCategory} (M : CwF C) (P : PiStr M) {Γ : C}.

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** * 1. Moving the maps of terms along an isomorphism of comprehensions *)

  Context {A A' : Ty Γ} {B : Ty (cwf_ext M Γ A)} {B' : Ty (cwf_ext M Γ A')}
    (h : ty_hom M Γ A A') (f : ty_hom M Γ A' A) (hf : cat_comp f.1 h.1 = cat_id _)
    (K : hom (cwf_ext M (cwf_ext M Γ A) B) (cwf_ext M (cwf_ext M Γ A') B'))
    (hK : cat_comp K (cwf_p M _ B') = cat_comp (cwf_p M _ B) h.1).

  (** [g ↦ f[s] · g · K], from the maps over [s⁺] into [Γ.A.B] to those into [Γ.A'.B']. *)
  Definition pi_transfer {Δ : C} (s : hom Δ Γ) (g : ExtOver M (cwf_weaken M s A) B)
    : ExtOver M (cwf_weaken M s A') B'.
  Proof.
    refine (cat_comp (ty_subst_hom M s f).1 (cat_comp g.1 K); _).
    refine (assoc' _ _ _ @ ap (cat_comp _) (assoc' _ _ _ @ ap (cat_comp g.1) hK @ assoc _ _ _) @ _).
    refine (ap (fun v => cat_comp _ (cat_comp v h.1)) g.2 @ assoc _ _ _ @ _).
    refine (ap (fun v => cat_comp v h.1) (ty_subst_hom_weaken M s f) @ assoc' _ _ _ @ _).
    exact (ap (cat_comp _) hf @ id_right _).
  Defined. (* data: its first component is used *)

  Example pi_transfer_mor {Δ : C} (s : hom Δ Γ) (g : ExtOver M (cwf_weaken M s A) B)
    : (pi_transfer s g).1 = cat_comp (ty_subst_hom M s f).1 (cat_comp g.1 K) := idpath.

  (** [f[w · s] · ŭ = ŭ · f[s]]. *)
  Lemma ty_subst_hom_restr {Δ Δ' : C} (w : hom Δ' Δ) (s : hom Δ Γ)
    : cat_comp (ty_subst_hom M (cat_comp w s) f).1 (pi_restr M w s (A := A))
      = cat_comp (pi_restr M w s (A := A')) (ty_subst_hom M s f).1.
  Proof.
    apply (weaken_cancel M s A).
    - refine (assoc' _ _ _ @ ap (cat_comp _) (pi_restr_p M w s) @ assoc _ _ _ @ _).
      refine (ap (fun v => cat_comp v w) (ty_subst_hom M (cat_comp w s) f).2 @ _).
      refine ((pi_restr_p M w s)^ @ _).
      exact (ap (cat_comp _) (ty_subst_hom M s f).2^ @ assoc _ _ _).
    - refine (assoc' _ _ _ @ ap (cat_comp _) (pi_restr_weaken M w s) @ _).
      refine (ty_subst_hom_weaken M _ f @ _).
      refine (ap (fun v => cat_comp v f.1) (pi_restr_weaken M w s)^ @ assoc' _ _ _ @ _).
      exact (ap (cat_comp _) (ty_subst_hom_weaken M s f)^ @ assoc _ _ _).
  Qed.

  (** Moving commutes with substitution. *)
  Lemma pi_transfer_restr {Δ Δ' : C} (w : hom Δ' Δ) (s : hom Δ Γ)
    (g : ExtOver M (cwf_weaken M s A) B)
    : pi_transfer (cat_comp w s) (ext_over_restr M B w s g)
      = ext_over_restr M B' w s (pi_transfer s g).
  Proof.
    apply path_ext_over. cbn.
    refine (ap (cat_comp _) (assoc' _ _ _) @ assoc _ _ _ @ _).
    refine (ap (fun v => cat_comp v _) (ty_subst_hom_restr w s) @ assoc' _ _ _).
  Qed.

  (** The family on the terms of [Π(A, B)[s]]. *)
  Definition pi_transfer_tm (Δ : C) (s : hom Δ Γ)
    : Tm (Δ; ty_subst Ty s (pi_ty P A B)) -> Tm (Δ; ty_subst Ty s (pi_ty P A' B'))
    := fun c => (pi_tm_map M P B' s)^-1 (pi_transfer s (pi_tm_map M P B s c)).

  Example pi_transfer_tm_map (Δ : C) (s : hom Δ Γ) (c : Tm (Δ; ty_subst Ty s (pi_ty P A B)))
    : pi_tm_map M P B' s (pi_transfer_tm Δ s c) = pi_transfer s (pi_tm_map M P B s c)
    := eisretr _ _.

  Theorem isnattm_pi_transfer : IsNatTm M pi_transfer_tm.
  Proof.
    intros Δ Δ' s u c c' ea.
    apply (pi_tm_map_subst_inv M P B' u s).
    refine (eisretr _ _ @ _ @ ap (ext_over_restr M B' u s) (eisretr _ _)^).
    exact (ap (pi_transfer _) (pi_tm_map_subst M P B u s c c' ea) @ pi_transfer_restr u s _).
  Qed.

End Transfer.

(** Moving along [K] and then back along [K'] is the identity when [f' · f = 1] and
    [K · K' = 1]. *)
Lemma pi_transfer_twice `{Funext} {C : PreCategory} (M : CwF C) {Γ : C}
  {A A' : cwf_ty M Γ} {B : cwf_ty M (cwf_ext M Γ A)} {B' : cwf_ty M (cwf_ext M Γ A')}
  (h : ty_hom M Γ A A') (f : ty_hom M Γ A' A) (hf : cat_comp f.1 h.1 = cat_id _)
  (K : hom (cwf_ext M (cwf_ext M Γ A) B) (cwf_ext M (cwf_ext M Γ A') B'))
  (hK : cat_comp K (cwf_p M _ B') = cat_comp (cwf_p M _ B) h.1)
  (f' : ty_hom M Γ A A') (hff : cat_comp f'.1 f.1 = cat_id _)
  (K' : hom (cwf_ext M (cwf_ext M Γ A') B') (cwf_ext M (cwf_ext M Γ A) B))
  (hK' : cat_comp K' (cwf_p M _ B) = cat_comp (cwf_p M _ B') f.1)
  (hKK : cat_comp K K' = cat_id _)
  {Δ : C} (s : hom Δ Γ) (g : ExtOver M (cwf_weaken M s A) B)
  : pi_transfer M f f' hff K' hK' s (pi_transfer M h f hf K hK s g) = g.
Proof.
  apply path_ext_over. cbn.
  assert (e : cat_comp (ty_subst_hom M s f').1 (ty_subst_hom M s f).1 = cat_id _).
  { refine (ap pr1 (ty_subst_hom_comp M s f' f)^ @ _).
    refine (ap (fun v => (ty_subst_hom M s v).1) (path_ext_over M (ty_comp M Γ f' f) (ty_id M Γ A) hff) @ _).
    exact (ap pr1 (ty_subst_hom_id M s A)). }
  refine (ap (cat_comp _) (assoc' _ _ _) @ assoc _ _ _ @ ap (fun v => cat_comp v _) e @ _).
  refine (id_left _ @ assoc' _ _ _ @ ap (cat_comp g.1) hKK @ id_right _).
Qed.

Section PiIso.

  Context `{Funext} {C : PreCategory} (M : CwF C) (P : PiStr M) {Γ : C}.

  Local Notation Ty := (cwf_ty M).

  (** * 2. The isomorphism of Π-types *)

  Context {A A' : Ty Γ} {B : Ty (cwf_ext M Γ A)} {B' : Ty (cwf_ext M Γ A')}
    (i : Iso (C := ty_precategory M Γ) A A')
    (K : hom (cwf_ext M (cwf_ext M Γ A) B) (cwf_ext M (cwf_ext M Γ A') B'))
    (K' : hom (cwf_ext M (cwf_ext M Γ A') B') (cwf_ext M (cwf_ext M Γ A) B))
    (hKK' : cat_comp K K' = cat_id _) (hK'K : cat_comp K' K = cat_id _)
    (hK : cat_comp K (cwf_p M _ B') = cat_comp (cwf_p M _ B) (iso_mor i).1).

  Local Notation i' := (iso_inv (iso_is_iso i)).

  Lemma iso_sect_mor : cat_comp (iso_mor i).1 i'.1 = cat_id _.
  Proof. exact (ap pr1 (iso_sect (iso_is_iso i))). Qed.

  Lemma iso_retr_mor : cat_comp i'.1 (iso_mor i).1 = cat_id _.
  Proof. exact (ap pr1 (iso_retr (iso_is_iso i))). Qed.

  (** [K' · p = p · i⁻¹]. *)
  Lemma pi_iso_ext_p' : cat_comp K' (cwf_p M _ B) = cat_comp (cwf_p M _ B') i'.1.
  Proof.
    refine ((id_right _)^ @ ap (cat_comp _) iso_sect_mor^ @ assoc _ _ _ @ _).
    refine (ap (fun v => cat_comp v _) (assoc' _ _ _ @ ap (cat_comp K') hK^ @ assoc _ _ _) @ _).
    exact (ap (fun v => cat_comp (cat_comp v _) _) hK'K @ ap (fun v => cat_comp v _) (id_left _)).
  Qed.

  (** [Π(A, B) ≅ Π(A', B')], moving the maps of terms by [g ↦ i⁻¹[s] · g · K]. *)
  Definition pi_iso_ext : Iso (C := ty_precategory M Γ) (pi_ty P A B) (pi_ty P A' B').
  Proof.
    snapply (ty_iso_of_nat M (pi_transfer_tm M P (iso_mor i) i' iso_retr_mor K hK)
               (pi_transfer_tm M P i' (iso_mor i) iso_sect_mor K' pi_iso_ext_p')).
    - exact (isnattm_pi_transfer M P _ _ _ _ _).
    - exact (isnattm_pi_transfer M P _ _ _ _ _).
    - intros Δ s c. apply (equiv_inj (pi_tm_map M P B s)).
      refine (eisretr _ _ @ ap (pi_transfer M _ _ _ _ _ s) (eisretr _ _) @ _).
      exact (pi_transfer_twice M _ _ _ _ _ _ iso_sect_mor _ _ hKK' s _).
    - intros Δ s c. apply (equiv_inj (pi_tm_map M P B' s)).
      refine (eisretr _ _ @ ap (pi_transfer M _ _ _ _ _ s) (eisretr _ _) @ _).
      exact (pi_transfer_twice M _ _ _ _ _ _ iso_retr_mor _ _ hK'K s _).
  Defined. (* data: its maps are used *)

  Example pi_iso_ext_mor
    : iso_mor pi_iso_ext = ty_hom_of_nat M (pi_transfer_tm M P (iso_mor i) i' iso_retr_mor K hK)
    := idpath.

  (** On the maps of the terms, [pi_iso_ext] is [g ↦ i⁻¹[s] · g · K]. *)
  Theorem pi_iso_ext_map {Δ : C} (s : hom Δ Γ) (c : cwf_tm M (Δ; ty_subst Ty s (pi_ty P A B)))
    : (pi_tm_map M P B' s (tm_along M Δ (ty_subst_hom M s (iso_mor pi_iso_ext)) c)).1
      = cat_comp (ty_subst_hom M s i').1 (cat_comp (pi_tm_map M P B s c).1 K).
  Proof.
    exact (ap (fun t => (pi_tm_map M P B' s t).1)
             (ty_hom_of_nat_act M _ (isnattm_pi_transfer M P _ _ _ _ _) s c)
           @ ap pr1 (eisretr _ _)).
  Qed.

End PiIso.

(** The identity of a Π-type, moved along the identities, is an isomorphism of it with itself. *)
Example pi_iso_ext_id `{Funext} {C : PreCategory} (M : CwF C) (P : PiStr M) {Γ : C}
  (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A))
  : Iso (C := ty_precategory M Γ) (pi_ty P A B) (pi_ty P A B)
  := pi_iso_ext M P (iso_id (C := ty_precategory M Γ) A) (cat_id _) (cat_id _) (id_left _) (id_left _)
       (id_left _ @ (id_right _)^).
