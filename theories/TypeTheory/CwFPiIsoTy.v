(** Π-types respect isomorphisms of types. In a category with families
    with a Π-structure, an isomorphism [i : A ≅ A'] of types over [Γ]
    and an isomorphism [j : B ≅ B'[i⁺]] of types over [Γ.A] give
    [Π(A, B) ≅ Π(A', B')] ([pi_iso]). The isomorphism of comprehensions
    that [CwFPiIso.pi_iso_ext] asks for is [K = j · i⁺ : Γ.A.B -> Γ.A'.B']
    ([pi_iso_fwd]), with inverse [r · j⁻¹] ([pi_iso_bwd]), [r] the map
    [Γ.A'.B' -> Γ.A.B'[i]] over [i⁻¹] with [r · i⁺ = 1]
    ([pi_iso_restr]). On the maps [g : Δ.A[s] -> Γ.A.B] of the terms of
    [Π(A, B)[s]] ([CwFPiMaps.pi_tm_map]) it is [g ↦ i⁻¹[s] · g · j · i⁺]
    ([pi_iso_map]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules:
    the glued Π-type's isomorphism is built from [ψ] on the domain and on
    the codomain by this construction.

    Contents:
    1. From isomorphisms of the domains and of the codomains

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFTypeCat CwFTySubst CwFPi CwFTyHomTm
  CwFPiMaps CwFPiIso.

Section PiIsoTy.

  Context `{Funext} {C : PreCategory} (M : CwF C) (P : PiStr M) {Γ : C}.

  Local Notation Ty := (cwf_ty M).

  (** * 1. From isomorphisms of the domains and of the codomains *)

  Context {A A' : Ty Γ} {B : Ty (cwf_ext M Γ A)} {B' : Ty (cwf_ext M Γ A')}
    (i : Iso (C := ty_precategory M Γ) A A')
    (j : Iso (C := ty_precategory M (cwf_ext M Γ A)) B (ty_subst Ty (iso_mor i).1 B')).

  Local Notation i' := (iso_inv (iso_is_iso i)).
  Local Notation j' := (iso_inv (iso_is_iso j)).
  Local Notation ip := (cwf_weaken M (iso_mor i).1 B').

  (** [K = j · i⁺ : Γ.A.B -> Γ.A'.B']. *)
  Definition pi_iso_fwd : hom (cwf_ext M (cwf_ext M Γ A) B) (cwf_ext M (cwf_ext M Γ A') B')
    := cat_comp (iso_mor j).1 ip.

  Example pi_iso_fwd_mor : pi_iso_fwd = cat_comp (iso_mor j).1 ip := idpath.

  Lemma pi_iso_fwd_p
    : cat_comp pi_iso_fwd (cwf_p M _ B') = cat_comp (cwf_p M _ B) (iso_mor i).1.
  Proof.
    refine (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_weaken M _ B') @ assoc _ _ _ @ _).
    exact (ap (fun v => cat_comp v _) (iso_mor j).2).
  Qed.

  (** [r : Γ.A'.B' -> Γ.A.B'[i]], the map over [i⁻¹] with [r · i⁺ = 1]. *)
  Definition pi_iso_restr
    : ExtOver M (cat_comp (cwf_p M _ B') i'.1) (ty_subst Ty (iso_mor i).1 B')
    := ext_over_restrict M (iso_mor i).1 B'
         (cat_id _; id_left _ @ (id_right _)^ @ ap (cat_comp _) (iso_retr_mor M i)^
                    @ assoc _ _ _).

  Lemma pi_iso_restr_weaken : cat_comp pi_iso_restr.1 ip = cat_id _.
  Proof. exact (ext_over_restrict_weaken M _ B' _). Qed.

  Lemma pi_iso_weaken_restr : cat_comp ip pi_iso_restr.1 = cat_id _.
  Proof.
    apply (weaken_cancel M (iso_mor i).1 B').
    - refine (assoc' _ _ _ @ ap (cat_comp ip) pi_iso_restr.2 @ assoc _ _ _ @ _).
      refine (ap (fun v => cat_comp v _) (cwf_p_weaken M _ B') @ assoc' _ _ _ @ _).
      exact (ap (cat_comp _) (iso_sect_mor M i) @ id_right _ @ (id_left _)^).
    - refine (assoc' _ _ _ @ ap (cat_comp ip) pi_iso_restr_weaken @ id_right _ @ _).
      exact (id_left _)^.
  Qed.

  (** [K' = r · j⁻¹]. *)
  Definition pi_iso_bwd : hom (cwf_ext M (cwf_ext M Γ A') B') (cwf_ext M (cwf_ext M Γ A) B)
    := cat_comp pi_iso_restr.1 j'.1.

  Example pi_iso_bwd_mor : pi_iso_bwd = cat_comp pi_iso_restr.1 j'.1 := idpath.

  Lemma pi_iso_fwd_bwd : cat_comp pi_iso_fwd pi_iso_bwd = cat_id _.
  Proof.
    refine (assoc' _ _ _ @ ap (cat_comp _) (assoc _ _ _ @ ap (fun v => cat_comp v _)
                                               pi_iso_weaken_restr @ id_left _) @ _).
    exact (ap pr1 (iso_sect (iso_is_iso j))).
  Qed.

  Lemma pi_iso_bwd_fwd : cat_comp pi_iso_bwd pi_iso_fwd = cat_id _.
  Proof.
    refine (assoc' _ _ _ @ ap (cat_comp _) (assoc _ _ _) @ _).
    refine (ap (fun v => cat_comp _ (cat_comp v ip)) (ap pr1 (iso_retr (iso_is_iso j))) @ _).
    exact (ap (cat_comp _) (id_left _) @ pi_iso_restr_weaken).
  Qed.

  (** [Π(A, B) ≅ Π(A', B')] from [i : A ≅ A'] and [j : B ≅ B'[i]]. *)
  Definition pi_iso : Iso (C := ty_precategory M Γ) (pi_ty P A B) (pi_ty P A' B')
    := pi_iso_ext M P i pi_iso_fwd pi_iso_bwd pi_iso_fwd_bwd pi_iso_bwd_fwd pi_iso_fwd_p.

  Example pi_iso_mor
    : iso_mor pi_iso
      = ty_hom_of_nat M (pi_transfer_tm M P (iso_mor i) i' (iso_retr_mor M i) pi_iso_fwd
                           pi_iso_fwd_p)
    := idpath.

  (** On the maps of the terms it is [g ↦ i⁻¹[s] · g · j · i⁺]. *)
  Corollary pi_iso_map {Δ : C} (s : hom Δ Γ)
    (c : cwf_tm M (Δ; ty_subst Ty s (pi_ty P A B)))
    : (pi_tm_map M P B' s (tm_along M Δ (ty_subst_hom M s (iso_mor pi_iso)) c)).1
      = cat_comp (ty_subst_hom M s i').1
          (cat_comp (pi_tm_map M P B s c).1 (cat_comp (iso_mor j).1 ip)).
  Proof. exact (pi_iso_ext_map M P i _ _ _ _ _ s c). Qed.

End PiIsoTy.
