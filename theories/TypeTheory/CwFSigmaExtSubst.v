(** The comprehension isomorphism of Σ-types, natural in substitution.
    In a cwf with a Σ-structure, for [s : Δ -> Γ], the isomorphism
    [⟨p · p, ⟨q[p], q⟩⟩ : Γ.A.B ≅ Γ.Σ(A, B)] of [CwFSigmaExt] commutes
    with weakening: its instance at [A[s]], [B[s⁺]], followed by the
    morphism of [Σ(A[s], B[s⁺]) = Σ(A, B)[s]] and the weakening [s⁺] of
    [Σ(A, B)], is [s⁺⁺ : Δ.A[s].B[s⁺] -> Γ.A.B] followed by the
    isomorphism at [A], [B] ([sext_to_weaken]); likewise for the inverse
    [⟨⟨p, fst q⟩, snd q⟩] ([sext_from_weaken]).

    Original, over the comprehension isomorphism of Castellan,
    Clairambault and Dybjer, "Categories with families: unityped, simply
    typed, dependently typed", arXiv 1904.00827v2, page 36.

    Both are also stated along any map equal to the weakening
    ([sext_to_weaken_along], [sext_from_weaken_along]).

    Contents:
    1. The isomorphism and weakening
    2. Its inverse and weakening
    3. Along a map equal to the weakening

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import NaturalModelCwF CwF CwFWeaken CwFTypeCat CwFTySubst
  CwFSigma CwFSigmaTotal CwFSigmaExt CwFPiEval.

Section SigmaExtSubst.

  Context `{Funext} {C : PreCategory} (M : CwF C) (S : SigmaStr M).

  Local Notation Ty := (cwf_ty M).
  Local Notation tymor Δ e := (iso_mor (idtoiso (C := ty_precategory M Δ) e)).

  Context {Γ Δ : C} (s : hom Δ Γ) (A : Ty Γ) (B : Ty (cwf_ext M Γ A)).

  Local Notation sA := (ty_subst Ty s A).
  Local Notation sB := (ty_subst Ty (cwf_weaken M s A) B).
  Local Notation e := (sig_ty_subst _ S Γ Δ s A B).

  (** * 1. The isomorphism and weakening *)

  Theorem sext_to_weaken
    : cat_comp (sext_to M S sA sB) (cat_comp (tymor Δ e^).1 (cwf_weaken M s (sig_ty S A B)))
      = cat_comp (cwf_weaken M (cwf_weaken M s A) B) (sext_to M S A B).
  Proof.
    assert (ep : cat_comp (sext_pp M sA sB) s
                 = cat_comp (cwf_weaken M (cwf_weaken M s A) B) (sext_pp M A B)).
    { change (sext_pp M A B) with (cat_comp (cwf_p M _ B) (cwf_p M Γ A)).
      change (sext_pp M sA sB) with (cat_comp (cwf_p M _ sB) (cwf_p M Δ sA)).
      refine (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_weaken M s A)^ @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w _) (cwf_p_weaken M _ B)^ @ assoc' _ _ _). }
    apply (path_cwf_ext M).
    - refine (assoc' _ _ _ @ ap (cat_comp _) (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_weaken M _ _)
                @ assoc _ _ _ @ ap (fun w => cat_comp w s) (tymor Δ e^).2)
              @ assoc _ _ _ @ ap (fun w => cat_comp w s) (cwf_p_pair M _ _) @ _).
      refine (ep @ _ @ assoc _ _ _). exact (ap (cat_comp _) (cwf_p_pair M _ _))^.
    - (* Both terms are pairs; compare their indices and components. *)
      refine (cwf_ext_tm_comp M _ _
              @ ap (total_tm_fmor M _) (cwf_ext_tm_weaken_comp M s _ _ @ tymor_ext_tm M e^)
              @ (cwf_ext_tm_subst M _)^ @ sext_to_tm M S sA sB @ _).
      refine (_ @ (ap (total_tm_fmor M _) (sext_to_tm M S A B)^ @ (cwf_ext_tm_comp M _ _)^)).
      refine (_ @ (sig_total_subst M S _ _ _)^).
      srapply sig_total_path.
      + exact ((sig_idx_at_comp M A B _ s)^ @ ap (sig_idx_at M A B) ep
               @ sig_idx_at_comp M A B _ _).
      + change (cwf_ext_tm M (cwf_p M _ sB)
                = total_tm_fmor M (cwf_weaken M (cwf_weaken M s A) B) (cwf_ext_tm M (cwf_p M _ B))).
        refine ((cwf_ext_tm_weaken_comp M s A _)^ @ ap (cwf_ext_tm M) (cwf_p_weaken M _ B)^
                @ cwf_ext_tm_comp M _ _).
      + refine ((sext_q_el M sA sB)^ @ _ @ (pairs_subst_snd M _ (sext_pairs M A B))^).
        refine (_ @ ap (total_tm_fmor M _) (sext_q_el M A B)).
        exact ((cwf_ext_tm_weaken M _ B)^ @ cwf_ext_tm_subst M _).
  Qed.

  (** * 2. Its inverse and weakening *)

  Theorem sext_from_weaken
    : cat_comp (tymor Δ e).1 (cat_comp (sext_from M S sA sB) (cwf_weaken M (cwf_weaken M s A) B))
      = cat_comp (cwf_weaken M s (sig_ty S A B)) (sext_from M S A B).
  Proof.
    assert (eT : forall (X Y : Ty Δ) (e0 : X = Y),
               cat_comp (tymor Δ e0).1 (tymor Δ e0^).1 = cat_id _).
    { intros X Y e0. destruct e0. exact (id_left _). }
    refine ((id_right _)^ @ ap (cat_comp _) (sext_to_from M S A B)^ @ _).
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _)
              (assoc' _ _ _ @ ap (cat_comp _) (assoc' _ _ _ @ ap (cat_comp _) sext_to_weaken^))
            @ _).
    refine (ap (fun w => cat_comp (cat_comp _ w) _)
              (assoc _ _ _ @ ap (fun w => cat_comp w _) (sext_from_to M S sA sB) @ id_left _) @ _).
    exact (ap (fun w => cat_comp w _) (assoc _ _ _ @ ap (fun w => cat_comp w _) (eT _ _ e)
                                       @ id_left _)).
  Qed.

  (** * 3. Along a map equal to the weakening *)

  Corollary sext_to_weaken_along {w : hom (cwf_ext M Δ sA) (cwf_ext M Γ A)}
    (ew : cwf_weaken M s A = w)
    : cat_comp (sext_to M S sA (ty_subst Ty w B))
        (cat_comp (tymor Δ (e @ ap (fun w' => sig_ty S sA (ty_subst Ty w' B)) ew)^).1
           (cwf_weaken M s (sig_ty S A B)))
      = cat_comp (cwf_weaken M w B) (sext_to M S A B).
  Proof. destruct ew. rewrite concat_p1. exact sext_to_weaken. Qed.

  Corollary sext_from_weaken_along {w : hom (cwf_ext M Δ sA) (cwf_ext M Γ A)}
    (ew : cwf_weaken M s A = w)
    : cat_comp (tymor Δ (e @ ap (fun w' => sig_ty S sA (ty_subst Ty w' B)) ew)).1
        (cat_comp (sext_from M S sA (ty_subst Ty w B)) (cwf_weaken M w B))
      = cat_comp (cwf_weaken M s (sig_ty S A B)) (sext_from M S A B).
  Proof. destruct ew. rewrite concat_p1. exact sext_from_weaken. Qed.

End SigmaExtSubst.
