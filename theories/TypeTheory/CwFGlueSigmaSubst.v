(** The glued Σ-type is stable under substitution. For a pseudo
    cwf-morphism [Q : N -> M], the weakening of [Gl(Q)] along
    [m = (u, v)] has parts [u⁺] and [v⁺] ([glue_weaken_m],
    [glue_weaken_n]), so [u⁺ · φ⁺ = φ'⁺ · F(v⁺)] ([glue_weaken_plus]).
    A map into [F(X'.T[v])] is determined by its composites with [F(p)]
    and [F(v⁺)] ([glue_fweaken_cancel]), since [F(v⁺) · ρ = ρ · θ⁻¹ ·
    (Fv)⁺] ([CwFPseudoWeaken.pm_weaken_rho]) and the weakening square of
    [M] is a pullback. Two glued types are equal when their parts are and
    their maps [φ⁺] agree along those paths ([path_glue_ty_plus]). With
    the naturality of the comprehension isomorphisms of Σ-types
    ([CwFSigmaExtSubst]), [Σ(z, z₂)[m] = Σ(z[m], z₂[m⁺])]
    ([glue_sig_subst]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules.

    Contents:
    1. The glued weakening
    2. Maps into the image of a comprehension
    3. Glued types equal by their φ⁺
    4. Substitution of the glued Σ-type

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso FullyFaithful Comma.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFTypeCat CwFTySubst CwFPseudoMor
  CwFMorPseudo CwFPseudoWeaken CwFSigma CwFSigmaExt CwFSigmaExtSubst CwFGlueTy CwFGlueLift
  CwFGlueExt CwFGlue CwFGluePb CwFGlueSigmaTy.

(** A map with a section on the right cancels. *)
Lemma cancel_sect_r {C : PreCategory} {a b c : C} (j : hom b c) (j' : hom c b)
  (h : cat_comp j j' = cat_id b) (l l' : hom a b) (e : cat_comp l j = cat_comp l' j)
  : l = l'.
Proof.
  refine ((id_right l)^ @ ap (cat_comp l) h^ @ assoc _ _ _ @ _).
  exact (ap (fun w => cat_comp w j') e @ assoc' _ _ _ @ ap (cat_comp l') h @ id_right l').
Qed.

Section GlueSigmaSubst.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TyN := (cwf_ty N).
  Local Notation tymor Γ e := (iso_mor (idtoiso (C := ty_precategory M Γ) e)).
  Local Notation tymorN X e := (iso_mor (idtoiso (C := ty_precategory N X) e)).
  Local Notation plus x z := (glue_plus P x.2.2 z.1 z.2.1 z.2.2).

  (** * 1. The glued weakening *)

  Lemma glue_weaken_m {x y : glue_ctx P} (m : hom y x) (z : GlueTy P x)
    : fst (cwf_weaken (cwf_glue P) m z).1 = cwf_weaken M (fst m.1) z.1.
  Proof.
    pose proof (cm_weaken (cwf_glue_pr_m P) m z) as e. cbn in e.
    exact ((id_right _)^ @ e @ id_left _ @ id_left _).
  Qed.

  Lemma glue_weaken_n {x y : glue_ctx P} (m : hom y x) (z : GlueTy P x)
    : snd (cwf_weaken (cwf_glue P) m z).1 = cwf_weaken N (snd m.1) z.2.1.
  Proof.
    pose proof (cm_weaken (cwf_glue_pr_n P) m z) as e. cbn in e.
    exact ((id_right _)^ @ e @ id_left _ @ id_left _).
  Qed.

  (** [u⁺ · φ⁺ = φ'⁺ · F(v⁺)]. *)
  Theorem glue_weaken_plus {x y : glue_ctx P} (m : hom y x) (z : GlueTy P x)
    : cat_comp (cwf_weaken M (fst m.1) z.1) (plus x z)
      = cat_comp (plus y (cwf_glue_subst P m z)) (fmor F (cwf_weaken N (snd m.1) z.2.1)).
  Proof.
    refine (ap (fun w => cat_comp w _) (glue_weaken_m m z)^ @ _).
    refine ((cwf_weaken (cwf_glue P) m z).2 @ _).
    exact (ap (fun w => cat_comp _ (fmor F w)) (glue_weaken_n m z)).
  Qed.

  (** * 2. Maps into the image of a comprehension *)

  (** A map into [F(X'.T[v])] is determined by its composites with [F(p)] and [F(v⁺)]. *)
  Theorem glue_fweaken_cancel {X X' : D} (v : hom X' X) (T : TyN X) {Δ : C}
    (l l' : hom Δ (F (cwf_ext N X' (ty_subst TyN v T))))
    (e : cat_comp l (fmor F (cwf_p N X' _)) = cat_comp l' (fmor F (cwf_p N X' _)))
    (e' : cat_comp l (fmor F (cwf_weaken N v T)) = cat_comp l' (fmor F (cwf_weaken N v T)))
    : l = l'.
  Proof.
    set (θ := pm_theta P v T).
    apply (cancel_sect_r _ _ (iso_sect (iso_is_iso (pm_rho P X' (ty_subst TyN v T))))).
    apply (cancel_sect_r _ (iso_mor θ).1 (ap pr1 (iso_retr (iso_is_iso θ)))).
    apply (weaken_cancel M (fmor F v) (pm_ty P T)).
    - refine (assoc' _ _ _ @ ap (cat_comp _) (iso_inv (iso_is_iso θ)).2 @ _).
      refine (assoc' _ _ _ @ ap (cat_comp l) (pm_rho_p P _ _) @ e @ _).
      refine (_ @ (assoc' _ _ _ @ ap (cat_comp _) (iso_inv (iso_is_iso θ)).2)^).
      exact (ap (cat_comp l') (pm_rho_p P _ _)^ @ assoc _ _ _).
    - pose proof (@pm_weaken_rho _ _ _ _ _ P (pcm_coh _ _ P) _ _ v T) as wr.
      pose (k := fun l0 : hom Δ (F (cwf_ext N X' (ty_subst TyN v T))) =>
                   assoc' _ _ _ @ assoc' _ _ _ @ ap (cat_comp l0) (assoc _ _ _ @ wr^)
                   @ assoc _ _ _).
      exact (k l @ ap (fun w => cat_comp w _) e' @ (k l')^).
  Qed.

  (** * 3. Glued types equal by their φ⁺ *)

  Theorem path_glue_ty_plus {x : glue_ctx P} (w w' : GlueTy P x) (a : w.1 = w'.1)
    (b : w.2.1 = w'.2.1)
    (c : cat_comp (tymor x.1 a).1 (plus x w') = cat_comp (plus x w) (fmor F (tymorN x.2.1 b).1))
    : w = w'.
  Proof.
    destruct w as [A [B ψ]], w' as [A' [B' ψ']]; cbn in *. destruct a, b.
    apply (ap (fun t => (A; (B; t)))). apply path_iso. apply path_ext_over.
    apply (gpb_unique (glue_ext_pb P x.2.2 _ B (iso_id (C := ty_precategory M x.1) _))).
    - exact ((iso_mor ψ).2 @ (iso_mor ψ').2^).
    - refine ((glue_plus_iso P x.2.2 A B ψ)^ @ _ @ glue_plus_iso P x.2.2 A B ψ').
      refine ((id_right _)^ @ ap (cat_comp _) (fmor_id F _)^ @ c^ @ id_left _).
  Qed.

  (** * 4. Substitution of the glued Σ-type *)

  Context (SM : SigmaStr M) (SN : SigmaStr N) {x y : glue_ctx P} (m : hom y x)
    (z : GlueTy P x) (z₂ : GlueTy P (cwf_glue_ext P x z)).

  Local Notation wk := (cwf_weaken (cwf_glue P) m z).

  (** [Σ(A, A₂)[u] = Σ(A[u], A₂[u⁺])]. *)
  Definition glue_sig_subst_m
    : ty_subst TyM (fst m.1) (sig_ty SM z.1 z₂.1)
      = sig_ty SM (ty_subst TyM (fst m.1) z.1) (ty_subst TyM (fst wk.1) z₂.1)
    := sig_ty_subst _ SM _ _ (fst m.1) z.1 z₂.1
       @ ap (fun w => sig_ty SM (ty_subst TyM (fst m.1) z.1) (ty_subst TyM w z₂.1))
            (glue_weaken_m m z)^.

  Definition glue_sig_subst_n
    : ty_subst TyN (snd m.1) (sig_ty SN z.2.1 z₂.2.1)
      = sig_ty SN (ty_subst TyN (snd m.1) z.2.1) (ty_subst TyN (snd wk.1) z₂.2.1)
    := sig_ty_subst _ SN _ _ (snd m.1) z.2.1 z₂.2.1
       @ ap (fun w => sig_ty SN (ty_subst TyN (snd m.1) z.2.1) (ty_subst TyN w z₂.2.1))
            (glue_weaken_n m z)^.

  (** [Σ(z, z₂)[m] = Σ(z[m], z₂[m⁺])], by comparing [φ⁺] after [F(p)] and [F(v⁺)]. *)
  Example glue_sig_subst_m_weaken (h : fst wk.1 = cwf_weaken M (fst m.1) z.1)
    : glue_sig_subst_m
      = sig_ty_subst _ SM _ _ (fst m.1) z.1 z₂.1
        @ ap (fun w => sig_ty SM (ty_subst TyM (fst m.1) z.1) (ty_subst TyM w z₂.1)) h^
    := ap (fun h' => _ @ ap _ h'^) (path_ishprop _ h).

  Theorem glue_sig_subst
    : cwf_glue_subst P m (glue_sig_ty P SM SN z z₂)
      = glue_sig_ty P SM SN (cwf_glue_subst P m z) (cwf_glue_subst P wk z₂).
  Proof.
    refine (path_glue_ty_plus (cwf_glue_subst P m (glue_sig_ty P SM SN z z₂))
              (glue_sig_ty P SM SN (cwf_glue_subst P m z) (cwf_glue_subst P wk z₂))
              glue_sig_subst_m glue_sig_subst_n _).
    assert (eT : forall (X0 Y0 : TyN y.2.1) (e0 : X0 = Y0),
               cat_comp (tymorN y.2.1 e0^).1 (tymorN y.2.1 e0).1 = cat_id _).
    { intros X0 Y0 e0. destruct e0. exact (id_left _). }
    assert (E0 : cat_comp (cat_comp (tymor y.1 glue_sig_subst_m).1
                             (plus y (glue_sig_ty P SM SN (cwf_glue_subst P m z)
                                        (cwf_glue_subst P wk z₂))))
                   (fmor F (tymorN y.2.1 glue_sig_subst_n^).1)
                 = plus y (cwf_glue_subst P m (glue_sig_ty P SM SN z z₂))).
    2: { refine ((id_right _)^ @ ap (cat_comp _) ((fmor_id F _)^
                   @ ap (fmor F) (eT _ _ glue_sig_subst_n)^ @ fmor_comp F _ _)
                 @ assoc _ _ _ @ ap (fun w => cat_comp w _) E0). }
    apply (glue_fweaken_cancel (snd m.1) (sig_ty SN z.2.1 z₂.2.1)).
    - exact (assoc' _ _ _ @ ap (cat_comp _) ((fmor_comp F _ _)^
               @ ap (fmor F) (tymorN y.2.1 glue_sig_subst_n^).2)
             @ assoc' _ _ _ @ ap (cat_comp _) (glue_plus_p P _ _ _ _)^ @ assoc _ _ _
             @ ap (fun w => cat_comp w _) (tymor y.1 glue_sig_subst_m).2 @ glue_plus_p P _ _ _ _).
    - refine (_ @ glue_weaken_plus m (glue_sig_ty P SM SN z z₂)).
      change (plus x (glue_sig_ty P SM SN z z₂))
        with (glue_plus P x.2.2 (sig_ty SM z.1 z₂.1) (glue_sig_n P SN z z₂)
                (glue_sig_iso P SM SN z z₂)).
      rewrite (glue_sig_plus P SM SN z z₂).
      change (plus y (glue_sig_ty P SM SN (cwf_glue_subst P m z) (cwf_glue_subst P wk z₂)))
        with (glue_plus P y.2.2 (sig_ty SM (cwf_glue_subst P m z).1 (cwf_glue_subst P wk z₂).1)
                (glue_sig_n P SN (cwf_glue_subst P m z) (cwf_glue_subst P wk z₂))
                (glue_sig_iso P SM SN (cwf_glue_subst P m z) (cwf_glue_subst P wk z₂))).
      rewrite (glue_sig_plus P SM SN (cwf_glue_subst P m z) (cwf_glue_subst P wk z₂)).
      pose proof (glue_weaken_plus wk z₂) as Wz.
      pose proof (sext_to_weaken_along N SN (snd m.1) z.2.1 z₂.2.1 (glue_weaken_n m z)^) as St.
      change ((sig_ty_subst N SN _ _ (snd m.1) z.2.1 z₂.2.1
               @ ap (fun w' => sig_ty SN (ty_subst TyN (snd m.1) z.2.1) (ty_subst TyN w' z₂.2.1))
                    (glue_weaken_n m z)^)) with glue_sig_subst_n in St.
      pose proof (sext_from_weaken_along M SM (fst m.1) z.1 z₂.1 (glue_weaken_m m z)^) as Sf.
      change ((sig_ty_subst M SM _ _ (fst m.1) z.1 z₂.1
               @ ap (fun w' => sig_ty SM (ty_subst TyM (fst m.1) z.1) (ty_subst TyM w' z₂.1))
                    (glue_weaken_m m z)^)) with glue_sig_subst_m in Sf.
      (* [St] in [N], then [φ⁺] of [z₂] under the glued weakening, then [Sf] in [M]. *)
      refine (assoc' _ _ _ @ ap (cat_comp _) (fmor_comp F _ _)^ @ assoc' _ _ _ @ _).
      refine (ap (cat_comp _) (assoc' _ _ _ @ ap (cat_comp _) (assoc' _ _ _
                @ ap (cat_comp _) ((fmor_comp F _ _)^ @ ap (fmor F) St @ fmor_comp F _ _)
                @ assoc _ _ _ @ ap (fun w => cat_comp w _) Wz^ @ assoc' _ _ _) @ assoc _ _ _)
              @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w _) Sf @ assoc' _ _ _).
  Qed.

End GlueSigmaSubst.
