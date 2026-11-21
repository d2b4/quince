(** The glued Π-type stable under substitution. For a pseudo
    cwf-morphism [Q : N -> M], both cwfs with Π-structures and [Q]
    preserving them stably by isomorphisms [i_{B,B₂}]
    ([PseudoPreservesPiStable]), a morphism [m = (u, v) : (Γ', X', φ') ->
    (Γ, X, φ)] of the glued cwf and glued types [z = (A, B, ψ)],
    [z₂ = (A₂, B₂, ψ₂)], the glued Π-type of [CwFGluePiTy] commutes with
    substitution: [Π(z, z₂)[m] = Π(z[m], z₂[m⁺])] ([glue_pi_ty_subst]).

    The glued weakening [m⁺] is first made [(u⁺, v⁺)] on the nose, by path
    induction on [CwFGlueSigmaSubst.glue_weaken_m] and [glue_weaken_n], as
    in [CwFGluePiSubstMap.glue_pi_hat_subst]. The two types and the two
    types of [N] agree by [pi_ty_subst]; the two isomorphisms are compared
    after [i_{B[v],B₂[v⁺]}[φ']], which cancels. On the left,
    [θ[φ'] · i'[φ'] = i[Fv][φ'] · K[φ']] by
    [CwFPseudoPiSubst.pm_pi_iso_subst], [i[φ]⁻¹[u]] and [i[Fv][φ']] meet
    across the square [u · φ = φ' · Fv] ([glue_subst_sq_nat]), and what is
    left is [glue_pi_hat_subst].

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules: the
    paper's glued [ψ_{Π(A,B)}] (section 4.4.1, page 22) is stable under
    substitution, which the paper uses without proof.

    Contents:
    1. Morphisms of types across the square of a glued morphism
    2. The glued Π-type under substitution

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso FullyFaithful.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFTypeCat CwFTySubst CwFTySubstLaws
  CwFPseudoMor CwFPi CwFPseudoPreserves CwFPseudoPiStable CwFPseudoPiIso CwFPseudoPiSubst
  CwFGlueTy CwFGlueExt CwFGlue CwFGlueSigmaSubst CwFGluePiTy CwFGluePiSubstMap CwFTyPaths.

(** * 1. Morphisms of types across the square of a glued morphism *)

Section Nat.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation tymor Γ e := (iso_mor (idtoiso (C := ty_precategory M Γ) e)).

  Context {x y : glue_ctx P} (m : hom y x).

  Local Notation u := (fst m.1).
  Local Notation v := (snd m.1).
  Local Notation φ := x.2.2.
  Local Notation φ' := y.2.2.

  (** [f[φ][u]] and [f[Fv][φ']] agree along [A[φ][u] = A[Fv][φ']], the path of
      [CwFGlueTy.glue_subst_path]. *)
  Lemma glue_subst_sq_nat {A A' : TyM (F x.2.1)} (f : ty_hom M (F x.2.1) A A')
    : ty_comp M y.1 (ty_subst_hom M u (ty_subst_hom M φ f))
        (tymor y.1 ((ty_subst_comp TyM u φ A')^ @ ap (fun w => ty_subst TyM w A') m.2
                    @ ty_subst_comp TyM φ' (fmor F v) A'))
      = ty_comp M y.1
          (tymor y.1 ((ty_subst_comp TyM u φ A)^ @ ap (fun w => ty_subst TyM w A) m.2
                      @ ty_subst_comp TyM φ' (fmor F v) A))
          (ty_subst_hom M φ' (ty_subst_hom M (fmor F v) f)).
  Proof.
    rewrite (ty_subst_hom_cat_comp_inv M u φ), (ty_subst_hom_cat_comp_inv M φ' (fmor F v)).
    rewrite (ty_subst_hom_along M m.2).
    rewrite !(ty_assoc M), !(tymor_pp_l M), !(tymor_pp M).
    apply (tymor_sandwich M).
  Qed.

End Nat.

(** * 2. The glued Π-type under substitution *)

Section GluePiSubst.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M)
    (QN : PiStr N) (QM : PiStr M) (h : PseudoPreservesPi P QN QM)
    (hs : PseudoPreservesPiStable h).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TyN := (cwf_ty N).
  Local Notation tymor Γ e := (iso_mor (idtoiso (C := ty_precategory M Γ) e)).

  Context {x y : glue_ctx P} (m : hom y x) (z : GlueTy P x) (z₂ : GlueTy P (cwf_glue_ext P x z)).

  Local Notation u := (fst m.1).
  Local Notation v := (snd m.1).
  Local Notation φ := x.2.2.
  Local Notation φ' := y.2.2.
  Local Notation K := (@pm_pi_cmp_iso _ _ _ _ _ P (pcm_coh _ _ P) QM _ _ v z.2.1 z₂.2.1).

  (** [Π(z, z₂)[m] = Π(z[m], z₂[m⁺])]. *)
  Theorem glue_pi_ty_subst
    : cwf_glue_subst P m (glue_pi_ty P QN QM h z z₂)
      = glue_pi_ty P QN QM h (cwf_glue_subst P m z)
          (cwf_glue_subst P (cwf_weaken (cwf_glue P) m z) z₂).
  Proof.
    pose proof (glue_pi_hat_subst P QM m z z₂) as G.
    pose proof (@pm_pi_iso_subst _ _ _ _ _ P (pcm_coh _ _ P) _ _ h hs _ _ v z.2.1 z₂.2.1) as I.
    (* Make the glued weakening's parts [u⁺] and [v⁺] on the nose. *)
    unfold glue_pi_subst_m, glue_pi_subst_n in G.
    set (ka := glue_weaken_m P m z) in G. set (kb := glue_weaken_n P m z) in G.
    clearbody ka kb.
    set (k := cwf_weaken (cwf_glue P) m z) in *. clearbody k.
    destruct k as [[a b] ek]. cbn in ka, kb.
    revert ek G. revert b kb. revert a ka. refine (paths_ind_r _ _ _). intros b kb.
    revert b kb. refine (paths_ind_r _ _ _). intros ek G.
    rewrite concat_p1 in G.
    change (ap _ 1) with (idpath (ty_subst TyM φ' (pi_ty QM (pm_ty P (ty_subst TyN v z.2.1))
                                                     (pm_ty_ext P (ty_subst TyN (cwf_weaken N v z.2.1) z₂.2.1)))))
      in G.
    rewrite (tymor_1_r M) in G.
    match goal with |- ?l = ?r =>
      refine (path_glue_ty P l r (pi_ty_subst M QM _ _ u z.1 z₂.1) (pi_ty_subst N QN _ _ v z.2.1 z₂.2.1) _)
    end.
    (* Compare after [i'[φ'] = i_{B[v],B₂[v⁺]}[φ']]; on the right it cancels. *)
    set (i' := ppi_iso h y.2.1 (ty_subst TyN v z.2.1) (ty_subst TyN (cwf_weaken N v z.2.1) z₂.2.1)).
    refine (cancel_sect_r (C := ty_precategory M y.1) _ _
              (iso_sect (iso_is_iso (functor_on_iso (ty_subst_functor M φ') i'))) _ _ _).
    match goal with |- _ = ?r => match type of G with _ = ?g => assert (R : r = g) end end.
    { unfold glue_pi_ty, glue_pi_iso, glue_pi_hat; cbn [iso_mor iso_comp pr1 pr2].
      refine (assoc' (A := ty_precategory M y.1) _ _ _ @ _). apply ap.
      refine (assoc' (A := ty_precategory M y.1) _ _ _ @ _). apply ap.
      refine (assoc' (A := ty_precategory M y.1) _ _ _ @ _).
      refine (ap (cat_comp (A := ty_precategory M y.1) _)
                (iso_retr (iso_is_iso (functor_on_iso (ty_subst_functor M φ') i'))) @ _).
      exact (id_right (A := ty_precategory M y.1) _). }
    rewrite R, <- G. clear R G.
    unfold cwf_glue_subst, glue_subst_iso, glue_pi_ty, glue_pi_iso.
    cbn [iso_mor iso_comp pr1 pr2 functor_on_iso ty_subst_functor fmor cat_comp ty_precategory
         iso_inverse iso_inv iso_is_iso].
    assert (tc : forall (Γ : C) (a b c : TyM Γ) (f : hom (A := ty_precategory M Γ) a b)
                   (g : hom (A := ty_precategory M Γ) b c),
               cat_comp (A := ty_precategory M Γ) f g = ty_comp M Γ f g) by reflexivity.
    rewrite !tc.
    (* [θ[φ'] · i'[φ'] = i[Fv][φ'] · K[φ'] ], by the commutation of [i] with substitution. *)
    assert (E1 : ty_comp M y.1 (ty_subst_hom M φ' (iso_mor (pm_theta P v (pi_ty QN z.2.1 z₂.2.1))))
                   (ty_comp M y.1 (tymor y.1 (ap (fun B => ty_subst TyM φ' (pm_ty P B))
                                                (pi_ty_subst N QN _ _ v z.2.1 z₂.2.1)))
                      (ty_subst_hom M φ' (iso_mor i')))
                 = ty_comp M y.1
                     (ty_subst_hom M φ' (ty_subst_hom M (fmor F v) (iso_mor (ppi_iso h x.2.1 z.2.1 z₂.2.1))))
                     (ty_subst_hom M φ' (iso_mor K))).
    { rewrite (ap_compose (pm_ty P) (ty_subst TyM φ')), <- (ty_subst_hom_tymor M φ').
      rewrite <- !(ty_subst_hom_comp M φ'). exact (ap (ty_subst_hom M φ') I^). }
    (* [i[φ]⁻¹[u]] and [i[Fv][φ']] meet across the square. *)
    set (Ih := ppi_iso h x.2.1 z.2.1 z₂.2.1).
    assert (E2 : ty_comp M y.1 (ty_subst_hom M u (ty_subst_hom M φ (iso_inv (iso_is_iso Ih))))
                   (ty_comp M y.1 (tymor y.1 (glue_subst_path P m (pi_ty QN z.2.1 z₂.2.1)))
                      (ty_subst_hom M φ' (ty_subst_hom M (fmor F v) (iso_mor Ih))))
                 = tymor y.1 (glue_pi_subst_sq P QM m z z₂)).
    { pose proof (glue_subst_sq_nat P m (iso_mor Ih)) as Nt.
      unfold glue_subst_path, glue_pi_subst_sq. rewrite <- Nt.
      rewrite <- (ty_assoc M), <- !(ty_subst_hom_comp M).
      rewrite ((iso_retr (iso_is_iso Ih))
               : ty_comp M _ (iso_inv (iso_is_iso Ih)) (iso_mor Ih) = ty_id M _ _).
      rewrite (ty_subst_hom_id M φ), (ty_subst_hom_id M u). exact (ty_id_l M _). }
    rewrite <- E2. unfold glue_pi_hat.
    rewrite !(ty_subst_hom_comp M u), !(ty_assoc M), E1.
    reflexivity.
  Qed.

End GluePiSubst.
