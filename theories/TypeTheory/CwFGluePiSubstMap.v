(** The glued Π-type's isomorphism under substitution, on maps of
    terms. For a pseudo cwf-morphism [Q : N -> M], [M] with a
    Π-structure, a morphism [m = (u, v) : (Γ', X', φ') -> (Γ, X, φ)] of
    the glued cwf and glued types [z = (A, B, ψ)], [z₂ = (A₂, B₂, ψ₂)],
    let [Ψ(z, z₂) : Π(A, A₂) -> Π(QB, QB₂[ρ⁻¹])[φ]] be the glued
    Π-type's isomorphism before [i_{B,B₂}[φ]⁻¹] ([glue_pi_hat]). Then
    [Ψ(z, z₂)[u]], moved along [u · φ = φ' · Fv] and followed by
    [K[φ']] for the comparison [K] of [CwFPseudoPiIso.pm_pi_cmp_iso],
    is [Ψ(z[m], z₂[m⁺])] after [Π(A, A₂)[u] = Π(A[u], A₂[u⁺])]
    ([glue_pi_hat_subst]).

    The glued weakening [m⁺] is first replaced by [(u⁺, v⁺)] itself, by
    path induction on [CwFGlueSigmaSubst.glue_weaken_m] and
    [glue_weaken_n]. Both sides are morphisms of types into a Π-type, so
    they are compared on terms ([CwFTyHomTm.path_ty_hom_act]) and then on
    the maps of terms: after [R' = (ρ⁻¹)⁺ · ρ⁻¹] ([weaken_cancel],
    [cancel_sect_r]) and, by [glue_fweaken_cancel], after [F(v⁺⁺)]. There
    the right side is [ψ'⁻¹[s]], the map of the term and [φ'⁺⁺ · F(v⁺⁺)
    = u⁺⁺ · φ⁺⁺] ([glue_pi_subst_rhs], by [CwFGluePiMap.glue_pi_map] for
    [(z[m], z₂[m⁺])]); the left side, through [pm_pi_cmp_map] and [V · R
    = R' · F(v⁺⁺)], is [θ⁻¹[s · φ']], [ψ⁻¹[s · u]] and the same map
    ([glue_pi_subst_lhs], by [glue_pi_map] for [(z, z₂)] at [s · u]);
    the two prefixes agree since [ψ' = ψ[u] · e · θ[φ']]
    ([glue_pi_subst_prefix]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules:
    with the commutation of [i_{A,B}] with substitution
    ([CwFPseudoPiSubst]) it gives the substitution of the glued
    [ψ_{Π(A,B)}] that the paper's section 4.4.1 (page 22) leaves
    implicit.

    Contents:
    1. The paths of types
    2. The right side on maps of terms
    3. The left side on maps of terms
    4. The two prefixes
    5. The comparison

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso FullyFaithful Comma.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTypeCat CwFTySubst
  CwFTySubstLaws CwFTyHomTm CwFPseudoMor CwFPi CwFPiMaps CwFPiMapsWk CwFPiIsoTy CwFPseudoPreserves
  CwFPseudoWeaken CwFPseudoPiStable CwFPseudoPiCmp CwFPseudoPiIso CwFPseudoPiSubst
  CwFPseudoGenericTm CwFPseudoSigmaTm CwFMorPiEval CwFGlueTy CwFGlueLift CwFGlueExt CwFGlue
  CwFGluePb CwFGlueSigmaSubst CwFGluePiTy CwFGluePiMap.

Section GluePiSubstMap.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M)
    (QM : PiStr M).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TyN := (cwf_ty N).
  Local Notation tymor Γ e := (iso_mor (idtoiso (C := ty_precategory M Γ) e)).

  (** [Π(A, A₂) -> Π(QB, QB₂[ρ⁻¹])[φ]], the glued Π-type's isomorphism before [i[φ]⁻¹]. *)
  Definition glue_pi_hat {x : glue_ctx P} (z : GlueTy P x) (z₂ : GlueTy P (cwf_glue_ext P x z))
    : ty_hom M x.1 (pi_ty QM z.1 z₂.1)
        (ty_subst TyM x.2.2 (pi_ty QM (pm_ty P z.2.1) (pm_ty_ext P z₂.2.1)))
    := ty_comp M x.1 (iso_mor (glue_pi_iso_m P QM z z₂))
         (tymor x.1 (glue_pi_cmp_path P QM z z₂)).

  Example glue_pi_hat_mor {x : glue_ctx P} (z : GlueTy P x)
    (z₂ : GlueTy P (cwf_glue_ext P x z))
    : (glue_pi_hat z z₂).1
      = cat_comp (iso_mor (glue_pi_iso_m P QM z z₂)).1 (tymor x.1 (glue_pi_cmp_path P QM z z₂)).1
    := idpath.

  Context {x y : glue_ctx P} (m : hom y x) (z : GlueTy P x) (z₂ : GlueTy P (cwf_glue_ext P x z)).

  Local Notation u := (fst m.1).
  Local Notation v := (snd m.1).
  Local Notation φ := x.2.2.
  Local Notation φ' := y.2.2.
  Local Notation wk := (cwf_weaken (cwf_glue P) m z).
  Local Notation K := (@pm_pi_cmp_iso _ _ _ _ _ P (pcm_coh _ _ P) QM _ _ v z.2.1 z₂.2.1).
  Local Notation TQ := (pi_ty QM (pm_ty P z.2.1) (pm_ty_ext P z₂.2.1)).

  (** * 1. The paths of types *)

  (** [Π(A, A₂)[u] = Π(A[u], A₂[u⁺])], with [u⁺] the first part of the glued weakening. *)
  Definition glue_pi_subst_m
    : ty_subst TyM u (pi_ty QM z.1 z₂.1)
      = pi_ty QM (ty_subst TyM u z.1) (ty_subst TyM (fst wk.1) z₂.1)
    := pi_ty_subst M QM _ _ u z.1 z₂.1
       @ ap (fun w => pi_ty QM (ty_subst TyM u z.1) (ty_subst TyM w z₂.1))
            (glue_weaken_m P m z)^.

  Example glue_pi_subst_m_def
    : glue_pi_subst_m
      = pi_ty_subst M QM _ _ u z.1 z₂.1
        @ ap (fun w => pi_ty QM (ty_subst TyM u z.1) (ty_subst TyM w z₂.1))
             (glue_weaken_m P m z)^
    := idpath.

  (** [TQ[φ][u] = TQ[Fv][φ']], along [u · φ = φ' · Fv]. *)
  Definition glue_pi_subst_sq
    : ty_subst TyM u (ty_subst TyM φ TQ) = ty_subst TyM φ' (ty_subst TyM (fmor F v) TQ)
    := (ty_subst_comp TyM u φ TQ)^ @ ap (fun w => ty_subst TyM w TQ) m.2
       @ ty_subst_comp TyM φ' (fmor F v) TQ.

  Example glue_pi_subst_sq_def
    : glue_pi_subst_sq
      = (ty_subst_comp TyM u φ TQ)^ @ ap (fun w => ty_subst TyM w TQ) m.2
        @ ty_subst_comp TyM φ' (fmor F v) TQ
    := idpath.

  (** [Π(QB[v], QB₂[v'][ρ⁻¹]) = Π(QB[v], QB₂[v⁺][ρ⁻¹])] for the second part [v'] of the
      glued weakening. *)
  Definition glue_pi_subst_n
    : ty_subst TyM φ' (pi_ty QM (pm_ty P (ty_subst TyN v z.2.1))
                         (pm_ty_ext P (ty_subst TyN (snd wk.1) z₂.2.1)))
      = ty_subst TyM φ' (pi_ty QM (pm_ty P (ty_subst TyN v z.2.1))
                           (pm_ty_ext P (ty_subst TyN (cwf_weaken N v z.2.1) z₂.2.1)))
    := ap (fun w => ty_subst TyM φ' (pi_ty QM (pm_ty P (ty_subst TyN v z.2.1))
                                       (pm_ty_ext P (ty_subst TyN w z₂.2.1))))
         (glue_weaken_n P m z).

  Example glue_pi_subst_n_def
    : glue_pi_subst_n
      = ap (fun w => ty_subst TyM φ' (pi_ty QM (pm_ty P (ty_subst TyN v z.2.1))
                                        (pm_ty_ext P (ty_subst TyN w z₂.2.1))))
          (glue_weaken_n P m z)
    := idpath.

  Local Notation zm := (cwf_glue_subst P m z).
  Local Notation up := (cwf_weaken M u z.1).
  Local Notation vp := (cwf_weaken N v z.2.1).
  Local Notation Bv := (ty_subst TyN v z.2.1).
  Local Notation B2v := (ty_subst TyN vp z₂.2.1).
  Local Notation T' := (pi_ty QM (pm_ty P Bv) (pm_ty_ext P B2v)).
  Local Notation R' := (pm_pi_unrho P Bv B2v).
  Local Notation Fvpp := (fmor F (cwf_weaken N vp z₂.2.1)).
  Local Notation φ₂p := (glue_plus P (glue_plus P φ z.1 z.2.1 z.2.2) z₂.1 z₂.2.1 z₂.2.2).
  Local Notation act f s a := (tm_along M _ (ty_subst_hom M s f) a).
  Local Notation c1 s c0 := (transport (fun T => cwf_tm M (_; T))
                               (ty_subst_comp TyM s u (pi_ty QM z.1 z₂.1))^ c0).

  (** * 2. The right side on maps of terms *)

  (** For [k = (u⁺, v⁺)], the map of the image of [c₀] under [Ψ(z[m], z₂[k])], after [R'] and
      [F(v⁺⁺)], is [ψ'⁻¹[s]], the map of [c₀] at [s · u] and [φ⁺⁺]. *)
  Lemma glue_pi_subst_rhs
    (ek : cat_comp up (glue_plus P φ z.1 z.2.1 z.2.2)
          = cat_comp (glue_plus P φ' zm.1 zm.2.1 zm.2.2) (fmor F vp))
    {W : C} (s : hom W y.1)
    (c0 : cwf_tm M (W; ty_subst TyM s (ty_subst TyM u (pi_ty QM z.1 z₂.1))))
    : let zk := cwf_glue_subst P
                  (((up, vp); ek) : hom (cwf_glue_ext P y zm) (cwf_glue_ext P x z)) z₂
      in cat_comp (cat_comp (pi_tm_map M QM (pm_ty_ext P B2v) (cat_comp s φ')
                               (transport (fun T => cwf_tm M (W; T)) (ty_subst_comp TyM s φ' T')^
                                  (act (tymor y.1 (glue_pi_cmp_path P QM zm zk)) s
                                     (act (iso_mor (glue_pi_iso_m P QM zm zk)) s
                                        (act (tymor y.1 (pi_ty_subst M QM _ _ u z.1 z₂.1))
                                           s c0))))).1
                    R') Fvpp
         = cat_comp (ext_along M (ty_subst_comp TyM s φ' (pm_ty P Bv))^)
             (cat_comp (ty_subst_hom M s (iso_inv (iso_is_iso zm.2.2))).1
                (cat_comp (ext_along M (ty_subst_comp TyM s u z.1))
                   (cat_comp (pi_tm_map M QM z₂.1 (cat_comp s u) (c1 s c0)).1 φ₂p))).
  Proof.
    intro zk.
    pose proof (glue_weaken_plus P
                  (((up, vp); ek) : hom (cwf_glue_ext P y zm) (cwf_glue_ext P x z)) z₂) as Wz.
    pose proof (glue_pi_map P QM zm zk s (act (tymor y.1 (pi_ty_subst M QM _ _ u z.1 z₂.1)) s c0))
      as G.
    (* [glue_pi_map] for [(z[m], z₂[k])], then [u⁺⁺ · φ⁺⁺ = φ'⁺⁺ · F(v⁺⁺)] and [pi_tm_map_wk]. *)
    refine (ap (fun w => cat_comp w _) (ext_along_solve M _ _ _ G) @ _).
    refine (assoc' _ _ _ @ ap (cat_comp _) (assoc' _ _ _ @ ap (cat_comp _)
              (assoc' _ _ _ @ ap (cat_comp _) Wz^ @ _))).
    exact (assoc _ _ _ @ ap (fun w => cat_comp w _) (pi_tm_map_wk M QM u z₂.1 s c0) @ assoc' _ _ _).
  Qed.

  (** * 3. The left side on maps of terms *)

  Local Notation QB := (pm_ty P z.2.1).
  Local Notation θi := (iso_inv (iso_is_iso (pm_theta P v z.2.1))).

  (** [s · φ' · Fv = s · u · φ]. *)
  Definition glue_pi_subst_base {W : C} (s : hom W y.1)
    : cat_comp (cat_comp s φ') (fmor F v) = cat_comp (cat_comp s u) φ
    := assoc' _ _ _ @ ap (cat_comp s) m.2^ @ assoc _ _ _.

  Example glue_pi_subst_base_def {W : C} (s : hom W y.1)
    : glue_pi_subst_base s = assoc' _ _ _ @ ap (cat_comp s) m.2^ @ assoc _ _ _
    := idpath.

  (** The map of the image of [c₀] under [Ψ(z, z₂)[u]] and [K[φ']], after [R'] and [F(v⁺⁺)],
      is [θ⁻¹[s · φ']], [ψ⁻¹[s · u]], the map of [c₀] at [s · u] and [φ⁺⁺]. *)
  Lemma glue_pi_subst_lhs {W : C} (s : hom W y.1)
    (c0 : cwf_tm M (W; ty_subst TyM s (ty_subst TyM u (pi_ty QM z.1 z₂.1))))
    : cat_comp (cat_comp (pi_tm_map M QM (pm_ty_ext P B2v) (cat_comp s φ')
                             (transport (fun T => cwf_tm M (W; T)) (ty_subst_comp TyM s φ' T')^
                                (act (ty_subst_hom M φ' (iso_mor K)) s
                                   (act (tymor y.1 glue_pi_subst_sq) s
                                      (act (ty_subst_hom M u (glue_pi_hat z z₂)) s c0))))).1
                  R') Fvpp
      = cat_comp (ty_subst_hom M (cat_comp s φ') θi).1
          (cat_comp (ext_along M (ty_subst_comp TyM (cat_comp s φ') (fmor F v) QB))
             (cat_comp (ext_along M (ap (fun w => ty_subst TyM w QB) (glue_pi_subst_base s)^))
                (cat_comp (ext_along M (ty_subst_comp TyM (cat_comp s u) φ QB)^)
                   (cat_comp (ty_subst_hom M (cat_comp s u) (iso_inv (iso_is_iso z.2.2))).1
                      (cat_comp (pi_tm_map M QM z₂.1 (cat_comp s u) (c1 s c0)).1 φ₂p))))).
  Proof.
    set (t1 := act (tymor y.1 glue_pi_subst_sq) s (act (ty_subst_hom M u (glue_pi_hat z z₂)) s c0)).
    set (t1' := transport (fun T => cwf_tm M (W; T))
                  (ty_subst_comp TyM s φ' (ty_subst TyM (fmor F v) TQ))^ t1).
    (* [K[φ']] read at [s · φ'], then [K] on maps of terms and [V · R = R' · F(v⁺⁺)]. *)
    assert (EA : transport (fun T => cwf_tm M (W; T)) (ty_subst_comp TyM s φ' T')^
                   (act (ty_subst_hom M φ' (iso_mor K)) s t1)
                 = act (iso_mor K) (cat_comp s φ') t1').
    { exact (total_path_transport M _ _ _
               (tm_along_subst_fcomp M s φ' _ idpath (iso_mor K) t1 t1'
                  (total_transport M _ t1)^)). }
    rewrite EA.
    pose proof (@pm_pi_cmp_map _ _ _ _ _ P (pcm_coh _ _ P) QM _ _ v z.2.1 z₂.2.1 W
                  (cat_comp s φ') t1') as KM.
    pose proof (@pm_pi_cmp_unrho _ _ _ _ _ P (pcm_coh _ _ P) _ _ v z.2.1 z₂.2.1) as VR.
    refine (assoc' _ _ _ @ ap (cat_comp _) VR^ @ assoc _ _ _ @ ap (fun w => cat_comp w _) KM @ _).
    clear EA KM VR.
    refine (assoc' _ _ _ @ ap (cat_comp _) (assoc' _ _ _ @ ap (cat_comp _) _)).
    (* The same term read at [s · u · φ], where [glue_pi_map] applies. *)
    set (c1' := c1 s c0).
    set (t3 := transport (fun T => cwf_tm M (W; T)) (ty_subst_comp TyM (cat_comp s u) φ TQ)^
                 (act (tymor x.1 (glue_pi_cmp_path P QM z z₂)) (cat_comp s u)
                    (act (iso_mor (glue_pi_iso_m P QM z z₂)) (cat_comp s u) c1'))).
    assert (EX : act (glue_pi_hat z z₂) (cat_comp s u) c1'
                 = act (tymor x.1 (glue_pi_cmp_path P QM z z₂)) (cat_comp s u)
                     (act (iso_mor (glue_pi_iso_m P QM z z₂)) (cat_comp s u) c1')).
    { unfold glue_pi_hat. rewrite (ty_subst_hom_comp M). exact (tm_along_comp M _ _ _ _). }
    assert (e : ((ty_subst TyM (cat_comp (cat_comp s φ') (fmor F v)) TQ;
                  transport (fun T => cwf_tm M (W; T))
                    (ty_subst_comp TyM (cat_comp s φ') (fmor F v) TQ)^ t1') : total_tm_ob M W)
                = (ty_subst TyM (cat_comp (cat_comp s u) φ) TQ; t3)).
    { refine (total_transport M _ t1' @ total_transport M _ t1 @ _).
      unfold t1. rewrite (ty_subst_hom_tymor M). refine (tm_along_idtoiso_total M _ _ @ _).
      refine (tm_along_subst_fcomp M s u _ idpath (glue_pi_hat z z₂) c0 c1'
                (total_transport M _ c0)^ @ _).
      exact (ap (fun t => ((ty_subst TyM (cat_comp s u) (ty_subst TyM φ TQ); t)
                           : total_tm_ob M W)) EX
             @ (total_transport M (ty_subst_comp TyM (cat_comp s u) φ TQ) _)^). }
    refine (ap (fun w => cat_comp w _)
              (pi_tm_map_base M QM (pm_ty_ext P z₂.2.1) (glue_pi_subst_base s) _ t3 e)
            @ assoc' _ _ _ @ ap (cat_comp _) _).
    exact (ext_along_solve M _ _ _ (glue_pi_map P QM z z₂ (cat_comp s u) c1')).
  Qed.

  (** * 4. The two prefixes *)

  Lemma glue_pi_subst_prefix {W : C} (s : hom W y.1)
    : cat_comp (ty_subst_hom M (cat_comp s φ') θi).1
        (cat_comp (ext_along M (ty_subst_comp TyM (cat_comp s φ') (fmor F v) QB))
           (cat_comp (ext_along M (ap (fun w => ty_subst TyM w QB) (glue_pi_subst_base s)^))
              (cat_comp (ext_along M (ty_subst_comp TyM (cat_comp s u) φ QB)^)
                 (ty_subst_hom M (cat_comp s u) (iso_inv (iso_is_iso z.2.2))).1)))
      = cat_comp (ext_along M (ty_subst_comp TyM s φ' (pm_ty P Bv))^)
          (cat_comp (ty_subst_hom M s (iso_inv (iso_is_iso zm.2.2))).1
             (ext_along M (ty_subst_comp TyM s u z.1))).
  Proof.
    rewrite !(ext_along_tymor M).
    refine (@ap _ _ pr1 (ty_comp M W _ (ty_comp M W _ (ty_comp M W _ (ty_comp M W _ _))))
              (ty_comp M W _ (ty_comp M W _ _)) _).
    (* [ψ'⁻¹ = θ⁻¹[φ'] · e⁻¹ · ψ⁻¹[u]], each read at [s] and moved to [s · φ'] or [s · u]. *)
    unfold cwf_glue_subst, glue_subst_iso;
      cbn [iso_inv iso_is_iso iso_comp pr1 pr2 functor_on_iso fmor ty_subst_functor cat_comp
           ty_precategory].
    rewrite !(ty_subst_hom_comp M s), (idtoiso_inv_tymor M), (ty_subst_hom_tymor M s),
      (ty_subst_hom_cat_comp_inv M s φ'), (ty_subst_hom_cat_comp_inv M s u).
    rewrite !(ty_assoc M), !(tymor_pp_l M), (tymor_pp M), concat_pV, (tymor_1_r M).
    exact ((tymor_1_l M _)^ @ tymor_sandwich2 M _ _ 1 _ _ _).
  Qed.

  (** * 5. The comparison *)

  (** [Ψ(z, z₂)[u] · K[φ'] = Ψ(z[m], z₂[m⁺])], along the paths of types. *)
  Theorem glue_pi_hat_subst
    : ty_comp M y.1 (ty_subst_hom M u (glue_pi_hat z z₂))
        (ty_comp M y.1 (tymor y.1 glue_pi_subst_sq)
           (ty_subst_hom M φ' (iso_mor K)))
      = ty_comp M y.1 (tymor y.1 glue_pi_subst_m)
          (ty_comp M y.1 (glue_pi_hat (cwf_glue_subst P m z) (cwf_glue_subst P wk z₂))
             (tymor y.1 glue_pi_subst_n)).
  Proof.
  Proof.
    (* Make the glued weakening's parts [u⁺] and [v⁺] on the nose. *)
    unfold glue_pi_subst_m, glue_pi_subst_n.
    generalize (glue_weaken_m P m z) (glue_weaken_n P m z).
    generalize (cwf_weaken (cwf_glue P) m z).
    intros [[a b] ek] ka kb. cbn in ka, kb.
    revert ek. revert b kb. revert a ka. refine (paths_ind_r _ _ _). intros b kb.
    revert b kb. refine (paths_ind_r _ _ _). intros ek.
    rewrite concat_p1.
    (* Compare on terms, then on their maps after [R'] and [F(v⁺⁺)]. *)
    apply (path_ty_hom_act M). intros W s c0.
    apply (equiv_inj (pi_tm_map M QM (pm_ty_ext P B2v) (cat_comp s φ')
                      oE equiv_transport (fun T => cwf_tm M (W; T)) (ty_subst_comp TyM s φ' _)^)).
    apply path_ext_over.
    apply (weaken_cancel M (pm_rho_inv P y.2.1 Bv) (pm_ty P B2v)).
    { exact ((pi_tm_map M QM _ _ _).2 @ (pi_tm_map M QM _ _ _).2^). }
    apply (cancel_sect_r _ _ (iso_retr (iso_is_iso (pm_rho P (cwf_ext N y.2.1 Bv) B2v)))).
    refine (assoc' _ _ _ @ _ @ assoc _ _ _).
    apply (glue_fweaken_cancel P vp z₂.2.1).
    { exact (pm_pi_unrho_p_ext P v z.2.1 z₂.2.1 _ @ (pm_pi_unrho_p_ext P v z.2.1 z₂.2.1 _)^). }
    cbn [equiv_fun equiv_compose' equiv_compose equiv_transport].
    rewrite (ty_subst_hom_comp M s (ty_subst_hom M u (glue_pi_hat z z₂))),
      (ty_subst_hom_comp M s (tymor y.1 glue_pi_subst_sq)),
      !(tm_along_comp M _ (ty_subst_hom M s _)).
    rewrite (ty_subst_hom_comp M s (tymor y.1 (pi_ty_subst M QM x.1 y.1 u z.1 z₂.1))),
      (tm_along_comp M _ (ty_subst_hom M s (tymor y.1 _))).
    rewrite (ty_subst_hom_comp M s _ (tymor y.1 _)), (tm_along_comp M _ (ty_subst_hom M s _)),
      (ty_subst_hom_id M), (tm_along_id M).
    unfold glue_pi_hat at 2.
    rewrite (ty_subst_hom_comp M s _ (tymor y.1 _)), (tm_along_comp M _ (ty_subst_hom M s _)).
    refine (glue_pi_subst_lhs s c0 @ _ @ (glue_pi_subst_rhs ek s c0)^).
    refine (ap (cat_comp _) (ap (cat_comp _) (ap (cat_comp _) (assoc _ _ _)))
            @ ap (cat_comp _) (ap (cat_comp _) (assoc _ _ _)) @ ap (cat_comp _) (assoc _ _ _)
            @ assoc _ _ _ @ ap (fun w => cat_comp w _) (glue_pi_subst_prefix s) @ _).
    exact (ap (cat_comp _) (assoc _ _ _) @ assoc _ _ _)^.
  Qed.

End GluePiSubstMap.
