(** Uniqueness of the morphism out of the term model. Let [M] be a
    category with families whose objects form a set, with a unit type,
    extensional identity types, Π- and Σ-types and a closed base type
    [o]. Two strict morphisms [term_cwf_u u -> M] that preserve these
    structures, at either value of the flag [u] of [CwFCalculus], agree at every class of contexts, types, substitutions
    and terms, in the sense of [CwFMorAgree]. The proof is one mutual
    [Fixpoint] over the four judgment families of [CwFCalculus], as in
    [CwFSoundness], whose motives are the agreements at members of
    [CwFTermAgree] with [AgreeCtxAll] of [CwFTermAgreeCtx] for every
    context: each rule goes to the lemma of its left side's head, or,
    where its right side is a premise's, moves that premise's agreement
    along the derivation itself. The universe rules, whose premise is
    [u = true], go to the closure [AgreeUnivAt] of [CwFTermAgreeUniv],
    a hypothesis under that premise: at [false] it is
    [agree_univ_at_false], and at [true] [CwFTermUniqueUniv] gives it
    from morphisms preserving the universe and its codes. That every
    such morphism agrees with [term_cwf_mor] is in [CwFTermInitial].

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43): the term model is initial among
    small cwfs with the structures. Here uniqueness is agreement on
    every class, not yet a path of strict morphisms.

    Contents:
    1. The four judgment families
    2. Uniqueness

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFUnit, CwFIdentity, CwFPi,
    CwFSigma, CwFMorphism, CwFMorUnitId, CwFMorPi, CwFMorSigma,
    CwFCalculus, CwFCalculusBoundary, CwFTermClasses, CwFTermCategory,
    CwFTermTypes, CwFTermTerms, CwFTermModel, CwFTermUnitId, CwFTermLam,
    CwFTermProj, CwFMorAgree, CwFTermAgree, CwFTermAgreeSub,
    CwFTermAgreeUnitId, CwFTermAgreePi, CwFTermAgreeSigma,
    CwFTermAgreeCtx, CwFTermAgreeUniv; Categories Category, Functor; HoTT Basics, Types,
    Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFUnit CwFIdentity CwFPi CwFSigma
  CwFMorphism CwFMorUnitId CwFMorPi CwFMorSigma CwFCalculus CwFCalculusBoundary CwFTermClasses
  CwFTermCategory CwFTermTypes CwFTermTerms CwFTermModel CwFTermUnitId CwFTermLam CwFTermProj
  CwFMorAgree CwFTermAgree CwFTermAgreeSub CwFTermAgreeUnitId CwFTermAgreePi CwFTermAgreeSigma
  CwFTermAgreeCtx CwFTermAgreeUniv.

Section Unique.

  Context {u : Bool} `{Univalence} {C : PreCategory} {M : CwF C} `{IsHSet (cat_ob C)}
    (U : UnitStr M) (J : IdStr M) (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (G1 G2 : CwFMor (term_cwf_u u) M)
    (hb1 : PreservesBase G1 (term_cwf_base_u u) ob) (hb2 : PreservesBase G2 (term_cwf_base_u u) ob)
    (hu1 : PreservesUnit G1 (term_unit_str_u u) U) (hu2 : PreservesUnit G2 (term_unit_str_u u) U)
    (hi1 : PreservesId G1 (term_id_str_u u) J) (hi2 : PreservesId G2 (term_id_str_u u) J)
    (hp1 : PreservesPi G1 (term_pi_str_u u) P) (hp2 : PreservesPi G2 (term_pi_str_u u) P)
    (hs1 : PreservesSigma G1 (term_sigma_str_u u) S) (hs2 : PreservesSigma G2 (term_sigma_str_u u) S)
    (hU : u = true -> AgreeUnivAt G1 G2).

  Local Notation AC := (AgreeCtxAll G1 G2).
  Local Notation cat := (agree_ctx_all_at G1 G2).
  Local Notation cmv := (agree_ctx_all_eq G1 G2).
  Local Notation tyl := ty_eq_wf_l.
  Local Notation subl := sub_eq_wf_l.
  Local Notation tml := tm_eq_wf_l.
  Local Notation ty_eq := (agree_ty_at_eq G1 G2).
  Local Notation ty_sub := (agree_ty_at_sub G1 G2).
  Local Notation ty_id := (agree_ty_at_id_ty G1 G2 hi1 hi2).
  Local Notation ty_pi := (agree_ty_at_pi G1 G2 hp1 hp2).
  Local Notation ty_sig := (agree_ty_at_sig G1 G2 hs1 hs2).
  Local Notation sub_eq := (agree_sub_at_eq G1 G2).
  Local Notation sub_comp := (agree_sub_at_comp G1 G2).
  Local Notation tm_eq := (agree_tm_at_eq G1 G2).
  Local Notation tm_sub := (agree_tm_at_sub G1 G2).
  Local Notation tm_lam := (agree_tm_at_lam G1 G2 hp1 hp2).
  Local Notation tm_pair := (agree_tm_at_pair G1 G2 hs1 hs2).

  (** * 1. The four judgment families *)

  Fixpoint uniq_ctx {Γ Γ' : RCtx} (d : CtxEqU u Γ Γ') {struct d} : AC Γ
    := match d with
       | ce_trans _ _ _ d1 _ => uniq_ctx d1
       | ce_sym _ _ d1 => cmv d1 (uniq_ctx d1)
       | ce_one => tt
       | ce_ext _ _ _ _ _ d2 => uniq_ty d2
       end
  with uniq_ty {Γ : RCtx} {A A' : RTy} (d : TyEqU u Γ A A') {struct d}
    : AC Γ * AgreeTyAt G1 G2 Γ A
    := match d with
       | te_trans _ _ _ _ d1 _ => uniq_ty d1
       | te_sym _ _ _ d1 => (fst (uniq_ty d1), ty_eq d1 (snd (uniq_ty d1)))
       | te_pres _ _ _ _ d1 d2 =>
           (cmv d1 (uniq_ctx d1), agree_ty_at_ctx G1 G2 d1 (snd (uniq_ty d2)))
       | te_sub _ _ _ _ _ _ d1 d2 => let '(hΔ, hΓ, hγ) := uniq_sub d2 in
           (hΔ, ty_sub (tyl d1) (subl d2) (cat hΓ) (snd (uniq_ty d1)) hγ)
       | te_comp _ _ _ _ _ _ d1 d2 d3 =>
           let '(hΔ, hΓ, hγ) := uniq_sub d2 in let '(hΘ, _, hδ) := uniq_sub d3 in
           (hΘ, ty_sub d1 (se_comp d3 d2) (cat hΓ) (snd (uniq_ty d1))
                  (sub_comp d2 d3 (cat hΔ) hγ hδ))
       | te_id _ _ d1 => let '(hΓ, hA) := uniq_ty d1 in
           (hΓ, ty_sub d1 (se_id (ty_eq_ctx d1)) (cat hΓ) hA (agree_sub_at_id G1 G2 _))
       | te_base => (tt, agree_ty_at_base G1 G2 hb1 hb2)
       | te_unit _ d1 => (uniq_ctx d1, agree_ty_at_unit G1 G2 hu1 hu2 _)
       | te_unit_sub _ _ _ d1 => let '(hΔ, _, _) := uniq_sub d1 in
           (hΔ, ty_eq (te_sym (te_unit_sub d1)) (agree_ty_at_unit G1 G2 hu1 hu2 _))
       | te_eq _ _ _ _ _ _ _ d1 d2 d3 =>
           (fst (uniq_ty d1), ty_id (tml d2) (tml d3) (snd (uniq_tm d2)) (snd (uniq_tm d3)))
       | te_eq_sub _ _ _ _ _ _ d1 d2 d3 d4 => let '(hΔ, hΓ, hγ) := uniq_sub d4 in
           (hΔ, ty_sub (te_eq d1 d2 d3) d4 (cat hΓ)
                  (ty_id d2 d3 (snd (uniq_tm d2)) (snd (uniq_tm d3))) hγ)
       | te_pi _ _ _ _ _ _ d2 => let '((hΓ, hA), hB) := uniq_ty d2 in (hΓ, ty_pi (tyl d2) hA hB)
       | te_pi_sub _ _ _ _ _ d1 d2 =>
           let '((_, hA), hB) := uniq_ty d1 in let '(hΔ, hΓ, hγ) := uniq_sub d2 in
           (hΔ, ty_sub (te_pi (ctx_ext_wf_ty (ty_eq_ctx d1)) d1) d2 (cat hΓ) (ty_pi d1 hA hB) hγ)
       | te_sig _ _ _ _ _ _ d2 => let '((hΓ, hA), hB) := uniq_ty d2 in (hΓ, ty_sig (tyl d2) hA hB)
       | te_sig_sub _ _ _ _ _ d1 d2 =>
           let '((_, hA), hB) := uniq_ty d1 in let '(hΔ, hΓ, hγ) := uniq_sub d2 in
           (hΔ, ty_sub (te_sig (ctx_ext_wf_ty (ty_eq_ctx d1)) d1) d2 (cat hΓ) (ty_sig d1 hA hB) hγ)
       | te_univ _ e d1 => (uniq_ctx d1, agu_univ (hU e) _)
       | te_univ_sub _ _ _ e d1 => let '(hΔ, _, _) := uniq_sub d1 in
           (hΔ, ty_eq (te_sym (te_univ_sub e d1)) (agu_univ (hU e) _))
       | te_el _ _ _ e d1 d2 => (uniq_ctx d1, agu_el (hU e) (tml d2) (snd (uniq_tm d2)))
       | te_el_sub _ _ _ _ e d1 d2 => let '(hΔ, hΓ, hγ) := uniq_sub d2 in
           (hΔ, ty_sub (te_el e (tm_eq_ctx d1) d1) d2 (cat hΓ)
                  (agu_el (hU e) d1 (snd (uniq_tm d1))) hγ)
       | te_el_cunit _ e d1 =>
           (uniq_ctx d1, agu_el (hU e) (me_cunit e d1) (agu_cunit (hU e) _))
       | te_el_cpi _ _ _ e d1 d2 d3 =>
           (uniq_ctx d1, agu_el (hU e) (me_cpi e d2 d3)
                           (agu_cpi (hU e) d2 d3 (snd (uniq_tm d2)) (snd (uniq_tm d3))))
       | te_el_csig _ _ _ e d1 d2 d3 =>
           (uniq_ctx d1, agu_el (hU e) (me_csig e d2 d3)
                           (agu_csig (hU e) d2 d3 (snd (uniq_tm d2)) (snd (uniq_tm d3))))
       end
  with uniq_sub {Δ : RCtx} {γ γ' : RSub} {Γ : RCtx} (d : SubEqU u Δ γ γ' Γ) {struct d}
    : AC Δ * AC Γ * AgreeSubAt G1 G2 Δ γ Γ
    := match d with
       | se_trans _ _ _ _ _ d1 _ => uniq_sub d1
       | se_sym _ _ _ _ d1 => let '(hΔ, hΓ, hγ) := uniq_sub d1 in (hΔ, hΓ, sub_eq d1 hγ)
       | se_pres _ _ _ _ _ _ d1 d2 d3 =>
           (cmv d1 (uniq_ctx d1), cmv d2 (uniq_ctx d2),
            agree_sub_at_ctx G1 G2 d1 d2 (snd (uniq_sub d3)))
       | se_id _ _ d1 => (uniq_ctx d1, uniq_ctx d1, agree_sub_at_id G1 G2 _)
       | se_bang _ _ d1 => (uniq_ctx d1, tt, agree_sub_at_one G1 G2 _ _)
       | se_comp _ _ _ _ _ _ _ d1 d2 =>
           let '(hΓ, hΔ, hδ) := uniq_sub d1 in let '(_, hΘ, hγ) := uniq_sub d2 in
           (hΓ, hΘ, sub_comp (subl d2) (subl d1) (cat hΔ) hγ hδ)
       | se_p _ _ _ d1 => let '(hΓ, hA) := uniq_ty d1 in
           ((hΓ, hA), hΓ, agree_sub_at_p G1 G2 (cat hΓ) hA)
       | se_pair _ _ _ _ _ _ _ _ d1 d2 d3 =>
           let '(hΔ, hΓ, hγ) := uniq_sub d2 in let '(_, hA) := uniq_ty d1 in
           (hΔ, (hΓ, hA), agree_sub_at_pair G1 G2 (tyl d1) (subl d2) (tml d3) (cat hΔ) (cat hΓ)
                            hA hγ (snd (uniq_tm d3)))
       | se_assoc _ _ _ _ _ _ _ d1 d2 d3 =>
           let '(hΔ, hΘ, hθ) := uniq_sub d1 in let '(hΓ, _, hδ) := uniq_sub d2 in
           let '(hΞ, _, hγ) := uniq_sub d3 in
           (hΞ, hΘ, sub_comp (se_comp d2 d1) d3 (cat hΓ) (sub_comp d1 d2 (cat hΔ) hθ hδ) hγ)
       | se_idl _ _ _ d1 => uniq_sub d1
       | se_idr _ _ _ d1 => uniq_sub d1
       | se_bang_eta _ _ d1 => uniq_sub d1
       | se_p_pair _ _ _ _ _ d1 d2 d3 => let '(hΔ, hΓ, hγ) := uniq_sub d2 in
           (hΔ, hΓ, sub_eq (se_sym (se_p_pair d1 d2 d3)) hγ)
       | se_pair_eta _ _ _ _ d1 => uniq_sub d1
       end
  with uniq_tm {Γ : RCtx} {a a' : RTm} {A : RTy} (d : TmEqU u Γ a a' A) {struct d}
    : AC Γ * AgreeTmAt G1 G2 Γ a A
    := match d with
       | me_trans _ _ _ _ _ d1 _ => uniq_tm d1
       | me_sym _ _ _ _ d1 => (fst (uniq_tm d1), tm_eq d1 (snd (uniq_tm d1)))
       | me_pres _ _ _ _ _ _ d1 d2 d3 =>
           (cmv d1 (uniq_ctx d1), agree_tm_at_conv G1 G2 d1 d2 (snd (uniq_tm d3)))
       | me_sub _ _ _ _ _ _ _ d1 d2 => let '(hΔ, hΓ, hγ) := uniq_sub d2 in
           (hΔ, tm_sub (tml d1) (subl d2) (cat hΓ) (snd (uniq_tm d1)) hγ)
       | me_q _ _ _ d1 => let '(hΓ, hA) := uniq_ty d1 in
           ((hΓ, hA), agree_tm_at_q G1 G2 (cat hΓ) hA)
       | me_comp _ _ _ _ _ _ _ d1 d2 d3 =>
           let '(hΔ, hΓ, hγ) := uniq_sub d2 in let '(hΘ, _, hδ) := uniq_sub d3 in
           (hΘ, tm_eq (me_sym (me_comp d1 d2 d3))
                  (tm_sub (me_sub d1 d2) d3 (cat hΔ) (tm_sub d1 d2 (cat hΓ) (snd (uniq_tm d1)) hγ)
                     hδ))
       | me_id _ _ _ d1 => (fst (uniq_tm d1), tm_eq (me_sym (me_id d1)) (snd (uniq_tm d1)))
       | me_q_pair _ _ _ _ _ d1 d2 d3 => let '(hΔ, ha) := uniq_tm d3 in
           (hΔ, tm_eq (me_sym (me_q_pair d1 d2 d3)) ha)
       | me_tt _ d1 => (uniq_ctx d1, agree_tm_at_tt G1 G2 hu1 hu2 _)
       | me_unit_eta _ _ d1 => uniq_tm d1
       | me_refl _ _ _ _ d1 => let '(hΓ, ha) := uniq_tm d1 in
           (hΓ, agree_tm_at_refl G1 G2 hi1 hi2 (tml d1) ha)
       | me_reflect _ _ _ _ _ d1 _ _ => uniq_tm d1
       | me_eq_uip _ _ _ _ _ d1 => uniq_tm d1
       | me_lam _ _ _ _ _ _ _ d2 => let '((hΓ, hA), hb) := uniq_tm d2 in
           (hΓ, tm_lam (tml d2) hA hb)
       | me_unlam _ _ _ _ _ _ d1 d2 => let '((hΓ, hA), hB) := uniq_ty d1 in
           ((hΓ, hA), agree_tm_at_unlam G1 G2 hp1 hp2 (tyl d1) (tml d2) (cat hΓ) hA hB
                        (snd (uniq_tm d2)))
       | me_pi_beta _ _ _ _ d1 => let '(hΓ, hb) := uniq_tm d1 in
           (hΓ, tm_eq (me_sym (me_pi_beta d1)) hb)
       | me_pi_eta _ _ _ _ d1 => let '(hΓ, hc) := uniq_tm d1 in
           (hΓ, tm_eq (me_sym (me_pi_eta d1)) hc)
       | me_lam_sub _ _ _ _ _ _ d1 d2 d3 =>
           let '((hΓ, hA), hb) := uniq_tm d2 in let '(hΔ, _, hγ) := uniq_sub d3 in
           (hΔ, tm_sub (me_lam d1 d2) d3 (cat hΓ) (tm_lam d2 hA hb) hγ)
       | me_pair _ _ _ _ _ _ _ _ d1 d2 d3 => let '((hΓ, hA), hB) := uniq_ty d1 in
           (hΓ, tm_pair (tyl d1) (tml d2) (tml d3) hA hB (snd (uniq_tm d2)) (snd (uniq_tm d3)))
       | me_fst _ _ _ _ _ _ _ _ d2 d3 => let '((hΓ, hA), hB) := uniq_ty d2 in
           (hΓ, agree_tm_at_fst G1 G2 hs1 hs2 (tyl d2) (tml d3) hA hB (snd (uniq_tm d3)))
       | me_snd _ _ _ _ _ _ _ _ d2 d3 => let '((hΓ, hA), hB) := uniq_ty d2 in
           (hΓ, agree_tm_at_snd G1 G2 hs1 hs2 (tyl d2) (tml d3) hA hB (snd (uniq_tm d3)))
       | me_sig_fst_beta _ _ _ _ _ d1 d2 d3 => let '(hΓ, ha) := uniq_tm d2 in
           (hΓ, tm_eq (me_sym (me_sig_fst_beta d1 d2 d3)) ha)
       | me_sig_snd_beta _ _ _ _ _ d1 d2 d3 => let '(hΓ, hb) := uniq_tm d3 in
           (hΓ, tm_eq (me_sym (me_sig_snd_beta d1 d2 d3)) hb)
       | me_sig_eta _ _ _ _ d1 d2 => let '(hΓ, hc) := uniq_tm d2 in
           (hΓ, tm_eq (me_sym (me_sig_eta d1 d2)) hc)
       | me_pair_sub _ _ _ _ _ _ _ d1 d2 d3 d4 =>
           let '((hΓ, hA), hB) := uniq_ty d1 in let '(hΔ, _, hγ) := uniq_sub d4 in
           (hΔ, tm_sub (me_pair d1 d2 d3) d4 (cat hΓ)
                  (tm_pair d1 d2 d3 hA hB (snd (uniq_tm d2)) (snd (uniq_tm d3))) hγ)
       | me_cunit _ e d1 => (uniq_ctx d1, agu_cunit (hU e) _)
       | me_cunit_sub _ _ _ e d1 => let '(hΔ, _, _) := uniq_sub d1 in
           (hΔ, tm_eq (me_sym (me_cunit_sub e d1)) (agu_cunit (hU e) _))
       | me_cpi _ _ _ _ _ e d1 d2 => let '(hΓ, ha) := uniq_tm d1 in
           (hΓ, agu_cpi (hU e) (tml d1) (tml d2) ha (snd (uniq_tm d2)))
       | me_cpi_sub _ _ _ _ _ e d1 d2 d3 => let '(hΔ, hΓ, hγ) := uniq_sub d3 in
           (hΔ, agree_tm_at_conv G1 G2 (sub_eq_dom d3) (te_univ_sub e d3)
                  (tm_sub (me_cpi e d1 d2) d3 (cat hΓ)
                     (agu_cpi (hU e) d1 d2 (snd (uniq_tm d1)) (snd (uniq_tm d2))) hγ))
       | me_csig _ _ _ _ _ e d1 d2 => let '(hΓ, ha) := uniq_tm d1 in
           (hΓ, agu_csig (hU e) (tml d1) (tml d2) ha (snd (uniq_tm d2)))
       | me_csig_sub _ _ _ _ _ e d1 d2 d3 => let '(hΔ, hΓ, hγ) := uniq_sub d3 in
           (hΔ, agree_tm_at_conv G1 G2 (sub_eq_dom d3) (te_univ_sub e d3)
                  (tm_sub (me_csig e d1 d2) d3 (cat hΓ)
                     (agu_csig (hU e) d1 d2 (snd (uniq_tm d1)) (snd (uniq_tm d2))) hγ))
       end.

  (** * 2. Uniqueness *)

  (** The two morphisms agree at every class. *)
  Theorem term_cwf_mor_agree
    : (forall X : TCtxU u, cm_fun G1 X = cm_fun G2 X)
      * (forall (X : TCtxU u) (A : TTy X), AgreeTy G1 G2 A)
      * (forall (Y X : TCtxU u) (s : TSub Y X), AgreeSub G1 G2 s)
      * (forall (X : TCtxU u) (A : TTy X) (t : TTm X A),
           AgreeTot G1 G2 ((A; t) : total_tm_ob (term_cwf_u u) X)).
  Proof.
    refine (_, _, _, _).
    - intro X. pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
      pose proof m.1 as d. strip_truncations. exact (cat (uniq_ctx d) X m).
    - intros X A. pose proof (tty_rep A) as w. strip_truncations.
      destruct w as [Γ [B [[m mB] d]]]. exact (snd (uniq_ty d) X A m mB).
    - intros Y X s. pose proof (tsub_rep s) as w. strip_truncations.
      destruct w as [Δ [Γ [γ [[[n m] ms] d]]]]. exact (snd (uniq_sub d) Y X s n m ms).
    - intros X A t. pose proof (ttm_rep t) as w. strip_truncations.
      destruct w as [Γ [B [a [[[m mB] mt] d]]]]. exact (snd (uniq_tm d) X A t m mB mt).
  Qed.

  (** The morphisms agree at the class of [1 · o]. *)
  Example term_cwf_mor_agree_one_base
    : cm_fun G1 (tctx_cl rc_one_base (ce_ext ce_one te_base))
      = cm_fun G2 (tctx_cl rc_one_base (ce_ext ce_one te_base))
    := fst (fst (fst term_cwf_mor_agree)) _.

End Unique.
