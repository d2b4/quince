(** Uniqueness of 2-cells out of the term model. Over a category with
    families [M] with a unit type, extensional identity types, Π- and
    Σ-types and a closed base type [o], let [Q] be a pseudo cwf-morphism
    from the term model preserving these structures. Any two pseudo
    cwf-transformations [(φ, ψ)] and [(φ', ψ')] from [term_pseudo_mor]
    to [Q] satisfying the condition on the base type are equal.

    The proof is one mutual [Fixpoint] over the judgment families of
    [CwFCalculus] for contexts, types and substitutions, as in
    [CwFTermUnique]. Since [ψ] is fixed by [φ]
    ([pt_psi_agree], [pt_phi_ext_agree]), the motive is the agreement of
    [φ] alone: at every class with a member [Γ] for a context, and at
    every class [X · T] with [X ∋ Γ] and [T ∋ A] for a type. Each type
    former goes to its case in [CwFPseudoTransUnique] or
    [CwFPseudoTransPi]; [term_pseudo_mor] is the pseudo morphism of a
    strict Π-preserving morphism, as [pt_psi_pi_agree] needs.

    Original, following Castellan, Clairambault and Dybjer,
    "Undecidability of equality in the free locally cartesian closed
    category (extended version)", Logical Methods in Computer Science
    13(4), 2017, arXiv 1504.03995v3, section 3.4.2 (page 14): "We prove
    the following by induction: if [Γ = Γ' ⊢], then [φ_Γ = φ'_Γ]; if
    [Γ ⊢ A = A'], then [ψ_A = ψ'_A]", with the cases for the type formers of
    section 4.4.2 (page 27). It gives the uniqueness half of the 2-cell
    part of bi-initiality, arXiv 1904.00827v2, Theorem 10 (page 43).

    Contents:
    1. Agreement of [φ] at members
    2. The type formers
    3. The judgment families
    4. Uniqueness

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor NaturalTransformation.
From Quince.TypeTheory Require Import CwF CwFUnit CwFIdentity CwFPi CwFSigma CwFCalculus
  CwFCalculusBoundary CwFTermClasses CwFTermCategory CwFTermTypes CwFTermModel CwFTermUnitId
  CwFTermPi CwFTermSigma CwFTermProj CwFTermMor CwFTermMorPi CwFTermAgree CwFPseudoMor
  CwFMorPseudo CwFPseudoTrans CwFPseudoTransPi CwFPseudoTransUnique CwFTermPseudo.

Section TermTrans.

  Context `{Univalence} {C : PreCategory} {M : CwF C}
    (U : UnitStr M) (J : IdStr M) (PS : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (Q : PseudoCwFMor term_cwf M) (hQ : PseudoPreservesTermStr U J PS ob Q)
    (s t : PseudoCwFTrans (term_pseudo_mor U J PS S ob) Q).

  Local Notation T0 := (term_pseudo_mor U J PS S ob).
  Local Notation hb0 := (fst (fst (fst (term_pseudo_preserves U J PS S ob)))).
  Local Notation hb := (fst (fst (fst hQ))).

  Context (bs : PseudoTransBase term_cwf_base ob hb0 hb s)
    (bt : PseudoTransBase term_cwf_base ob hb0 hb t).

  Local Instance ispseudocwfmor_target : IsPseudoCwFMor Q := pcm_coh _ _ Q.

  Local Notation psi_of eΓ eX := (pt_psi_agree T0 Q s t _ eΓ eX).

  (** * 1. Agreement of [φ] at members *)

  Definition PhiCtxAt (Γ : RCtx) : Type
    := forall X : TCtxU false, CIn X Γ -> pt_phi s X = pt_phi t X.

  Definition PhiTyAt (Γ : RCtx) (A : RTy) : Type
    := forall (X : TCtxU false) (T : TTy X), CIn X Γ -> PIn T A
         -> pt_phi s (text X T) = pt_phi t (text X T).

  Example phi_ty_at_unfold (Γ : RCtx) (A : RTy)
    : PhiTyAt Γ A = forall (X : TCtxU false) (T : TTy X), CIn X Γ -> PIn T A
                      -> pt_phi s (text X T) = pt_phi t (text X T)
    := idpath.

  (** Agreement at every type of a context. *)
  Fixpoint PhiCtxAll (Γ : RCtx) : Type
    := match Γ with
       | rc_one => Unit
       | rc_ext Γ0 A => PhiCtxAll Γ0 * PhiTyAt Γ0 A
       end.

  Example phi_ctx_all_one_base : PhiCtxAll rc_one_base = (Unit * PhiTyAt rc_one rt_base)
    := idpath.

  Lemma phi_ctx_at_one : PhiCtxAt rc_one.
  Proof.
    intros X m. destruct (pin_path _ cin_one m). exact (pt_phi_empty_agree T0 Q s t).
  Qed.

  Lemma phi_ctx_at_ext {Γ : RCtx} {A : RTy} (hA : PhiTyAt Γ A) : PhiCtxAt (rc_ext Γ A).
  Proof.
    intros Y n. pose proof (cin_ext_inv n) as w. strip_truncations.
    destruct w as [X [T [[m mT] e]]]. destruct e. exact (hA X T m mT).
  Qed.

  Lemma phi_ctx_all_at {Γ : RCtx} (h : PhiCtxAll Γ) : PhiCtxAt Γ.
  Proof.
    induction Γ as [| Γ IH A].
    - exact phi_ctx_at_one.
    - exact (phi_ctx_at_ext (snd h)).
  Qed.

  Lemma phi_ctx_all_fst {Γ : RCtx} {A : RTy} (h : PhiCtxAll (rc_ext Γ A)) : PhiCtxAt Γ.
  Proof. exact (phi_ctx_all_at (fst h)). Qed.

  Lemma phi_ty_at_eq {Γ : RCtx} {A A' : RTy} (d : TyEqU false Γ A A') (h : PhiTyAt Γ A)
    : PhiTyAt Γ A'.
  Proof.
    intros X T m mT. apply (h X T m).
    exact (pin_pres _ (ty_rel_sym X) (ty_rel_trans X) mT (tr (tr (Γ; (m, te_sym d))))).
  Qed.

  Lemma phi_ty_at_ctx {Γ Γ' : RCtx} {A : RTy} (d : CtxEqU false Γ Γ') (h : PhiTyAt Γ A)
    : PhiTyAt Γ' A.
  Proof. exact (fun X T m mT => h X T (cin_pres d m) mT). Qed.

  Lemma phi_ctx_all_eq {Γ Γ' : RCtx} (d : CtxEqU false Γ Γ') (h : PhiCtxAll Γ) : PhiCtxAll Γ'.
  Proof.
    revert Γ' d. induction Γ as [| Γ IH A]; intros [| Γ' A'] d.
    - exact tt.
    - exact (Empty_rec (ctx_one_ne_ext d)).
    - exact (Empty_rec (ctx_one_ne_ext (ce_sym d))).
    - destruct (ctx_ext_inv d) as [dΓ dA].
      exact (IH (fst h) Γ' dΓ, phi_ty_at_ctx dΓ (phi_ty_at_eq dA (snd h))).
  Qed.

  (** * 2. The type formers *)

  Lemma phi_ty_at_base : PhiTyAt rc_one rt_base.
  Proof.
    intros X T m mT. destruct (pin_path _ cin_one m).
    destruct (pin_path _ (pin_tty_cl cin_one te_base) mT).
    exact (pt_phi_ext_agree T0 Q s t _ (pt_phi_empty_agree T0 Q s t)
             (pt_psi_base_agree T0 Q s t _ _ hb0 hb bs bt _)).
  Qed.

  (** The unit type: at most one morphism into [1]. *)
  Lemma phi_ty_at_unit {Γ : RCtx} (hΓ : PhiCtxAt Γ) : PhiTyAt Γ rt_unit.
  Proof.
    intros X T m mT. destruct (pin_path _ (pin_tunit X) mT).
    exact (pt_phi_ext_agree T0 Q s t _ (hΓ X m)
             (pt_psi_unit_agree T0 Q s t term_unit_str U (snd (fst (fst hQ))) (hΓ X m))).
  Qed.

  (** [I_A(a, b)]: at most one morphism into it. *)
  Lemma phi_ty_at_id {Γ : RCtx} {A : RTy} {a b : RTm} (da : TmWfU false Γ a A)
    (db : TmWfU false Γ b A) (hΓ : PhiCtxAt Γ)
    : PhiTyAt Γ (rt_eq A a b).
  Proof.
    intros X T m mT. pose (mA := pin_tty_cl m (tm_eq_ty da)).
    destruct (pin_path _ (pin_teq mA (pin_ttm_cl m mA da) (pin_ttm_cl m mA db)) mT).
    exact (pt_phi_ext_agree T0 Q s t _ (hΓ X m)
             (pt_psi_id_agree T0 Q s t term_id_str J (snd (fst hQ)) _ _ _ (hΓ X m))).
  Qed.

  (** [Π(A, B)], by Lemmas 4.23 and 4.24. *)
  Lemma phi_ty_at_pi {Γ : RCtx} {A B : RTy} (dB : TyWfU false (rc_ext Γ A) B)
    (hΓ : PhiCtxAt Γ) (hA : PhiTyAt Γ A) (hB : PhiTyAt (rc_ext Γ A) B)
    : PhiTyAt Γ (rt_pi A B).
  Proof.
    intros X T m mT. pose (mA := pin_tty_cl m (ctx_ext_wf_ty (ty_eq_ctx dB))).
    pose (m' := cin_text m mA). pose (mB := pin_tty_cl m' dB).
    destruct (pin_path _ (pin_tpi mA mB) mT).
    exact (pt_phi_pi_agree (term_cwf_mor M U J PS S ob) (term_cwf_mor_pi M U J PS S ob) Q s t
             _ _ (hΓ X m) (hA _ _ m mA) (hB _ _ m' mB)).
  Qed.

  (** [Σ(A, B)]: [Γ.Σ(A, B)] is a retract of [Γ.A.B]. *)
  Lemma phi_ty_at_sig {Γ : RCtx} {A B : RTy} (dB : TyWfU false (rc_ext Γ A) B)
    (hB : PhiTyAt (rc_ext Γ A) B)
    : PhiTyAt Γ (rt_sig A B).
  Proof.
    intros X T m mT. pose (mA := pin_tty_cl m (ctx_ext_wf_ty (ty_eq_ctx dB))).
    pose (m' := cin_text m mA). pose (mB := pin_tty_cl m' dB).
    destruct (pin_path _ (pin_tsig mA mB) mT).
    exact (pt_phi_sigma_agree T0 Q s t term_sigma_str _ _ (hB _ _ m' mB)).
  Qed.

  (** [A[γ]], by Lemma B.2. *)
  Lemma phi_ty_at_sub {Δ Γ : RCtx} {A : RTy} {γ : RSub} (dA : TyWfU false Γ A)
    (dγ : SubWfU false Δ γ Γ) (hΔ : PhiCtxAt Δ) (hΓ : PhiCtxAt Γ) (hA : PhiTyAt Γ A)
    : PhiTyAt Δ (rt_sub A γ).
  Proof.
    intros Y T n mT. pose (m := cin_cl Γ (ty_eq_ctx dA)).
    destruct (pin_path _ (pin_tty_sub (pin_tty_cl m dA) (pin_tsub_cl n m dγ)) mT).
    exact (pt_phi_ext_agree T0 Q s t _ (hΔ Y n)
             (pt_psi_subst_agree T0 Q s t (tsub_cl n m dγ) _ (hΓ _ m) (hΔ Y n)
                (psi_of (hΓ _ m) (hA _ _ m (pin_tty_cl m dA))))).
  Qed.

  (** * 3. The judgment families

      A term's derivation is never needed: no type former's case asks
      for agreement at a term, so the fixpoint runs over the context,
      type and substitution judgments, and a term premise is only
      read for its type ([tm_eq_wf_l], [tm_eq_ty]). *)

  Local Notation AC := PhiCtxAll.
  Local Notation cat := phi_ctx_all_at.
  Local Notation cmv := phi_ctx_all_eq.
  Local Notation tyl := ty_eq_wf_l.
  Local Notation subl := sub_eq_wf_l.
  Local Notation tml := tm_eq_wf_l.
  Local Notation ty_eq := phi_ty_at_eq.
  Local Notation ty_sub := phi_ty_at_sub.
  Local Notation no e := (Empty_rec (false_ne_true e)).

  Fixpoint pt_uniq_ctx {Γ Γ' : RCtx} (d : CtxEqU false Γ Γ') {struct d} : AC Γ
    := match d with
       | ce_trans _ _ _ d1 _ => pt_uniq_ctx d1
       | ce_sym _ _ d1 => cmv d1 (pt_uniq_ctx d1)
       | ce_one => tt
       | ce_ext _ _ _ _ _ d2 => pt_uniq_ty d2
       end
  with pt_uniq_ty {Γ : RCtx} {A A' : RTy} (d : TyEqU false Γ A A') {struct d}
    : AC Γ * PhiTyAt Γ A
    := match d with
       | te_trans _ _ _ _ d1 _ => pt_uniq_ty d1
       | te_sym _ _ _ d1 => (fst (pt_uniq_ty d1), ty_eq d1 (snd (pt_uniq_ty d1)))
       | te_pres _ _ _ _ d1 d2 => (cmv d1 (pt_uniq_ctx d1), phi_ty_at_ctx d1 (snd (pt_uniq_ty d2)))
       | te_sub _ _ _ _ _ _ d1 d2 => let '(hΔ, hΓ) := pt_uniq_sub d2 in
           (hΔ, ty_sub (tyl d1) (subl d2) (cat hΔ) (cat hΓ) (snd (pt_uniq_ty d1)))
       | te_comp _ _ _ _ _ _ d1 d2 d3 =>
           let '(_, hΓ) := pt_uniq_sub d2 in let '(hΘ, _) := pt_uniq_sub d3 in
           (hΘ, ty_sub d1 (se_comp d3 d2) (cat hΘ) (cat hΓ) (snd (pt_uniq_ty d1)))
       | te_id _ _ d1 => let '(hΓ, hA) := pt_uniq_ty d1 in
           (hΓ, ty_sub d1 (se_id (ty_eq_ctx d1)) (cat hΓ) (cat hΓ) hA)
       | te_base => (tt, phi_ty_at_base)
       | te_unit _ d1 => let hΓ := pt_uniq_ctx d1 in (hΓ, phi_ty_at_unit (cat hΓ))
       | te_unit_sub _ _ _ d1 => let '(hΔ, _) := pt_uniq_sub d1 in
           (hΔ, ty_eq (te_sym (te_unit_sub d1)) (phi_ty_at_unit (cat hΔ)))
       | te_eq _ _ _ _ _ _ _ d1 d2 d3 =>
           let hΓ := fst (pt_uniq_ty d1) in (hΓ, phi_ty_at_id (tml d2) (tml d3) (cat hΓ))
       | te_eq_sub _ _ _ _ _ _ d1 d2 d3 d4 => let '(hΔ, hΓ) := pt_uniq_sub d4 in
           (hΔ, ty_sub (te_eq d1 d2 d3) d4 (cat hΔ) (cat hΓ) (phi_ty_at_id d2 d3 (cat hΓ)))
       | te_pi _ _ _ _ _ _ d2 => let '((hΓ, hA), hB) := pt_uniq_ty d2 in
           (hΓ, phi_ty_at_pi (tyl d2) (cat hΓ) hA hB)
       | te_pi_sub _ _ _ _ _ d1 d2 =>
           let '((hΓ, hA), hB) := pt_uniq_ty d1 in let '(hΔ, _) := pt_uniq_sub d2 in
           (hΔ, ty_sub (te_pi (ctx_ext_wf_ty (ty_eq_ctx d1)) d1) d2 (cat hΔ) (cat hΓ)
                  (phi_ty_at_pi d1 (cat hΓ) hA hB))
       | te_sig _ _ _ _ _ _ d2 => let '((hΓ, _), hB) := pt_uniq_ty d2 in
           (hΓ, phi_ty_at_sig (tyl d2) hB)
       | te_sig_sub _ _ _ _ _ d1 d2 =>
           let '((hΓ, _), hB) := pt_uniq_ty d1 in let '(hΔ, _) := pt_uniq_sub d2 in
           (hΔ, ty_sub (te_sig (ctx_ext_wf_ty (ty_eq_ctx d1)) d1) d2 (cat hΔ) (cat hΓ)
                  (phi_ty_at_sig d1 hB))
       | te_univ _ e _ => no e
       | te_univ_sub _ _ _ e _ => no e
       | te_el _ _ _ e _ _ => no e
       | te_el_sub _ _ _ _ e _ _ => no e
       | te_el_cunit _ e _ => no e
       | te_el_cpi _ _ _ e _ _ _ => no e
       | te_el_csig _ _ _ e _ _ _ => no e
       end
  with pt_uniq_sub {Δ : RCtx} {γ γ' : RSub} {Γ : RCtx} (d : SubEqU false Δ γ γ' Γ) {struct d}
    : AC Δ * AC Γ
    := match d with
       | se_trans _ _ _ _ _ d1 _ => pt_uniq_sub d1
       | se_sym _ _ _ _ d1 => pt_uniq_sub d1
       | se_pres _ _ _ _ _ _ d1 d2 _ => (cmv d1 (pt_uniq_ctx d1), cmv d2 (pt_uniq_ctx d2))
       | se_id _ _ d1 => (pt_uniq_ctx d1, pt_uniq_ctx d1)
       | se_bang _ _ d1 => (pt_uniq_ctx d1, tt)
       | se_comp _ _ _ _ _ _ _ d1 d2 => (fst (pt_uniq_sub d1), snd (pt_uniq_sub d2))
       | se_p _ _ _ d1 => let '(hΓ, hA) := pt_uniq_ty d1 in ((hΓ, hA), hΓ)
       | se_pair _ _ _ _ _ _ _ _ d1 d2 _ => let '(hΔ, hΓ) := pt_uniq_sub d2 in
           (hΔ, (hΓ, snd (pt_uniq_ty d1)))
       | se_assoc _ _ _ _ _ _ _ d1 _ d3 => (fst (pt_uniq_sub d3), snd (pt_uniq_sub d1))
       | se_idl _ _ _ d1 => pt_uniq_sub d1
       | se_idr _ _ _ d1 => pt_uniq_sub d1
       | se_bang_eta _ _ d1 => pt_uniq_sub d1
       | se_p_pair _ _ _ _ _ _ d2 _ => pt_uniq_sub d2
       | se_pair_eta _ _ _ _ d1 => pt_uniq_sub d1
       end.

  (** * 4. Uniqueness *)

  (** [φ] agrees at every class of contexts. *)
  Theorem pt_phi_term_agree (X : TCtxU false) : pt_phi s X = pt_phi t X.
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    pose proof m.1 as d. strip_truncations. exact (cat (pt_uniq_ctx d) X m).
  Qed.

  (** Any two 2-cells over the base type out of [term_pseudo_mor] are equal. *)
  Theorem term_pseudo_trans_unique : s = t.
  Proof. exact (path_pseudo_trans T0 Q s t (path_nattrans (pt_phi s) (pt_phi t) pt_phi_term_agree)). Qed.

  (** At [1 · o], the class of the base type in the empty context. *)
  Example pt_phi_term_agree_one_base
    : pt_phi s (tctx_cl rc_one_base (ce_ext ce_one te_base))
      = pt_phi t (tctx_cl rc_one_base (ce_ext ce_one te_base))
    := pt_phi_term_agree _.

End TermTrans.
