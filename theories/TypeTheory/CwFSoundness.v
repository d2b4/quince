(** Soundness of the interpretation of [CwFInterp]: every derivable
    judgment of [CwFCalculus] is sound in the sense of [CwFSound]. In
    a category with families with a unit type, extensional identity
    types, Π- and Σ-types and a closed base type, a derivable context is
    defined as some telescope, and both sides of a derivable equation of
    types, substitutions or terms are defined there with one value. The
    proof is one mutual [Fixpoint] over the four judgment families,
    sending each rule to its closure lemma in [CwFSound], [CwFSoundSub],
    [CwFSoundUnitId], [CwFSoundPi] or [CwFSoundSigma]; explicit
    substitution means no substitution lemma is needed. The judgments
    are those without a universe, so each universe rule is refuted by
    its premise [false = true], and the theorem holds at every partial
    universe [V] of [CwFInterp]: the interpretation of the rest of the
    calculus does not read it.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), Theorem 3.35, as [CwFSound] does.

    Contents:
    1. The four judgment families
    2. Soundness

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverseStr, CwFUnit, CwFIdentity, CwFPi, CwFSigma, CwFCalculus,
    CwFTelescope, CwFInterp, CwFSound, CwFSoundSub, CwFSoundUnitId,
    CwFSoundPi, CwFSoundSigma; Categories Category, Functor; HoTT Basics, Types.Bool.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.Bool.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF CwFUniverseStr CwFUnit CwFIdentity CwFPi CwFSigma CwFCalculus
  CwFTelescope CwFInterp CwFSound CwFSoundSub CwFSoundUnitId CwFSoundPi CwFSoundSigma.

Section Soundness.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (V : Partial (UnivCodesStr N1 P S)).

  Local Notation SCtxEq := (SCtxEq M N1 I P S ob V).
  Local Notation STyEq := (STyEq M N1 I P S ob V).
  Local Notation SSubEq := (SSubEq M N1 I P S ob V).
  Local Notation STmEq := (STmEq M N1 I P S ob V).

  (** * 1. The four judgment families *)

  Fixpoint sound_ctx {Γ Γ' : RCtx} (d : CtxEq Γ Γ') {struct d} : SCtxEq Γ Γ'
    := match d with
       | ce_trans _ _ _ d1 d2 => sound_ce_trans M N1 I P S ob V (sound_ctx d1) (sound_ctx d2)
       | ce_sym _ _ d1 => sound_ce_sym M N1 I P S ob V (sound_ctx d1)
       | ce_one => sound_ce_one M N1 I P S ob V
       | ce_ext _ _ _ _ d1 d2 => sound_ce_ext M N1 I P S ob V (sound_ctx d1) (sound_ty d2)
       end
  with sound_ty {Γ : RCtx} {A A' : RTy} (d : TyEq Γ A A') {struct d} : STyEq Γ A A'
    := match d with
       | te_trans _ _ _ _ d1 d2 => sound_te_trans M N1 I P S ob V (sound_ty d1) (sound_ty d2)
       | te_sym _ _ _ d1 => sound_te_sym M N1 I P S ob V (sound_ty d1)
       | te_pres _ _ _ _ d1 d2 => sound_te_pres M N1 I P S ob V (sound_ctx d1) (sound_ty d2)
       | te_sub _ _ _ _ _ _ d1 d2 => sound_te_sub M N1 I P S ob V (sound_ty d1) (sound_sub d2)
       | te_comp _ _ _ _ _ _ d1 d2 d3 => sound_te_comp M N1 I P S ob V (sound_ty d1) (sound_sub d2)
           (sound_sub d3)
       | te_id _ _ d1 => sound_te_id M N1 I P S ob V (sound_ty d1)
       | te_base => sound_te_base M N1 I P S ob V
       | te_unit _ d1 => sound_te_unit M N1 I P S ob V (sound_ctx d1)
       | te_unit_sub _ _ _ d1 => sound_te_unit_sub M N1 I P S ob V (sound_sub d1)
       | te_eq _ _ _ _ _ _ _ d1 d2 d3 => sound_te_eq M N1 I P S ob V (sound_ty d1) (sound_tm d2)
           (sound_tm d3)
       | te_eq_sub _ _ _ _ _ _ d1 d2 d3 d4 => sound_te_eq_sub M N1 I P S ob V (sound_ty d1)
           (sound_tm d2) (sound_tm d3) (sound_sub d4)
       | te_pi _ _ _ _ _ d1 d2 => sound_te_pi M N1 I P S ob V (sound_ty d1) (sound_ty d2)
       | te_pi_sub _ _ _ _ _ d1 d2 => sound_te_pi_sub M N1 I P S ob V (sound_ty d1) (sound_sub d2)
       | te_sig _ _ _ _ _ d1 d2 => sound_te_sig M N1 I P S ob V (sound_ty d1) (sound_ty d2)
       | te_sig_sub _ _ _ _ _ d1 d2 => sound_te_sig_sub M N1 I P S ob V (sound_ty d1)
           (sound_sub d2)
       | te_univ _ e _ | te_univ_sub _ _ _ e _ | te_el _ _ _ e _ _ | te_el_sub _ _ _ _ e _ _
       | te_el_cunit _ e _ | te_el_cpi _ _ _ e _ _ _ | te_el_csig _ _ _ e _ _ _ =>
           match false_ne_true e with end
       end
  with sound_sub {Δ : RCtx} {γ γ' : RSub} {Γ : RCtx} (d : SubEq Δ γ γ' Γ) {struct d}
    : SSubEq Δ γ γ' Γ
    := match d with
       | se_trans _ _ _ _ _ d1 d2 => sound_se_trans M N1 I P S ob V (sound_sub d1)
           (sound_sub d2)
       | se_sym _ _ _ _ d1 => sound_se_sym M N1 I P S ob V (sound_sub d1)
       | se_pres _ _ _ _ _ _ d1 d2 d3 => sound_se_pres M N1 I P S ob V (sound_ctx d1) (sound_ctx d2)
           (sound_sub d3)
       | se_id _ _ d1 => sound_se_id M N1 I P S ob V (sound_ctx d1)
       | se_bang _ _ d1 => sound_se_bang M N1 I P S ob V (sound_ctx d1)
       | se_comp _ _ _ _ _ _ _ d1 d2 => sound_se_comp M N1 I P S ob V (sound_sub d1) (sound_sub d2)
       | se_p _ _ _ d1 => sound_se_p M N1 I P S ob V (sound_ty d1)
       | se_pair _ _ _ _ _ _ _ _ d1 d2 d3 =>
           sound_se_pair M N1 I P S ob V (sound_ty d1) (sound_sub d2)
           (sound_tm d3)
       | se_assoc _ _ _ _ _ _ _ d1 d2 d3 => sound_se_assoc M N1 I P S ob V (sound_sub d1)
           (sound_sub d2) (sound_sub d3)
       | se_idl _ _ _ d1 => sound_se_idl M N1 I P S ob V (sound_sub d1)
       | se_idr _ _ _ d1 => sound_se_idr M N1 I P S ob V (sound_sub d1)
       | se_bang_eta _ _ d1 => sound_se_bang_eta M N1 I P S ob V (sound_sub d1)
       | se_p_pair _ _ _ _ _ d1 d2 d3 => sound_se_p_pair M N1 I P S ob V (sound_ty d1)
           (sound_sub d2) (sound_tm d3)
       | se_pair_eta _ _ _ _ d1 => sound_se_pair_eta M N1 I P S ob V (sound_sub d1)
       end
  with sound_tm {Γ : RCtx} {a a' : RTm} {A : RTy} (d : TmEq Γ a a' A) {struct d}
    : STmEq Γ a a' A
    := match d with
       | me_trans _ _ _ _ _ d1 d2 => sound_me_trans M N1 I P S ob V (sound_tm d1) (sound_tm d2)
       | me_sym _ _ _ _ d1 => sound_me_sym M N1 I P S ob V (sound_tm d1)
       | me_pres _ _ _ _ _ _ d1 d2 d3 => sound_me_pres M N1 I P S ob V (sound_ctx d1) (sound_ty d2)
           (sound_tm d3)
       | me_sub _ _ _ _ _ _ _ d1 d2 => sound_me_sub M N1 I P S ob V (sound_tm d1) (sound_sub d2)
       | me_q _ _ _ d1 => sound_me_q M N1 I P S ob V (sound_ty d1)
       | me_comp _ _ _ _ _ _ _ d1 d2 d3 => sound_me_comp M N1 I P S ob V (sound_tm d1)
           (sound_sub d2) (sound_sub d3)
       | me_id _ _ _ d1 => sound_me_id M N1 I P S ob V (sound_tm d1)
       | me_q_pair _ _ _ _ _ d1 d2 d3 => sound_me_q_pair M N1 I P S ob V (sound_ty d1)
           (sound_sub d2) (sound_tm d3)
       | me_tt _ d1 => sound_me_tt M N1 I P S ob V (sound_ctx d1)
       | me_unit_eta _ _ d1 => sound_me_unit_eta M N1 I P S ob V (sound_tm d1)
       | me_refl _ _ _ _ d1 => sound_me_refl M N1 I P S ob V (sound_tm d1)
       | me_reflect _ _ _ _ _ d1 d2 d3 => sound_me_reflect M N1 I P S ob V (sound_tm d1)
           (sound_tm d2) (sound_tm d3)
       | me_eq_uip _ _ _ _ _ d1 => sound_me_eq_uip M N1 I P S ob V (sound_tm d1)
       | me_lam _ _ _ _ _ _ d1 d2 => sound_me_lam M N1 I P S ob V (sound_ty d1) (sound_tm d2)
       | me_unlam _ _ _ _ _ _ d1 d2 => sound_me_unlam M N1 I P S ob V (sound_ty d1) (sound_tm d2)
       | me_pi_beta _ _ _ _ d1 => sound_me_pi_beta M N1 I P S ob V (sound_tm d1)
       | me_pi_eta _ _ _ _ d1 => sound_me_pi_eta M N1 I P S ob V (sound_tm d1)
       | me_lam_sub _ _ _ _ _ _ d1 d2 d3 => sound_me_lam_sub M N1 I P S ob V (sound_ty d1)
           (sound_tm d2) (sound_sub d3)
       | me_pair _ _ _ _ _ _ _ _ d1 d2 d3 => sound_me_pair M N1 I P S ob V (sound_ty d1) (sound_tm d2)
           (sound_tm d3)
       | me_fst _ _ _ _ _ _ _ d1 d2 d3 => sound_me_fst M N1 I P S ob V (sound_ty d1) (sound_ty d2)
           (sound_tm d3)
       | me_snd _ _ _ _ _ _ _ d1 d2 d3 => sound_me_snd M N1 I P S ob V (sound_ty d1) (sound_ty d2)
           (sound_tm d3)
       | me_sig_fst_beta _ _ _ _ _ d1 d2 d3 => sound_me_sig_fst_beta M N1 I P S ob V (sound_ty d1)
           (sound_tm d2) (sound_tm d3)
       | me_sig_snd_beta _ _ _ _ _ d1 d2 d3 => sound_me_sig_snd_beta M N1 I P S ob V (sound_ty d1)
           (sound_tm d2) (sound_tm d3)
       | me_sig_eta _ _ _ _ d1 d2 => sound_me_sig_eta M N1 I P S ob V (sound_ty d1)
           (sound_tm d2)
       | me_pair_sub _ _ _ _ _ _ _ d1 d2 d3 d4 => sound_me_pair_sub M N1 I P S ob V (sound_ty d1)
           (sound_tm d2) (sound_tm d3) (sound_sub d4)
       | me_cunit _ e _ | me_cunit_sub _ _ _ e _ | me_cpi _ _ _ _ _ e _ _
       | me_cpi_sub _ _ _ _ _ e _ _ _ | me_csig _ _ _ _ _ e _ _ | me_csig_sub _ _ _ _ _ e _ _ _ =>
           match false_ne_true e with end
       end.

  (** * 2. Soundness *)

  (** Every derivable judgment is sound. *)
  Theorem cwf_soundness
    : (forall Γ Γ', CtxEq Γ Γ' -> SCtxEq Γ Γ')
      * (forall Γ A A', TyEq Γ A A' -> STyEq Γ A A')
      * (forall Δ γ γ' Γ, SubEq Δ γ γ' Γ -> SSubEq Δ γ γ' Γ)
      * (forall Γ a a' A, TmEq Γ a a' A -> STmEq Γ a a' A).
  Proof. exact (@sound_ctx, @sound_ty, @sound_sub, @sound_tm). Qed.

  (** The derivation of [1 · o ⊢] interprets [1 · o] as [1] extended by [o]. *)
  Example sound_ctx_one_base : (sound_ctx ctx_wf_one_base).1 = sext (sempty M) ob
    := pdef_unique (fst (sound_ctx ctx_wf_one_base).2) (pdef_int_ctx_one_base M N1 I P S ob V).

End Soundness.
