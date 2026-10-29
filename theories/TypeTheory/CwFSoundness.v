(** Soundness of the interpretation of [CwFInterp]: every derivable
    judgment of [CwFCalculus] is sound in the sense of [CwFSound]. In
    a category with families with a unit type, extensional identity
    types, Π- and Σ-types and a closed base type, a derivable context is
    defined as some telescope, and both sides of a derivable equation of
    types, substitutions or terms are defined there with one value. The
    proof is one mutual [Fixpoint] over the four judgment families at
    a flag [u], sending each rule to its closure lemma in [CwFSound],
    [CwFSoundSub], [CwFSoundUnitId], [CwFSoundPi], [CwFSoundSigma],
    [CwFSoundUniv] or [CwFSoundCodes]; explicit substitution means no
    substitution lemma is needed. A universe rule has the premise
    [u = true], which the fixpoint is given a map from to a value [U]
    of the partial universe [V] of [CwFInterp]. At [false] no value is
    asked for ([univ_at_false]), so the judgments without a universe
    are sound at every [V] ([cwf_soundness]); at [true] and the
    universe [U] given as [pret U], every judgment with a universe is
    sound ([cwf_soundness_univ]).

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), Theorem 3.35, as [CwFSound] does, with the universe
    of section 2.1.6.

    Contents:
    1. The four judgment families
    2. Soundness, at either flag

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverseStr, CwFUnit, CwFIdentity, CwFPi, CwFSigma, CwFCalculus,
    CwFTelescope, CwFInterp, CwFSound, CwFSoundSub, CwFSoundUnitId,
    CwFSoundPi, CwFSoundSigma, CwFValueUniv, CwFSoundUniv, CwFSoundCodes;
    Categories Category, Functor; HoTT Basics, Types.Bool.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.Bool.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF CwFUniverseStr CwFUnit CwFIdentity CwFPi CwFSigma CwFCalculus
  CwFTelescope CwFInterp CwFSound CwFSoundSub CwFSoundUnitId CwFSoundPi CwFSoundSigma
  CwFValueUniv CwFSoundUniv CwFSoundCodes.

Section Soundness.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (V : Partial (UnivCodesStr N1 P S)) (u : Bool)
    (w : u = true -> {U : UnivCodesStr N1 P S & PDef V U}).

  Local Notation SCtxEq := (SCtxEq M N1 I P S ob V).
  Local Notation STyEq := (STyEq M N1 I P S ob V).
  Local Notation SSubEq := (SSubEq M N1 I P S ob V).
  Local Notation STmEq := (STmEq M N1 I P S ob V).

  (** * 1. The four judgment families *)

  Fixpoint sound_ctx_u {Γ Γ' : RCtx} (d : CtxEqU u Γ Γ') {struct d} : SCtxEq Γ Γ'
    := match d with
       | ce_trans _ _ _ d1 d2 => sound_ce_trans M N1 I P S ob V (sound_ctx_u d1) (sound_ctx_u d2)
       | ce_sym _ _ d1 => sound_ce_sym M N1 I P S ob V (sound_ctx_u d1)
       | ce_one => sound_ce_one M N1 I P S ob V
       | ce_ext _ _ _ _ d1 d2 => sound_ce_ext M N1 I P S ob V (sound_ctx_u d1) (sound_ty_u d2)
       end
  with sound_ty_u {Γ : RCtx} {A A' : RTy} (d : TyEqU u Γ A A') {struct d} : STyEq Γ A A'
    := match d with
       | te_trans _ _ _ _ d1 d2 => sound_te_trans M N1 I P S ob V (sound_ty_u d1) (sound_ty_u d2)
       | te_sym _ _ _ d1 => sound_te_sym M N1 I P S ob V (sound_ty_u d1)
       | te_pres _ _ _ _ d1 d2 => sound_te_pres M N1 I P S ob V (sound_ctx_u d1) (sound_ty_u d2)
       | te_sub _ _ _ _ _ _ d1 d2 => sound_te_sub M N1 I P S ob V (sound_ty_u d1) (sound_sub_u d2)
       | te_comp _ _ _ _ _ _ d1 d2 d3 => sound_te_comp M N1 I P S ob V (sound_ty_u d1) (sound_sub_u d2)
           (sound_sub_u d3)
       | te_id _ _ d1 => sound_te_id M N1 I P S ob V (sound_ty_u d1)
       | te_base => sound_te_base M N1 I P S ob V
       | te_unit _ d1 => sound_te_unit M N1 I P S ob V (sound_ctx_u d1)
       | te_unit_sub _ _ _ d1 => sound_te_unit_sub M N1 I P S ob V (sound_sub_u d1)
       | te_eq _ _ _ _ _ _ _ d1 d2 d3 => sound_te_eq M N1 I P S ob V (sound_ty_u d1) (sound_tm_u d2) (sound_tm_u d3)
       | te_eq_sub _ _ _ _ _ _ d1 d2 d3 d4 => sound_te_eq_sub M N1 I P S ob V (sound_ty_u d1)
           (sound_tm_u d2) (sound_tm_u d3) (sound_sub_u d4)
       | te_pi _ _ _ _ _ d1 d2 => sound_te_pi M N1 I P S ob V (sound_ty_u d1) (sound_ty_u d2)
       | te_pi_sub _ _ _ _ _ d1 d2 => sound_te_pi_sub M N1 I P S ob V (sound_ty_u d1) (sound_sub_u d2)
       | te_sig _ _ _ _ _ d1 d2 => sound_te_sig M N1 I P S ob V (sound_ty_u d1) (sound_ty_u d2)
       | te_sig_sub _ _ _ _ _ d1 d2 => sound_te_sig_sub M N1 I P S ob V (sound_ty_u d1)
           (sound_sub_u d2)
       | te_univ _ e d1 => sound_te_univ M N1 I P S ob V (w e).1 (w e).2
           (sound_ctx_u d1)
       | te_univ_sub _ _ _ e d1 => sound_te_univ_sub M N1 I P S ob V (w e).1 (w e).2
           (sound_sub_u d1)
       | te_el _ _ _ e d1 d2 => sound_te_el M N1 I P S ob V (w e).1 (w e).2
           (sound_ctx_u d1) (sound_tm_u d2)
       | te_el_sub _ _ _ _ e d1 d2 => sound_te_el_sub M N1 I P S ob V (w e).1 (w e).2
           (sound_tm_u d1) (sound_sub_u d2)
       | te_el_cunit _ e d1 => sound_te_el_cunit M N1 I P S ob V (w e).1 (w e).2
           (sound_ctx_u d1)
       | te_el_cpi _ _ _ e d1 d2 d3 => sound_te_el_cpi M N1 I P S ob V (w e).1 (w e).2
           (sound_ctx_u d1) (sound_tm_u d2) (sound_tm_u d3)
       | te_el_csig _ _ _ e d1 d2 d3 => sound_te_el_csig M N1 I P S ob V (w e).1 (w e).2
           (sound_ctx_u d1) (sound_tm_u d2) (sound_tm_u d3)
       end
  with sound_sub_u {Δ : RCtx} {γ γ' : RSub} {Γ : RCtx} (d : SubEqU u Δ γ γ' Γ) {struct d}
    : SSubEq Δ γ γ' Γ
    := match d with
       | se_trans _ _ _ _ _ d1 d2 => sound_se_trans M N1 I P S ob V (sound_sub_u d1)
           (sound_sub_u d2)
       | se_sym _ _ _ _ d1 => sound_se_sym M N1 I P S ob V (sound_sub_u d1)
       | se_pres _ _ _ _ _ _ d1 d2 d3 => sound_se_pres M N1 I P S ob V (sound_ctx_u d1) (sound_ctx_u d2)
           (sound_sub_u d3)
       | se_id _ _ d1 => sound_se_id M N1 I P S ob V (sound_ctx_u d1)
       | se_bang _ _ d1 => sound_se_bang M N1 I P S ob V (sound_ctx_u d1)
       | se_comp _ _ _ _ _ _ _ d1 d2 => sound_se_comp M N1 I P S ob V (sound_sub_u d1) (sound_sub_u d2)
       | se_p _ _ _ d1 => sound_se_p M N1 I P S ob V (sound_ty_u d1)
       | se_pair _ _ _ _ _ _ _ _ d1 d2 d3 =>
           sound_se_pair M N1 I P S ob V (sound_ty_u d1) (sound_sub_u d2)
           (sound_tm_u d3)
       | se_assoc _ _ _ _ _ _ _ d1 d2 d3 => sound_se_assoc M N1 I P S ob V (sound_sub_u d1)
           (sound_sub_u d2) (sound_sub_u d3)
       | se_idl _ _ _ d1 => sound_se_idl M N1 I P S ob V (sound_sub_u d1)
       | se_idr _ _ _ d1 => sound_se_idr M N1 I P S ob V (sound_sub_u d1)
       | se_bang_eta _ _ d1 => sound_se_bang_eta M N1 I P S ob V (sound_sub_u d1)
       | se_p_pair _ _ _ _ _ d1 d2 d3 => sound_se_p_pair M N1 I P S ob V (sound_ty_u d1)
           (sound_sub_u d2) (sound_tm_u d3)
       | se_pair_eta _ _ _ _ d1 => sound_se_pair_eta M N1 I P S ob V (sound_sub_u d1)
       end
  with sound_tm_u {Γ : RCtx} {a a' : RTm} {A : RTy} (d : TmEqU u Γ a a' A) {struct d}
    : STmEq Γ a a' A
    := match d with
       | me_trans _ _ _ _ _ d1 d2 => sound_me_trans M N1 I P S ob V (sound_tm_u d1) (sound_tm_u d2)
       | me_sym _ _ _ _ d1 => sound_me_sym M N1 I P S ob V (sound_tm_u d1)
       | me_pres _ _ _ _ _ _ d1 d2 d3 => sound_me_pres M N1 I P S ob V (sound_ctx_u d1) (sound_ty_u d2)
           (sound_tm_u d3)
       | me_sub _ _ _ _ _ _ _ d1 d2 => sound_me_sub M N1 I P S ob V (sound_tm_u d1) (sound_sub_u d2)
       | me_q _ _ _ d1 => sound_me_q M N1 I P S ob V (sound_ty_u d1)
       | me_comp _ _ _ _ _ _ _ d1 d2 d3 => sound_me_comp M N1 I P S ob V (sound_tm_u d1)
           (sound_sub_u d2) (sound_sub_u d3)
       | me_id _ _ _ d1 => sound_me_id M N1 I P S ob V (sound_tm_u d1)
       | me_q_pair _ _ _ _ _ d1 d2 d3 => sound_me_q_pair M N1 I P S ob V (sound_ty_u d1)
           (sound_sub_u d2) (sound_tm_u d3)
       | me_tt _ d1 => sound_me_tt M N1 I P S ob V (sound_ctx_u d1)
       | me_unit_eta _ _ d1 => sound_me_unit_eta M N1 I P S ob V (sound_tm_u d1)
       | me_refl _ _ _ _ d1 => sound_me_refl M N1 I P S ob V (sound_tm_u d1)
       | me_reflect _ _ _ _ _ d1 d2 d3 => sound_me_reflect M N1 I P S ob V (sound_tm_u d1)
           (sound_tm_u d2) (sound_tm_u d3)
       | me_eq_uip _ _ _ _ _ d1 => sound_me_eq_uip M N1 I P S ob V (sound_tm_u d1)
       | me_lam _ _ _ _ _ _ d1 d2 => sound_me_lam M N1 I P S ob V (sound_ty_u d1) (sound_tm_u d2)
       | me_unlam _ _ _ _ _ _ d1 d2 => sound_me_unlam M N1 I P S ob V (sound_ty_u d1) (sound_tm_u d2)
       | me_pi_beta _ _ _ _ d1 => sound_me_pi_beta M N1 I P S ob V (sound_tm_u d1)
       | me_pi_eta _ _ _ _ d1 => sound_me_pi_eta M N1 I P S ob V (sound_tm_u d1)
       | me_lam_sub _ _ _ _ _ _ d1 d2 d3 => sound_me_lam_sub M N1 I P S ob V (sound_ty_u d1)
           (sound_tm_u d2) (sound_sub_u d3)
       | me_pair _ _ _ _ _ _ _ _ d1 d2 d3 => sound_me_pair M N1 I P S ob V (sound_ty_u d1) (sound_tm_u d2) (sound_tm_u d3)
       | me_fst _ _ _ _ _ _ _ d1 d2 d3 => sound_me_fst M N1 I P S ob V (sound_ty_u d1) (sound_ty_u d2)
           (sound_tm_u d3)
       | me_snd _ _ _ _ _ _ _ d1 d2 d3 => sound_me_snd M N1 I P S ob V (sound_ty_u d1) (sound_ty_u d2)
           (sound_tm_u d3)
       | me_sig_fst_beta _ _ _ _ _ d1 d2 d3 => sound_me_sig_fst_beta M N1 I P S ob V (sound_ty_u d1)
           (sound_tm_u d2) (sound_tm_u d3)
       | me_sig_snd_beta _ _ _ _ _ d1 d2 d3 => sound_me_sig_snd_beta M N1 I P S ob V (sound_ty_u d1)
           (sound_tm_u d2) (sound_tm_u d3)
       | me_sig_eta _ _ _ _ d1 d2 => sound_me_sig_eta M N1 I P S ob V (sound_ty_u d1)
           (sound_tm_u d2)
       | me_pair_sub _ _ _ _ _ _ _ d1 d2 d3 d4 => sound_me_pair_sub M N1 I P S ob V (sound_ty_u d1)
           (sound_tm_u d2) (sound_tm_u d3) (sound_sub_u d4)
       | me_cunit _ e d1 => sound_me_cunit M N1 I P S ob V (w e).1 (w e).2
           (sound_ctx_u d1)
       | me_cunit_sub _ _ _ e d1 => sound_me_cunit_sub M N1 I P S ob V (w e).1 (w e).2
           (sound_sub_u d1)
       | me_cpi _ _ _ _ _ e d1 d2 => sound_me_cpi M N1 I P S ob V (w e).1 (w e).2
           (sound_tm_u d1) (sound_tm_u d2)
       | me_cpi_sub _ _ _ _ _ e d1 d2 d3 => sound_me_cpi_sub M N1 I P S ob V (w e).1 (w e).2
           (sound_tm_u d1) (sound_tm_u d2) (sound_sub_u d3)
       | me_csig _ _ _ _ _ e d1 d2 => sound_me_csig M N1 I P S ob V (w e).1 (w e).2
           (sound_tm_u d1) (sound_tm_u d2)
       | me_csig_sub _ _ _ _ _ e d1 d2 d3 => sound_me_csig_sub M N1 I P S ob V (w e).1 (w e).2
           (sound_tm_u d1) (sound_tm_u d2)
           (sound_sub_u d3)
       end.

  (** * 2. Soundness, at either flag *)

  (** Every derivable judgment at the flag [u] is sound. *)
  Theorem cwf_soundness_u
    : (forall Γ Γ', CtxEqU u Γ Γ' -> SCtxEq Γ Γ')
      * (forall Γ A A', TyEqU u Γ A A' -> STyEq Γ A A')
      * (forall Δ γ γ' Γ, SubEqU u Δ γ γ' Γ -> SSubEq Δ γ γ' Γ)
      * (forall Γ a a' A, TmEqU u Γ a a' A -> STmEq Γ a a' A).
  Proof. exact (@sound_ctx_u, @sound_ty_u, @sound_sub_u, @sound_tm_u). Qed.

End Soundness.

(** At [false], no value of [V] is asked for. *)
Definition univ_at_false `{Funext} {C : PreCategory} {M : CwF C} {N1 : UnitStr M} {P : PiStr M}
  {S : SigmaStr M} (V : Partial (UnivCodesStr N1 P S))
  : false = true -> {U : UnivCodesStr N1 P S & PDef V U}
  := fun e => match false_ne_true e with end.

(** The judgments without a universe. *)
Notation sound_ctx M N1 I P S ob V := (sound_ctx_u M N1 I P S ob V false (univ_at_false V)).
Notation sound_ty M N1 I P S ob V := (sound_ty_u M N1 I P S ob V false (univ_at_false V)).
Notation sound_sub M N1 I P S ob V := (sound_sub_u M N1 I P S ob V false (univ_at_false V)).
Notation sound_tm M N1 I P S ob V := (sound_tm_u M N1 I P S ob V false (univ_at_false V)).

Section SoundnessFlag.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M)).

  (** Every derivable judgment without a universe is sound, at any [V]. *)
  Theorem cwf_soundness (V : Partial (UnivCodesStr N1 P S))
    : (forall Γ Γ', CtxEq Γ Γ' -> SCtxEq M N1 I P S ob V Γ Γ')
      * (forall Γ A A', TyEq Γ A A' -> STyEq M N1 I P S ob V Γ A A')
      * (forall Δ γ γ' Γ, SubEq Δ γ γ' Γ -> SSubEq M N1 I P S ob V Δ γ γ' Γ)
      * (forall Γ a a' A, TmEq Γ a a' A -> STmEq M N1 I P S ob V Γ a a' A).
  Proof. exact (cwf_soundness_u M N1 I P S ob V false (univ_at_false V)). Qed.

  (** The derivation of [1 · o ⊢] interprets [1 · o] as [1] extended by [o]. *)
  Example sound_ctx_one_base (V : Partial (UnivCodesStr N1 P S))
    : (sound_ctx M N1 I P S ob V ctx_wf_one_base).1 = sext (sempty M) ob
    := pdef_unique (fst (sound_ctx M N1 I P S ob V ctx_wf_one_base).2)
         (pdef_int_ctx_one_base M N1 I P S ob V).

  (** Every derivable judgment with a universe is sound in a model with the universe [U]. *)
  Theorem cwf_soundness_univ (U : UnivCodesStr N1 P S)
    : (forall Γ Γ', CtxEqU true Γ Γ' -> SCtxEq M N1 I P S ob (pret U) Γ Γ')
      * (forall Γ A A', TyEqU true Γ A A' -> STyEq M N1 I P S ob (pret U) Γ A A')
      * (forall Δ γ γ' Γ, SubEqU true Δ γ γ' Γ -> SSubEq M N1 I P S ob (pret U) Δ γ γ' Γ)
      * (forall Γ a a' A, TmEqU true Γ a a' A -> STmEq M N1 I P S ob (pret U) Γ a a' A).
  Proof. exact (cwf_soundness_u M N1 I P S ob (pret U) true (fun _ => (U; pdef_pret U))). Qed.

  (** The derivation of [⊢ El N̂₁ = N₁] is at [1]. *)
  Example sound_ty_el_cunit_one (U : UnivCodesStr N1 P S)
    : (sound_ty_u M N1 I P S ob (pret U) true (fun _ => (U; pdef_pret U)) ty_eq_el_cunit_one).1
      = sempty M
    := pdef_unique (fst (sound_ty_u M N1 I P S ob (pret U) true (fun _ => (U; pdef_pret U))
         ty_eq_el_cunit_one).2) (pdef_pret _).

End SoundnessFlag.
