(** Soundness of the universe rules of [CwFCalculus] for the codes of
    Π and Σ, where the partial universe [V] of [CwFInterp] has the
    value [U], a universe with codes of [CwFUniverseStr]: [El Π̂(a, b) =
    Π(El a, El b)] and [El Σ̂(a, b) = Σ(El a, El b)], the codes as
    congruences, and their substitution. In the substitution rules,
    [b[γ⁺]] is interpreted at [t · El(a[γ])], while the weakening of
    [CwFSoundPi] gives [γ⁺] at [t · (El a)[γ]]; the two telescopes are
    one along [univ_el_subst], and [γ⁺] there is [CwFUniverseCodes]'s
    [univ_weaken], so [b[γ⁺]] is its [univ_subst_ext].

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), Theorem 3.35, as [CwFSound] does, with the universe
    of section 2.1.6, pages 12-13, rule U-Π and its analogue for Σ.

    Contents:
    1. Weakening along a decoded code
    2. The Π code
    3. The Σ code

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverse, CwFUniverseCodes, CwFUniverseSigma,
    CwFUniverseStr, CwFUnit, CwFIdentity, CwFPi, CwFSigma, CwFCalculus,
    CwFTelescope, CwFInterp, CwFSound, CwFSoundPi, CwFValueSigma,
    CwFValueUniv, CwFSoundUniv; Categories Category, Functor, Elements;
    HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUniverse CwFUniverseCodes CwFUniverseSigma
  CwFUniverseStr CwFUnit CwFIdentity CwFPi CwFSigma CwFCalculus CwFTelescope CwFInterp CwFSound
  CwFSoundPi CwFValueSigma CwFValueUniv CwFSoundUniv.

Section SoundCodes.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (V : Partial (UnivCodesStr N1 P S)) (U : UnivCodesStr N1 P S) (hV : PDef V U).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation iS := (int_sub_u M N1 I P S ob V).
  Local Notation iM := (int_tm_u M N1 I P S ob V).
  Local Notation SCtxEq := (SCtxEq M N1 I P S ob V).
  Local Notation STyEq := (STyEq M N1 I P S ob V).
  Local Notation SSubEq := (SSubEq M N1 I P S ob V).
  Local Notation STmEq := (STmEq M N1 I P S ob V).
  Local Notation tm_at := (tm_at M N1 I P S ob V).
  Local Notation ctx_ext := (pdef_ctx_ext M N1 I P S ob V).
  Local Notation sub_weak := (pdef_sub_weak M N1 I P S ob V).
  Local Notation ty_pi := (pdef_ty_pi M N1 I P S ob V).
  Local Notation ty_sig := (pdef_ty_sig M N1 I P S ob V).
  Local Notation ty_univ := (pdef_ty_univ M N1 I P S ob V U hV).
  Local Notation ty_el := (pdef_ty_el M N1 I P S ob V U hV).
  Local Notation tm_cunit := (pdef_tm_cunit M N1 I P S ob V U hV).
  Local Notation tm_cpi := (pdef_tm_cpi M N1 I P S ob V U hV).
  Local Notation tm_csig := (pdef_tm_csig M N1 I P S ob V U hV).
  Local Notation tm_at_univ := (tm_at_univ M N1 I P S ob V U hV).
  Local Notation tm_sub_univ := (pdef_tm_sub_univ M N1 I P S ob V U).
  Local Notation Un := (ucs_univ U).
  Local Notation UTy t := (univ_ty Un (sobj t)).
  Local Notation El := (univ_el Un).

  (** * 1. Weakening along a decoded code *)

  (** A value of a substitution out of [t · B] moved to [t · B'] along [B = B']. *)
  Lemma pdef_sub_ext_transport {ρ : RSub} {t u : SCtx M} {B B' : Ty (sobj t)} (e : B = B')
    {g : hom (sobj (sext t B)) (sobj u)} (h : PDef (iS ρ (sext t B)) (u; g))
    : PDef (iS ρ (sext t B')) (u; transport (fun B0 => hom (sobj (sext t B0)) (sobj u)) e g).
  Proof. destruct e. exact h. Qed.

  (** [γ⁺] at [t · El(a[γ])] is [univ_weaken f x], where [γ] is [f] and [a] is [x]. *)
  Definition pdef_sub_weak_el (γ : RSub) (a : RTm) {t u : SCtx M} {f : hom (sobj t) (sobj u)}
    {x : Tm (sobj u; UTy u)} (hf : PDef (iS γ t) (u; f)) (ha : PDef (iM a u) (UTy u; x))
    : PDef (iS (rs_weak γ (rt_el a)) (sext t (El (univ_subst Un f x))))
        (sext u (El x); univ_weaken Un f x)
    := pdef_sub_ext_transport (univ_el_subst Un f x) (sub_weak γ (rt_el a) hf (ty_el a ha)).

  (** [id⁺] at [t · El(N̂₁[id])]. *)
  Example pdef_sub_weak_el_cunit (t : SCtx M)
    : PDef (iS (rs_weak (rs_id rc_one) (rt_el rm_cunit))
          (sext t (El (univ_subst Un (cat_id (sobj t)) (univ_unit_code (ucs_unit U) (sobj t))))))
        (sext t (El (univ_unit_code (ucs_unit U) (sobj t)));
          univ_weaken Un (cat_id (sobj t)) (univ_unit_code (ucs_unit U) (sobj t)))
    := pdef_sub_weak_el (rs_id rc_one) rm_cunit (pdef_pret _) (tm_cunit t).

  (** * 2. The Π code *)

  Lemma sound_te_el_cpi {Γ a b} : SCtxEq Γ Γ -> STmEq Γ a a rt_univ ->
    STmEq (rc_ext Γ (rt_el a)) b b rt_univ ->
    STyEq Γ (rt_el (rm_cpi a b)) (rt_pi (rt_el a) (rt_el b)).
  Proof.
    intros _ [t [h m]] mb. destruct (tm_at_univ m) as [x [ha _]].
    destruct (tm_at_univ (tm_at (ctx_ext h (ty_el a ha)) mb)) as [y [hb _]].
    exact (t; (h, (_; (pdef_path (ty_el _ (tm_cpi a b ha hb)) (univ_pi_el (ucs_pi U) x y),
      ty_pi (rt_el a) (rt_el b) (ty_el a ha) (ty_el b hb))))).
  Qed.

  Lemma sound_me_cpi {Γ a a' b b'} : STmEq Γ a a' rt_univ ->
    STmEq (rc_ext Γ (rt_el a)) b b' rt_univ -> STmEq Γ (rm_cpi a b) (rm_cpi a' b') rt_univ.
  Proof.
    intros [t [h m]] mb. destruct (tm_at_univ m) as [x [ha ha']].
    destruct (tm_at_univ (tm_at (ctx_ext h (ty_el a ha)) mb)) as [y [hb hb']].
    exact (t; (h, ((UTy t; univ_pi (ucs_pi U) x y);
      (ty_univ t, (tm_cpi a b ha hb, tm_cpi a' b' ha' hb'))))).
  Qed.

  Lemma sound_me_cpi_sub {Γ Δ a b γ} : STmEq Γ a a rt_univ ->
    STmEq (rc_ext Γ (rt_el a)) b b rt_univ -> SSubEq Δ γ γ Γ ->
    STmEq Δ (rm_sub (rm_cpi a b) γ) (rm_cpi (rm_sub a γ) (rm_sub b (rs_weak γ (rt_el a)))) rt_univ.
  Proof.
    intros m mb [t [u [[h hu] [f [hf _]]]]]. destruct (tm_at_univ (tm_at hu m)) as [x [ha _]].
    destruct (tm_at_univ (tm_at (ctx_ext hu (ty_el a ha)) mb)) as [y [hb _]].
    pose proof (tm_cpi _ _ (tm_sub_univ a γ hf ha)
      (tm_sub_univ b _ (pdef_sub_weak_el γ a hf ha) hb)) as hr.
    refine (t; (h, ((UTy t; univ_pi (ucs_pi U) (univ_subst Un f x) (univ_subst_ext Un f x y));
      (ty_univ t, (_, hr))))).
    exact (pdef_path (tm_sub_univ (rm_cpi a b) γ hf (tm_cpi a b ha hb))
      (ap (exist _ (UTy t)) (univ_pi_subst (ucs_pi U) f x y))).
  Qed.

  (** * 3. The Σ code *)

  Lemma sound_te_el_csig {Γ a b} : SCtxEq Γ Γ -> STmEq Γ a a rt_univ ->
    STmEq (rc_ext Γ (rt_el a)) b b rt_univ ->
    STyEq Γ (rt_el (rm_csig a b)) (rt_sig (rt_el a) (rt_el b)).
  Proof.
    intros _ [t [h m]] mb. destruct (tm_at_univ m) as [x [ha _]].
    destruct (tm_at_univ (tm_at (ctx_ext h (ty_el a ha)) mb)) as [y [hb _]].
    exact (t; (h, (_; (pdef_path (ty_el _ (tm_csig a b ha hb)) (univ_sig_el (ucs_sigma U) x y),
      ty_sig (rt_el a) (rt_el b) (ty_el a ha) (ty_el b hb))))).
  Qed.

  Lemma sound_me_csig {Γ a a' b b'} : STmEq Γ a a' rt_univ ->
    STmEq (rc_ext Γ (rt_el a)) b b' rt_univ -> STmEq Γ (rm_csig a b) (rm_csig a' b') rt_univ.
  Proof.
    intros [t [h m]] mb. destruct (tm_at_univ m) as [x [ha ha']].
    destruct (tm_at_univ (tm_at (ctx_ext h (ty_el a ha)) mb)) as [y [hb hb']].
    exact (t; (h, ((UTy t; univ_sig (ucs_sigma U) x y);
      (ty_univ t, (tm_csig a b ha hb, tm_csig a' b' ha' hb'))))).
  Qed.

  Lemma sound_me_csig_sub {Γ Δ a b γ} : STmEq Γ a a rt_univ ->
    STmEq (rc_ext Γ (rt_el a)) b b rt_univ -> SSubEq Δ γ γ Γ ->
    STmEq Δ (rm_sub (rm_csig a b) γ) (rm_csig (rm_sub a γ) (rm_sub b (rs_weak γ (rt_el a))))
      rt_univ.
  Proof.
    intros m mb [t [u [[h hu] [f [hf _]]]]]. destruct (tm_at_univ (tm_at hu m)) as [x [ha _]].
    destruct (tm_at_univ (tm_at (ctx_ext hu (ty_el a ha)) mb)) as [y [hb _]].
    pose proof (tm_csig _ _ (tm_sub_univ a γ hf ha)
      (tm_sub_univ b _ (pdef_sub_weak_el γ a hf ha) hb)) as hr.
    refine (t; (h, ((UTy t; univ_sig (ucs_sigma U) (univ_subst Un f x) (univ_subst_ext Un f x y));
      (ty_univ t, (_, hr))))).
    exact (pdef_path (tm_sub_univ (rm_csig a b) γ hf (tm_csig a b ha hb))
      (ap (exist _ (UTy t)) (univ_sig_subst (ucs_sigma U) f x y))).
  Qed.

End SoundCodes.
