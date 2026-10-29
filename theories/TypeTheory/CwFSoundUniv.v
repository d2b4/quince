(** Soundness of the universe rules of [CwFCalculus] for [U], [El] and
    the code of the unit type, in a category with families where the
    partial universe [V] of [CwFInterp] has the value [U], a universe
    with codes of [CwFUniverseStr]: [U] and its substitution, [El] as a
    congruence and its substitution, [El N̂₁ = N₁], and [N̂₁] with its
    substitution. A term of type [U] at [t] is a code of [U] at [t];
    a substituted code [a[γ]] is the code [CwFUniverse] substitutes
    along the value of [γ]. [CwFSoundCodes] has the rules of the Π and
    Σ codes.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), Theorem 3.35, as [CwFSound] does, with the universe
    of section 2.1.6, pages 12-13, rules U-F and El-F.

    Contents:
    1. Codes as terms of the universe
    2. The universe and its decoding
    3. The unit code

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverse, CwFUniverseStr, CwFUnit, CwFIdentity,
    CwFPi, CwFSigma, NaturalModelCwF, CwFCalculus, CwFTelescope,
    CwFInterp, CwFSound, CwFValueUniv; Categories Category, Functor,
    Elements; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUniverse CwFUniverseStr CwFUnit CwFIdentity CwFPi
  CwFSigma NaturalModelCwF CwFCalculus CwFTelescope CwFInterp CwFSound CwFValueUniv.

Section SoundUniv.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (V : Partial (UnivCodesStr N1 P S)) (U : UnivCodesStr N1 P S) (hV : PDef V U).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation iT := (int_ty_u M N1 I P S ob V).
  Local Notation iS := (int_sub_u M N1 I P S ob V).
  Local Notation iM := (int_tm_u M N1 I P S ob V).
  Local Notation SCtxEq := (SCtxEq M N1 I P S ob V).
  Local Notation STyEq := (STyEq M N1 I P S ob V).
  Local Notation SSubEq := (SSubEq M N1 I P S ob V).
  Local Notation STmEq := (STmEq M N1 I P S ob V).
  Local Notation tm_at := (tm_at M N1 I P S ob V).
  Local Notation ty_sub := (pdef_ty_sub M N1 I P S ob V).
  Local Notation tm_sub := (pdef_tm_sub M N1 I P S ob V).
  Local Notation ty_univ := (pdef_ty_univ M N1 I P S ob V U hV).
  Local Notation ty_el := (pdef_ty_el M N1 I P S ob V U hV).
  Local Notation tm_cunit := (pdef_tm_cunit M N1 I P S ob V U hV).
  Local Notation Un := (ucs_univ U).
  Local Notation UTy t := (univ_ty Un (sobj t)).
  Local Notation El := (univ_el Un).
  Local Notation code t := (univ_unit_code (ucs_unit U) (sobj t)).

  (** * 1. Codes as terms of the universe *)

  (** Two terms of type [U] at [t] are one code [x]. *)
  Lemma tm_at_univ {t : SCtx M} {a a' : RTm} (z : TmAt M N1 I P S ob V t a a' rt_univ)
    : {x : Tm (sobj t; UTy t) & PDef (iM a t) (UTy t; x) * PDef (iM a' t) (UTy t; x)}.
  Proof.
    destruct z as [[Z x] [hZ [ha ha']]]. destruct (pdef_unique hZ (ty_univ t)).
    exact (x; (ha, ha')).
  Qed.

  (** [a[γ]] is the code [x] substituted along [f], where [γ] is [f] and [a] is [x]. *)
  Definition pdef_tm_sub_univ (a : RTm) (γ : RSub) {t u : SCtx M}
    {f : hom (sobj t) (sobj u)} {x : Tm (sobj u; UTy u)} (hf : PDef (iS γ t) (u; f))
    (ha : PDef (iM a u) (UTy u; x))
    : PDef (iM (rm_sub a γ) t) (UTy t; univ_subst Un f x)
    := pdef_path (tm_sub a γ hf ha) (path_sigma' _ (univ_ty_subst Un f) idpath).

  (** [N̂₁[id]] at [t] is the unit code moved along [id]. *)
  Example pdef_tm_sub_univ_cunit (t : SCtx M)
    : PDef (iM (rm_sub rm_cunit (rs_id rc_one)) t)
        (UTy t; univ_subst Un (cat_id (sobj t)) (code t))
    := pdef_tm_sub_univ rm_cunit (rs_id rc_one) (pdef_pret _) (tm_cunit t).

  (** * 2. The universe and its decoding *)

  Lemma sound_te_univ {Γ} : SCtxEq Γ Γ -> STyEq Γ rt_univ rt_univ.
  Proof. intros [t [h _]]. exact (t; (h, (UTy t; (ty_univ t, ty_univ t)))). Qed.

  Lemma sound_te_univ_sub {Δ γ Γ} : SSubEq Δ γ γ Γ -> STyEq Δ (rt_sub rt_univ γ) rt_univ.
  Proof.
    intros [t [u [[h hu] [f [hf _]]]]]. refine (t; (h, (UTy t; (_, ty_univ t)))).
    exact (pdef_path (ty_sub rt_univ γ hf (ty_univ u)) (univ_ty_subst Un f)).
  Qed.

  Lemma sound_te_el {Γ a a'} : SCtxEq Γ Γ -> STmEq Γ a a' rt_univ -> STyEq Γ (rt_el a) (rt_el a').
  Proof.
    intros _ [t [h z]]. destruct (tm_at_univ z) as [x [ha ha']].
    exact (t; (h, (El x; (ty_el a ha, ty_el a' ha')))).
  Qed.

  Lemma sound_te_el_sub {Γ Δ a γ} : STmEq Γ a a rt_univ -> SSubEq Δ γ γ Γ ->
    STyEq Δ (rt_sub (rt_el a) γ) (rt_el (rm_sub a γ)).
  Proof.
    intros m [t [u [[h hu] [f [hf _]]]]]. destruct (tm_at_univ (tm_at hu m)) as [x [ha _]].
    refine (t; (h, (_; (_, ty_el _ (pdef_tm_sub_univ a γ hf ha))))).
    exact (pdef_path (ty_sub (rt_el a) γ hf (ty_el a ha)) (univ_el_subst Un f x)).
  Qed.

  (** * 3. The unit code *)

  Lemma sound_te_el_cunit {Γ} : SCtxEq Γ Γ -> STyEq Γ (rt_el rm_cunit) rt_unit.
  Proof.
    intros [t [h _]]. refine (t; (h, (unit_ty N1 (sobj t); (_, pdef_pret _)))).
    exact (pdef_path (ty_el rm_cunit (tm_cunit t)) (univ_unit_el (ucs_unit U) (sobj t))).
  Qed.

  Lemma sound_me_cunit {Γ} : SCtxEq Γ Γ -> STmEq Γ rm_cunit rm_cunit rt_univ.
  Proof.
    intros [t [h _]]. exact (t; (h, ((UTy t; code t); (ty_univ t, (tm_cunit t, tm_cunit t))))).
  Qed.

  Lemma sound_me_cunit_sub {Δ γ Γ}
    : SSubEq Δ γ γ Γ -> STmEq Δ (rm_sub rm_cunit γ) rm_cunit rt_univ.
  Proof.
    intros [t [u [[h hu] [f [hf _]]]]].
    refine (t; (h, ((UTy t; code t); (ty_univ t, (_, tm_cunit t))))).
    exact (pdef_path (pdef_tm_sub_univ rm_cunit γ hf (tm_cunit u))
      (ap (exist _ (UTy t)) (univ_unit_subst (ucs_unit U) f))).
  Qed.

End SoundUniv.
