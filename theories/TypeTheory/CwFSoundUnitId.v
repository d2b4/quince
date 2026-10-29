(** Soundness of the interpretation of [CwFInterp] for the rules of the
    unit type and of extensional identity types: [N₁] formed in every
    context and stable under substitution, [tt] its term and the only
    one; [I_A(a, b)] formed from terms of [A] and stable under
    substitution, [r(a)] a term of [I_A(a, a)], a term [c] of
    [I_A(a, b)] forcing [a = b] and [c = r(a)]. Each is a lemma from the
    soundness of the premises, in the sense of [CwFSound], to that of
    the conclusion, from one equation of [CwFUnit]'s or [CwFIdentity]'s
    structure: [N₁[s] = N₁], [tt] unique, [I_A(a, b)[s] =
    I_{A[s]}(a[s], b[s])], and [c] giving [a = b] in a set of terms.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), Theorem 3.35, as [CwFSound] does.

    Contents:
    1. Values of identity types
    2. The unit type
    3. Identity types

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverseStr, CwFUnit, CwFIdentity, CwFPi, CwFSigma,
    NaturalModelCwF, CwFCalculus, CwFTelescope, CwFInterp, CwFSound,
    CwFSoundSub; Categories Category, Functor, Elements; HoTT Basics,
    Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUniverseStr CwFUnit CwFIdentity CwFPi CwFSigma
  NaturalModelCwF CwFCalculus CwFTelescope CwFInterp CwFSound CwFSoundSub.

Section SoundUnitId.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (V : Partial (UnivCodesStr N1 P S)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation iT := (int_ty_u M N1 I P S ob V).
  Local Notation iM := (int_tm_u M N1 I P S ob V).
  Local Notation SCtxEq := (SCtxEq M N1 I P S ob V).
  Local Notation STyEq := (STyEq M N1 I P S ob V).
  Local Notation SSubEq := (SSubEq M N1 I P S ob V).
  Local Notation STmEq := (STmEq M N1 I P S ob V).
  Local Notation tm_at := (tm_at M N1 I P S ob V).

  (** * 1. Values of identity types *)

  (** A checked term is the term it was checked as. *)
  Lemma pdef_pcheck_inv {t : SCtx M} {z : TmOf M t} {A : Ty (sobj t)} {x : Tm (sobj t; A)}
    (h : PDef (pcheck M z A) x) : z = (A; x).
  Proof.
    destruct (pdef_pbind_inv h) as [e [_ hr]]. exact ((path_tmof M z e)^ @ ap (exist _ A) hr.2).
  Qed.

  (** [I_A(a, b)] is [I_B(x, y)] where [A] is [B] and [a], [b] are [x], [y]. *)
  Definition pdef_ty_eq (A : RTy) (a b : RTm) {t : SCtx M} {B : Ty (sobj t)}
    {x y : Tm (sobj t; B)} (hA : PDef (iT A t) B) (ha : PDef (iM a t) (B; x))
    (hb : PDef (iM b t) (B; y))
    : PDef (iT (rt_eq A a b) t) (id_ty I B x y)
    := pdef_pbind hA (pdef_pbind ha (pdef_pbind (pdef_pcheck_along M (B; x) B idpath)
         (pdef_pbind hb (pdef_pbind (pdef_pcheck_along M (B; y) B idpath)
           (pdef_pret (id_ty I B x y)))))).

  Example pdef_ty_eq_tt
    : PDef (iT (rt_eq rt_unit rm_tt rm_tt) (sempty M))
        (id_ty I (unit_ty N1 _) (unit_tt N1 _) (unit_tt N1 _))
    := pdef_ty_eq rt_unit rm_tt rm_tt (pdef_pret _) (pdef_pret _) (pdef_pret _).

  Lemma pdef_ty_eq_inv {A : RTy} {a b : RTm} {t : SCtx M} {Z : Ty (sobj t)}
    (h : PDef (iT (rt_eq A a b) t) Z)
    : {B : Ty (sobj t) & {x : Tm (sobj t; B) & {y : Tm (sobj t; B) &
        PDef (iT A t) B * PDef (iM a t) (B; x) * PDef (iM b t) (B; y) * (id_ty I B x y = Z)}}}.
  Proof.
    destruct (pdef_pbind_inv h) as [B [hA k]]. destruct (pdef_pbind_inv k) as [za [ha k']].
    destruct (pdef_pbind_inv k') as [x [hx k'']]. destruct (pdef_pbind_inv k'') as [zb [hb l]].
    destruct (pdef_pbind_inv l) as [y [hy l']].
    exact (B; (x; (y; (hA, pdef_path ha (pdef_pcheck_inv hx), pdef_path hb (pdef_pcheck_inv hy),
      l'.2)))).
  Qed.

  (** * 2. The unit type *)

  Lemma sound_te_unit {Γ} : SCtxEq Γ Γ -> STyEq Γ rt_unit rt_unit.
  Proof. intros [t [h _]]. exact (t; (h, (unit_ty N1 (sobj t); (pdef_pret _, pdef_pret _)))). Qed.

  Lemma sound_te_unit_sub {Δ γ Γ} : SSubEq Δ γ γ Γ -> STyEq Δ (rt_sub rt_unit γ) rt_unit.
  Proof.
    intros [t [u [[h _] [f [hf _]]]]]. refine (t; (h, (unit_ty N1 (sobj t); (_, pdef_pret _)))).
    exact (pdef_path (pdef_ty_sub M N1 I P S ob V rt_unit γ hf (pdef_pret (unit_ty N1 (sobj u))))
      (unit_ty_subst N1 f)).
  Qed.

  Lemma sound_me_tt {Γ} : SCtxEq Γ Γ -> STmEq Γ rm_tt rm_tt rt_unit.
  Proof.
    intros [t [h _]].
    exact (t; (h, ((unit_ty N1 _; unit_tt N1 _); (pdef_pret _, (pdef_pret _, pdef_pret _))))).
  Qed.

  Lemma sound_me_unit_eta {Γ a} : STmEq Γ a a rt_unit -> STmEq Γ a rm_tt rt_unit.
  Proof.
    intros [t [h [[Z x] [[d e] [ha _]]]]]. cbn in e. destruct e.
    refine (t; (h, ((unit_ty N1 (sobj t); x); ((d; idpath), (ha, _))))).
    exact (pdef_path (pdef_pret _) (ap (exist _ (unit_ty N1 (sobj t))) (unit_tm_unique M N1 x)^)).
  Qed.

  (** * 3. Identity types *)

  Lemma sound_te_eq {Γ A A' a a' b b'} : STyEq Γ A A' -> STmEq Γ a a' A -> STmEq Γ b b' A ->
    STyEq Γ (rt_eq A a b) (rt_eq A' a' b').
  Proof.
    intros [t [h [B [hA hA']]]] ma mb.
    destruct (tm_at h ma) as [[Za x] [hZa [ha ha']]], (tm_at h mb) as [[Zb y] [hZb [hb hb']]].
    pose proof (pdef_unique (x := Za) hZa hA) as ea.
    pose proof (pdef_unique (x := Zb) hZb hA) as eb. destruct ea, eb.
    exact (t; (h, (_; (pdef_ty_eq A a b hA ha hb, pdef_ty_eq A' a' b' hA' ha' hb')))).
  Qed.

  Lemma sound_te_eq_sub {Γ Δ A a b γ} : STyEq Γ A A -> STmEq Γ a a A -> STmEq Γ b b A ->
    SSubEq Δ γ γ Γ ->
    STyEq Δ (rt_sub (rt_eq A a b) γ) (rt_eq (rt_sub A γ) (rm_sub a γ) (rm_sub b γ)).
  Proof.
    intros k ma mb [t [u [[h hu] [f [hf _]]]]].
    destruct (ty_at M N1 I P S ob V hu k) as [B [hA _]].
    destruct (tm_at hu ma) as [[Za x] [hZa [ha _]]], (tm_at hu mb) as [[Zb y] [hZb [hb _]]].
    pose proof (pdef_unique (x := Za) hZa hA) as ea.
    pose proof (pdef_unique (x := Zb) hZb hA) as eb. destruct ea, eb.
    refine (t; (h, (_; (pdef_path (pdef_ty_sub M N1 I P S ob V _ γ hf (pdef_ty_eq A a b hA ha hb))
      (id_ty_subst I f _ x y), _)))).
    exact (pdef_ty_eq _ _ _ (pdef_ty_sub M N1 I P S ob V A γ hf hA)
      (pdef_tm_sub M N1 I P S ob V a γ hf ha) (pdef_tm_sub M N1 I P S ob V b γ hf hb)).
  Qed.

  Lemma sound_me_refl {Γ A a a'} : STmEq Γ a a' A -> STmEq Γ (rm_refl a) (rm_refl a') (rt_eq A a a).
  Proof.
    intros [t [h [[Z x] [hZ [ha ha']]]]].
    exact (t; (h, ((id_ty I Z x x; id_refl I x); (pdef_ty_eq A a a hZ ha ha,
      (pdef_pbind ha (pdef_pret ((id_ty I Z x x; id_refl I x) : TmOf M t)),
       pdef_pbind ha' (pdef_pret ((id_ty I Z x x; id_refl I x) : TmOf M t))))))).
  Qed.

  Lemma sound_me_reflect {Γ A a b c} : STmEq Γ a a A -> STmEq Γ b b A ->
    STmEq Γ c c (rt_eq A a b) -> STmEq Γ a b A.
  Proof.
    intros [t [h [[Z x] [hZ [ha _]]]]] mb mc.
    destruct (tm_at h mb) as [[Zb y] [hZb [hb _]]].
    pose proof (pdef_unique (x := Z) (y := Zb) hZ hZb) as e0. destruct e0.
    destruct (tm_at h mc) as [[Zc c'] [hZc _]].
    pose (e := pdef_unique hZc (pdef_ty_eq A a b hZ ha hb)).
    pose (r := id_reflect M I (transport (fun B => Tm (sobj t; B)) e c')).
    exact (t; (h, ((Z; x); (hZ, (ha, pdef_path hb (ap (exist _ Z) r^)))))).
  Qed.

  Lemma sound_me_eq_uip {Γ A a b c}
    : STmEq Γ c c (rt_eq A a b) -> STmEq Γ c (rm_refl a) (rt_eq A a b).
  Proof.
    intros [t [h [[Zc c'] [hZc [hc _]]]]].
    destruct (pdef_ty_eq_inv (Z := Zc) hZc) as [B [x [y [[[hA ha] hb] e]]]]. destruct e.
    destruct (id_reflect M I c').
    refine (t; (h, ((id_ty I B x x; c'); (hZc, (hc, _))))).
    exact (pdef_path (pdef_pbind ha (pdef_pret ((id_ty I B x x; id_refl I x) : TmOf M t)))
      (ap (exist _ _) (path_ishprop _ _))).
  Qed.

End SoundUnitId.
