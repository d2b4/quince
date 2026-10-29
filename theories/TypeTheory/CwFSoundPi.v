(** Soundness of the interpretation of [CwFInterp] for the rules of
    Π-types: [Π(A, B)] formed from [A] and [B] over [Γ · A], and stable
    under substitution with [B] substituted along the weakening [γ⁺];
    [λ_A(b)] and [λ⁻¹_B(c)] formed and inverse to each other; [λ]
    stable under substitution. The weakening [γ⁺ = ⟨γ ∘ p, q⟩_A] has
    as its value [CwFWeaken]'s [cwf_weaken], by definition of both.
    Each rule is a lemma from the soundness of the premises, in the
    sense of [CwFSound], to that of the conclusion, from one equation
    of [CwFPi]'s structure: [Π(A, B)[s] = Π(A[s], B[s⁺])], its
    counterpart for [λ], and [λ] an equivalence.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), Theorem 3.35, as [CwFSound] does.

    Contents:
    1. Values of the weakening and of Π
    2. The rules of Π

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverseStr, CwFUnit, CwFIdentity, CwFPi, CwFSigma, CwFWeaken,
    NaturalModelCwF, CwFCalculus, CwFTelescope, CwFInterp, CwFSound,
    CwFSoundSub; Categories Category, Functor, Elements; HoTT Basics,
    Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUniverseStr CwFUnit CwFIdentity CwFPi CwFSigma CwFWeaken
  NaturalModelCwF CwFCalculus CwFTelescope CwFInterp CwFSound CwFSoundSub.

Section SoundPi.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (V : Partial (UnivCodesStr N1 P S)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation iT := (int_ty_u M N1 I P S ob V).
  Local Notation iS := (int_sub_u M N1 I P S ob V).
  Local Notation iM := (int_tm_u M N1 I P S ob V).
  Local Notation STyEq := (STyEq M N1 I P S ob V).
  Local Notation SSubEq := (SSubEq M N1 I P S ob V).
  Local Notation STmEq := (STmEq M N1 I P S ob V).
  Local Notation ty_at := (ty_at M N1 I P S ob V).
  Local Notation tm_at := (tm_at M N1 I P S ob V).
  Local Notation ctx_ext := (pdef_ctx_ext M N1 I P S ob V).
  Local Notation ctx_ext_inv := (pdef_ctx_ext_inv M N1 I P S ob V).
  Local Notation ty_sub := (pdef_ty_sub M N1 I P S ob V).
  Local Notation tm_sub := (pdef_tm_sub M N1 I P S ob V).

  (** * 1. Values of the weakening and of Π *)

  (** [γ⁺] at [t · B[f]] is [f⁺] into [u · B], where [γ] is [f] and [A] is [B]. *)
  Definition pdef_sub_weak (γ : RSub) (A : RTy) {t u : SCtx M} {f : hom (sobj t) (sobj u)}
    {B : Ty (sobj u)} (hf : PDef (iS γ t) (u; f)) (hA : PDef (iT A u) B)
    : PDef (iS (rs_weak γ A) (sext t (ty_subst Ty f B))) (sext u B; cwf_weaken M f B)
    := pdef_sub_pair M N1 I P S ob V (rs_comp γ (rs_p (rt_sub A γ))) (rm_q (rt_sub A γ)) A
         (pdef_sub_comp M N1 I P S ob V γ (rs_p (rt_sub A γ)) (t := sext t (ty_subst Ty f B))
            (pdef_pret (t; cwf_p M (sobj t) (ty_subst Ty f B))) hf) hA
         (pdef_pret (cwf_total_el M (sobj t) (ty_subst Ty f B)))
         (ty_subst_comp Ty (cwf_p M (sobj t) (ty_subst Ty f B)) f B)^.

  (** [Π(A, B)] is [Π(X, Y)] where [A] is [X] and [B] is [Y] at [t · X]. *)
  Definition pdef_ty_pi (A B : RTy) {t : SCtx M} {X : Ty (sobj t)} {Y : Ty (sobj (sext t X))}
    (hA : PDef (iT A t) X) (hB : PDef (iT B (sext t X)) Y)
    : PDef (iT (rt_pi A B) t) (pi_ty P X Y)
    := pdef_pbind hA (pdef_pbind hB (pdef_pret (pi_ty P X Y))).

  Example pdef_ty_pi_base
    : PDef (iT (rt_pi rt_base (rt_sub rt_base (rs_p rt_base))) (sempty M))
        (pi_ty P ob (ty_subst Ty (cwf_p M (cwf_empty M) ob) ob))
    := pdef_ty_pi rt_base _ (t := sempty M) (pdef_pret ob)
         (pdef_ty_sub M N1 I P S ob V rt_base (rs_p rt_base)
           (t := sext (sempty M) ob) (pdef_pret (sempty M; cwf_p M (cwf_empty M) ob))
           (pdef_pret ob)).

  Lemma pdef_ty_pi_inv {A B : RTy} {t : SCtx M} {Z : Ty (sobj t)} (h : PDef (iT (rt_pi A B) t) Z)
    : {X : Ty (sobj t) & {Y : Ty (sobj (sext t X)) &
        PDef (iT A t) X * PDef (iT B (sext t X)) Y * (pi_ty P X Y = Z)}}.
  Proof.
    destruct (pdef_pbind_inv h) as [X [hA k]]. destruct (pdef_pbind_inv k) as [Y [hB k']].
    exact (X; (Y; (hA, hB, k'.2))).
  Qed.

  (** [λ_A(b)] is [λ(y)] where [A] is [X] and [b] is [y] at [t · X]. *)
  Definition pdef_tm_lam (A : RTy) (b : RTm) {t : SCtx M} {X : Ty (sobj t)}
    {z : TmOf M (sext t X)} (hA : PDef (iT A t) X) (hb : PDef (iM b (sext t X)) z)
    : PDef (iM (rm_lam A b) t) (pi_ty P X z.1; pi_lam P z.2)
    := pdef_pbind hA (pdef_pbind hb (pdef_pret ((pi_ty P X z.1; pi_lam P z.2) : TmOf M t))).

  (** [λ⁻¹_B(c)] at [t · X] is [λ⁻¹(c)] where [B] is [Y] and [c] a term of [Π(X, Y)]. *)
  Definition pdef_tm_unlam (B : RTy) (c : RTm) {t : SCtx M} {X : Ty (sobj t)}
    {Y : Ty (sobj (sext t X))} {z : TmOf M t} (hB : PDef (iT B (sext t X)) Y)
    (hc : PDef (iM c t) z) (e : z.1 = pi_ty P X Y)
    : PDef (iM (rm_unlam B c) (sext t X))
        (Y; pi_unlam M P (transport (fun B' => Tm (sobj t; B')) e z.2))
    := pdef_pbind hB (pdef_pbind hc (pdef_pbind (pdef_pcheck_along M z _ e)
         (pdef_pret ((Y; pi_unlam M P (transport (fun B' => Tm (sobj t; B')) e z.2))
           : TmOf M (sext t X))))).

  (** * 2. The rules of Π *)

  Lemma sound_te_pi {Γ A A' B B'}
    : STyEq Γ A A' -> STyEq (rc_ext Γ A) B B' -> STyEq Γ (rt_pi A B) (rt_pi A' B').
  Proof.
    intros [t [h [X [hA hA']]]] k. destruct (ty_at (ctx_ext h hA) k) as [Y [hB hB']].
    exact (t; (h, (pi_ty P X Y; (pdef_ty_pi A B hA hB, pdef_ty_pi A' B' hA' hB')))).
  Qed.

  Lemma sound_te_pi_sub {Γ Δ A B γ} : STyEq (rc_ext Γ A) B B -> SSubEq Δ γ γ Γ ->
    STyEq Δ (rt_sub (rt_pi A B) γ) (rt_pi (rt_sub A γ) (rt_sub B (rs_weak γ A))).
  Proof.
    intros [v [hv [Y [hB _]]]] [t [u [[h hu] [f [hf _]]]]].
    destruct (ctx_ext_inv hv) as [u' [X [[hu' hA] e]]]. destruct e.
    pose proof (pdef_unique hu hu') as e. destruct e.
    refine (t; (h, (_; (pdef_path (ty_sub _ γ hf (pdef_ty_pi A B hA hB))
      (pi_ty_subst M P _ _ f X Y), _)))).
    exact (pdef_ty_pi _ _ (ty_sub A γ hf hA) (ty_sub B (rs_weak γ A) (pdef_sub_weak γ A hf hA) hB)).
  Qed.

  Lemma sound_me_lam {Γ A A' B b b'} : STyEq Γ A A' -> STmEq (rc_ext Γ A) b b' B ->
    STmEq Γ (rm_lam A b) (rm_lam A' b') (rt_pi A B).
  Proof.
    intros [t [h [X [hA hA']]]] m. destruct (tm_at (ctx_ext h hA) m) as [z [hz [hb hb']]].
    exact (t; (h, ((pi_ty P X z.1; pi_lam P z.2) : TmOf M t;
      (pdef_ty_pi A B hA hz, (pdef_tm_lam A b hA hb, pdef_tm_lam A' b' hA' hb'))))).
  Qed.

  Lemma sound_me_unlam {Γ A B B' c c'} : STyEq (rc_ext Γ A) B B' -> STmEq Γ c c' (rt_pi A B) ->
    STmEq (rc_ext Γ A) (rm_unlam B c) (rm_unlam B' c') B.
  Proof.
    intros [v [hv [Y [hB hB']]]] m. destruct (ctx_ext_inv hv) as [u [X [[hu hA] e]]]. destruct e.
    destruct (tm_at hu m) as [z [hz [hc hc']]].
    pose (e := pdef_unique hz (pdef_ty_pi A B hA hB)).
    exact (sext u X; (hv, ((Y; pi_unlam M P (transport (fun B' => Tm (sobj u; B')) e z.2))
      : TmOf M (sext u X); (hB, (pdef_tm_unlam B c hB hc e, pdef_tm_unlam B' c' hB' hc' e))))).
  Qed.

  Lemma sound_me_pi_beta {Γ A B b}
    : STmEq (rc_ext Γ A) b b B -> STmEq (rc_ext Γ A) (rm_unlam B (rm_lam A b)) b B.
  Proof.
    intros [v [hv [[Y y] [hY [hb _]]]]]. destruct (ctx_ext_inv hv) as [u [X [[hu hA] e]]].
    destruct e. refine (sext u X; (hv, ((Y; y); (hY, (_, hb))))).
    exact (pdef_path (pdef_tm_unlam B (rm_lam A b) hY (pdef_tm_lam A b hA hb) idpath)
      (ap (exist _ Y) (@eissect _ _ _ (pi_lam_equiv M P _ X Y) y))).
  Qed.

  Lemma sound_me_pi_eta {Γ A B c}
    : STmEq Γ c c (rt_pi A B) -> STmEq Γ (rm_lam A (rm_unlam B c)) c (rt_pi A B).
  Proof.
    intros [t [h [z [hz [hc _]]]]]. destruct (pdef_ty_pi_inv (Z := z.1) hz) as [X [Y [[hA hB] e]]].
    refine (t; (h, (z; (hz, (_, hc))))).
    refine (pdef_path (pdef_tm_lam A _ hA (pdef_tm_unlam B c hB hc e^)) _).
    exact (ap (exist _ (pi_ty P X Y)) (@eisretr _ _ _ (pi_lam_equiv M P _ X Y) _)
      @ path_tmof M z e^).
  Qed.

  Lemma sound_me_lam_sub {Γ Δ A B b γ} : STyEq Γ A A -> STmEq (rc_ext Γ A) b b B ->
    SSubEq Δ γ γ Γ ->
    STmEq Δ (rm_sub (rm_lam A b) γ) (rm_lam (rt_sub A γ) (rm_sub b (rs_weak γ A)))
      (rt_sub (rt_pi A B) γ).
  Proof.
    intros k m [t [u [[h hu] [f [hf _]]]]]. destruct (ty_at hu k) as [X [hA _]].
    destruct (tm_at (ctx_ext hu hA) m) as [[Y y] [hY [hb _]]].
    refine (t; (h, (total_tm_fmor M f ((pi_ty P X Y; pi_lam P y) : TmOf M u);
      (ty_sub _ γ hf (pdef_ty_pi A B hA hY),
      (tm_sub (rm_lam A b) γ hf (pdef_tm_lam A b hA hb), _))))).
    refine (pdef_path (pdef_tm_lam (rt_sub A γ) (rm_sub b (rs_weak γ A)) (ty_sub A γ hf hA)
      (tm_sub b (rs_weak γ A) (pdef_sub_weak γ A hf hA) hb)) _).
    exact (path_sigma' _ (pi_ty_subst M P _ _ f X Y) (pi_lam_subst M P _ _ f X Y y))^.
  Qed.

End SoundPi.
