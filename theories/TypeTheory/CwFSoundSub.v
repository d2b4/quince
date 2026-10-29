(** Soundness of the interpretation of [CwFInterp] for the rules of a
    category with families on substitutions and terms: the per rules,
    preservation along equal contexts and types, the congruence rules
    of [γ ∘ δ], [id], [⟨⟩], [p], [⟨γ, a⟩], [a[γ]] and [q], and the
    conversion rules, each one equation of the category with families:
    associativity and the unit laws, [⟨⟩] terminal, [p ∘ ⟨γ, a⟩ = γ],
    [⟨p ∘ γ, q[γ]⟩ = γ], [a[γ ∘ δ] = a[γ][δ]], [a[id] = a] and
    [q[⟨γ, a⟩] = a]. Each is a lemma from the soundness of the premises,
    in the sense of [CwFSound], to that of the conclusion.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), Theorem 3.35, as [CwFSound] does.

    Contents:
    1. Substitutions
    2. Terms

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverseStr, CwFUnit, CwFIdentity, CwFPi, CwFSigma, CwFWeaken,
    NaturalModelCwF, CwFCalculus, CwFTelescope, CwFInterp, CwFSound;
    Categories Category, Functor, Elements; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUniverseStr CwFUnit CwFIdentity CwFPi CwFSigma CwFWeaken
  NaturalModelCwF CwFCalculus CwFTelescope CwFInterp CwFSound.

Section SoundSub.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (V : Partial (UnivCodesStr N1 P S)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation iC := (int_ctx_u M N1 I P S ob V).
  Local Notation iT := (int_ty_u M N1 I P S ob V).
  Local Notation iS := (int_sub_u M N1 I P S ob V).
  Local Notation iM := (int_tm_u M N1 I P S ob V).
  Local Notation SCtxEq := (SCtxEq M N1 I P S ob V).
  Local Notation STyEq := (STyEq M N1 I P S ob V).
  Local Notation SSubEq := (SSubEq M N1 I P S ob V).
  Local Notation STmEq := (STmEq M N1 I P S ob V).

  (** A term with its type transported along a path of types is itself. *)
  Lemma path_tmof {t : SCtx M} (z : TmOf M t) {B : Ty (sobj t)} (e : z.1 = B)
    : ((B; transport (fun B' => Tm (sobj t; B')) e z.2) : TmOf M t) = z.
  Proof. destruct z as [A a]. destruct e. reflexivity. Qed.

  (** The parts of [⟨γ, a⟩_A] from sound premises: [γ] is [f], [A] is [B], [a] in [B[f]]. *)
  Lemma sound_pair_parts {Γ Δ A A' γ γ' a a'}
    (k : STyEq Γ A A') (l : SSubEq Δ γ γ' Γ) (m : STmEq Δ a a' (rt_sub A γ))
    : {t : SCtx M & {u : SCtx M & {B : Ty (sobj u) & {f : hom (sobj t) (sobj u) &
      {z : TmOf M t & {e : z.1 = ty_subst Ty f B &
        PDef (iC Δ) t * PDef (iC Γ) u * PDef (iT A u) B * PDef (iT A' u) B
        * PDef (iS γ t) (u; f) * PDef (iS γ' t) (u; f)
        * PDef (iT (rt_sub A γ) t) z.1 * PDef (iM a t) z * PDef (iM a' t) z}}}}}}.
  Proof.
    destruct l as [t [u [[h hu] [f [hf hf']]]]].
    destruct (ty_at M N1 I P S ob V hu k) as [B [hA hA']].
    destruct (tm_at M N1 I P S ob V h m) as [z [hz [ha ha']]].
    pose (e := pdef_unique hz (pdef_ty_sub M N1 I P S ob V A γ hf hA)).
    exact (t; (u; (B; (f; (z; (e; (h, hu, hA, hA', hf, hf', hz, ha, ha'))))))).
  Qed.

  (** * 1. Substitutions *)

  Lemma sound_se_trans {Δ Γ γ γ' γ''} : SSubEq Δ γ γ' Γ -> SSubEq Δ γ' γ'' Γ -> SSubEq Δ γ γ'' Γ.
  Proof.
    intros [t [u [[h hu] [f [hf hf']]]]] l. destruct (sub_at M N1 I P S ob V h hu l) as [g [hg hg']].
    destruct (sub_value_unique M hf' hg). exact (t; (u; ((h, hu), (f; (hf, hg'))))).
  Qed.

  Lemma sound_se_sym {Δ Γ γ γ'} : SSubEq Δ γ γ' Γ -> SSubEq Δ γ' γ Γ.
  Proof. intros [t [u [hh [f [hf hf']]]]]. exact (t; (u; (hh, (f; (hf', hf))))). Qed.

  Lemma sound_se_pres {Γ Γ' Δ Δ' γ γ'}
    : SCtxEq Γ Γ' -> SCtxEq Δ Δ' -> SSubEq Γ γ γ' Δ -> SSubEq Γ' γ γ' Δ'.
  Proof.
    intros [t [h h']] [u [k k']] l. exact (t; (u; ((h', k'), sub_at M N1 I P S ob V h k l))).
  Qed.

  Lemma sound_se_id {Γ Γ'} : SCtxEq Γ Γ' -> SSubEq Γ (rs_id Γ) (rs_id Γ') Γ.
  Proof.
    intros [t [h _]]. exact (t; (t; ((h, h), (cat_id (sobj t); (pdef_pret _, pdef_pret _))))).
  Qed.

  Lemma sound_se_bang {Γ Γ'} : SCtxEq Γ Γ' -> SSubEq Γ (rs_bang Γ) (rs_bang Γ') rc_one.
  Proof.
    intros [t [h _]].
    exact (t; (sempty M; ((h, pdef_pret _), (cwf_bang M (sobj t); (pdef_pret _, pdef_pret _))))).
  Qed.

  Lemma sound_se_comp {Γ Δ Θ γ γ' δ δ'}
    : SSubEq Γ δ δ' Δ -> SSubEq Δ γ γ' Θ -> SSubEq Γ (rs_comp γ δ) (rs_comp γ' δ') Θ.
  Proof.
    intros [t [s [[ht hs] [g [hg hg']]]]] [s' [u [[hs' hu] [f [hf hf']]]]].
    destruct (pdef_unique hs' hs).
    exact (t; (u; ((ht, hu), (cat_comp g f;
      (pdef_sub_comp M N1 I P S ob V γ δ hg hf, pdef_sub_comp M N1 I P S ob V γ' δ' hg' hf'))))).
  Qed.

  Lemma sound_se_p {Γ A A'} : STyEq Γ A A' -> SSubEq (rc_ext Γ A) (rs_p A) (rs_p A') Γ.
  Proof.
    intros [t [h [B [hA _]]]].
    exact (sext t B; (t; ((pdef_ctx_ext M N1 I P S ob V h hA, h),
      (cwf_p M (sobj t) B; (pdef_pret _, pdef_pret _))))).
  Qed.

  Lemma sound_se_pair {Γ Δ A A' γ γ' a a'} : STyEq Γ A A' -> SSubEq Δ γ γ' Γ ->
    STmEq Δ a a' (rt_sub A γ) -> SSubEq Δ (rs_pair γ a A) (rs_pair γ' a' A') (rc_ext Γ A).
  Proof.
    intros k l m.
    destruct (sound_pair_parts k l m)
      as [t [u [B [f [z [e [[[[[[[[h hu] hA] hA'] hf] hf'] _] ha] ha']]]]]]].
    exact (t; (sext u B; ((h, pdef_ctx_ext M N1 I P S ob V hu hA), (_;
      (pdef_sub_pair M N1 I P S ob V γ a A hf hA ha e,
       pdef_sub_pair M N1 I P S ob V γ' a' A' hf' hA' ha' e))))).
  Qed.

  Lemma sound_se_assoc {Γ Δ Θ Ξ θ δ γ} : SSubEq Δ θ θ Θ -> SSubEq Γ δ δ Δ -> SSubEq Ξ γ γ Γ ->
    SSubEq Ξ (rs_comp (rs_comp θ δ) γ) (rs_comp θ (rs_comp δ γ)) Θ.
  Proof.
    intros [d [v [[hd hv] [f [hf _]]]]] [g' [d' [[hg' hd'] [g [hg _]]]]]
      [x [g'' [[hx hg''] [h [hh _]]]]].
    destruct (pdef_unique hd' hd), (pdef_unique hg'' hg').
    refine (x; (v; ((hx, hv), (cat_comp (cat_comp h g) f; (_, _))))).
    - exact (pdef_sub_path M (pdef_sub_comp M N1 I P S ob V _ γ hh
        (pdef_sub_comp M N1 I P S ob V θ δ hg hf)) (assoc h g f)).
    - exact (pdef_sub_comp M N1 I P S ob V θ _ (pdef_sub_comp M N1 I P S ob V δ γ hh hg) hf).
  Qed.

  Lemma sound_se_idl {Γ Δ γ} : SSubEq Γ γ γ Δ -> SSubEq Γ γ (rs_comp (rs_id Δ) γ) Δ.
  Proof.
    intros [t [u [hh [f [hf _]]]]]. refine (t; (u; (hh, (f; (hf, _))))).
    exact (pdef_sub_path M
      (pdef_sub_comp M N1 I P S ob V (rs_id Δ) γ hf (pdef_pret (u; cat_id (sobj u)))) (id_right f)).
  Qed.

  Lemma sound_se_idr {Γ Δ γ} : SSubEq Γ γ γ Δ -> SSubEq Γ γ (rs_comp γ (rs_id Γ)) Δ.
  Proof.
    intros [t [u [hh [f [hf _]]]]]. refine (t; (u; (hh, (f; (hf, _))))).
    exact (pdef_sub_path M
      (pdef_sub_comp M N1 I P S ob V γ (rs_id Γ) (pdef_pret (t; cat_id (sobj t))) hf) (id_left f)).
  Qed.

  Lemma sound_se_bang_eta {Γ γ} : SSubEq Γ γ γ rc_one -> SSubEq Γ γ (rs_bang Γ) rc_one.
  Proof.
    intros [t [u [[h [d e]] [f [hf _]]]]]. destruct e.
    exact (t; (sempty M; ((h, pdef_pret _), (cwf_bang M (sobj t);
      (pdef_sub_path M hf (cwf_bang_unique M f), pdef_pret _))))).
  Qed.

  Lemma sound_se_p_pair {Γ Δ A γ a} : STyEq Γ A A -> SSubEq Δ γ γ Γ ->
    STmEq Δ a a (rt_sub A γ) -> SSubEq Δ (rs_comp (rs_p A) (rs_pair γ a A)) γ Γ.
  Proof.
    intros k l m.
    destruct (sound_pair_parts k l m)
      as [t [u [B [f [z [e [[[[[[[[h hu] hA] _] hf] _] _] ha] _]]]]]]].
    refine (t; (u; ((h, hu), (f; (_, hf))))).
    refine (pdef_sub_path M (pdef_sub_comp M N1 I P S ob V (rs_p A) _
      (pdef_sub_pair M N1 I P S ob V γ a A hf hA ha e) (pdef_pret (u; cwf_p M (sobj u) B))) _).
    exact (cwf_p_pair M f _).
  Qed.

  Lemma sound_se_pair_eta {Γ Δ A γ} : SSubEq Δ γ γ (rc_ext Γ A) ->
    SSubEq Δ γ (rs_pair (rs_comp (rs_p A) γ) (rm_sub (rm_q A) γ) A) (rc_ext Γ A).
  Proof.
    intros [t [v [[h hv] [f [hf _]]]]].
    destruct (pdef_ctx_ext_inv M N1 I P S ob V hv) as [u [B [[hu hA] e]]]. destruct e.
    refine (t; (sext u B; ((h, hv), (f; (hf, _))))).
    refine (pdef_sub_path M (pdef_sub_pair M N1 I P S ob V _ _ A
      (pdef_sub_comp M N1 I P S ob V (rs_p A) γ hf (pdef_pret (u; cwf_p M (sobj u) B))) hA
      (pdef_tm_sub M N1 I P S ob V (rm_q A) γ hf (pdef_pret (cwf_total_el M (sobj u) B)))
      (ty_subst_comp Ty f (cwf_p M (sobj u) B) B)^) _).
    exact (cwf_pair_ext_mor M f).
  Qed.

  (** * 2. Terms *)

  Lemma sound_me_trans {Γ A a a' a''} : STmEq Γ a a' A -> STmEq Γ a' a'' A -> STmEq Γ a a'' A.
  Proof.
    intros [t [h [z [hz [ha ha']]]]] m. destruct (tm_at M N1 I P S ob V h m) as [z' [_ [k k']]].
    destruct (pdef_unique ha' k). exact (t; (h, (z; (hz, (ha, k'))))).
  Qed.

  Lemma sound_me_sym {Γ A a a'} : STmEq Γ a a' A -> STmEq Γ a' a A.
  Proof. intros [t [h [z [hz [ha ha']]]]]. exact (t; (h, (z; (hz, (ha', ha))))). Qed.

  Lemma sound_me_pres {Γ Γ' A A' a a'}
    : SCtxEq Γ Γ' -> STyEq Γ A A' -> STmEq Γ a a' A -> STmEq Γ' a a' A'.
  Proof.
    intros [t [h h']] k m. destruct (ty_at M N1 I P S ob V h k) as [B [hA hA']].
    destruct (tm_at M N1 I P S ob V h m) as [z [hz ha]].
    exact (t; (h', (z; (pdef_path hA' (pdef_unique hA hz), ha)))).
  Qed.

  Lemma sound_me_sub {Γ Δ A a a' γ γ'}
    : STmEq Γ a a' A -> SSubEq Δ γ γ' Γ -> STmEq Δ (rm_sub a γ) (rm_sub a' γ') (rt_sub A γ).
  Proof.
    intros m [t [u [[h hu] [f [hf hf']]]]].
    destruct (tm_at M N1 I P S ob V hu m) as [z [hz [ha ha']]].
    exact (t; (h, (total_tm_fmor M f z; (pdef_ty_sub M N1 I P S ob V A γ hf hz,
      (pdef_tm_sub M N1 I P S ob V a γ hf ha, pdef_tm_sub M N1 I P S ob V a' γ' hf' ha'))))).
  Qed.

  Lemma sound_me_q {Γ A A'}
    : STyEq Γ A A' -> STmEq (rc_ext Γ A) (rm_q A) (rm_q A') (rt_sub A (rs_p A)).
  Proof.
    intros [t [h [B [hA _]]]].
    exact (sext t B; (pdef_ctx_ext M N1 I P S ob V h hA, (cwf_total_el M (sobj t) B;
      (pdef_ty_sub M N1 I P S ob V A (rs_p A) (t := sext t B) (pdef_pret (t; cwf_p M (sobj t) B)) hA,
       (pdef_pret _, pdef_pret _))))).
  Qed.

  Lemma sound_me_comp {Γ Δ Θ A a γ δ} : STmEq Γ a a A -> SSubEq Δ γ γ Γ -> SSubEq Θ δ δ Δ ->
    STmEq Θ (rm_sub a (rs_comp γ δ)) (rm_sub (rm_sub a γ) δ) (rt_sub (rt_sub A γ) δ).
  Proof.
    intros m [s [u [[hs hu] [f [hf _]]]]] [t [s' [[ht hs'] [g [hg _]]]]].
    destruct (pdef_unique hs' hs). destruct (tm_at M N1 I P S ob V hu m) as [z [hz [ha _]]].
    refine (t; (ht, (total_tm_fmor M g (total_tm_fmor M f z);
      (pdef_ty_sub M N1 I P S ob V _ δ hg (pdef_ty_sub M N1 I P S ob V A γ hf hz), (_,
       pdef_tm_sub M N1 I P S ob V _ δ hg (pdef_tm_sub M N1 I P S ob V a γ hf ha)))))).
    exact (pdef_path (pdef_tm_sub M N1 I P S ob V a _ (pdef_sub_comp M N1 I P S ob V γ δ hg hf) ha)
      (total_tm_fmor_comp M f g z)).
  Qed.

  Lemma sound_me_id {Γ A a} : STmEq Γ a a A -> STmEq Γ (rm_sub a (rs_id Γ)) a A.
  Proof.
    intros [t [h [z [hz [ha _]]]]]. refine (t; (h, (z; (hz, (_, ha))))).
    exact (pdef_path (pdef_tm_sub M N1 I P S ob V a (rs_id Γ) (pdef_pret (t; cat_id (sobj t))) ha)
      (total_tm_fmor_id M (sobj t) z)).
  Qed.

  Lemma sound_me_q_pair {Γ Δ A γ a} : STyEq Γ A A -> SSubEq Δ γ γ Γ ->
    STmEq Δ a a (rt_sub A γ) -> STmEq Δ (rm_sub (rm_q A) (rs_pair γ a A)) a (rt_sub A γ).
  Proof.
    intros k l m.
    destruct (sound_pair_parts k l m)
      as [t [u [B [f [z [e [[[[[[[[h hu] hA] _] hf] _] hz] ha] _]]]]]]].
    refine (t; (h, (z; (hz, (_, ha))))).
    refine (pdef_path (pdef_tm_sub M N1 I P S ob V (rm_q A) _
      (pdef_sub_pair M N1 I P S ob V γ a A hf hA ha e) (pdef_pret (cwf_total_el M (sobj u) B))) _).
    refine ((cwf_ext_tm_subst M _)^ @ cwf_ext_tm_pair M f _ @ _).
    exact (path_tmof z e).
  Qed.

End SoundSub.
