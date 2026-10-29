(** Soundness of the interpretation of [CwFInterp] for the rules of
    Σ-types: [Σ(A, B)] formed from [A] and [B] over [Γ · A], and stable
    under substitution with [B] substituted along the weakening [γ⁺];
    the pair [⟨a, b⟩_B] of [a : A] and [b : B[⟨id, a⟩]], the projections
    [fst] and [snd], their β and η rules, and pairing stable under
    substitution. The instantiation [⟨id, a⟩] has as its value
    [CwFWeaken]'s [cwf_inst], by definition of both. Each rule is a
    lemma from the soundness of the premises, in the sense of
    [CwFSound], to that of the conclusion, from one equation of
    [CwFSigma]'s structure: [Σ(A, B)[s] = Σ(A[s], B[s⁺])], its
    counterpart for pairing, and pairing an equivalence.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), Theorem 3.35, as [CwFSound] does.

    Contents:
    1. Values of the instantiation and of Σ
    2. The rules of Σ

    Layer: TypeTheory.
    Dependencies: CwF, CwFUnit, CwFIdentity, CwFPi, CwFSigma, CwFWeaken,
    NaturalModelCwF, CwFCalculus, CwFTelescope, CwFInterp, CwFSound,
    CwFSoundSub, CwFSoundPi; Categories Category, Functor, Elements;
    HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUnit CwFIdentity CwFPi CwFSigma CwFWeaken
  NaturalModelCwF CwFCalculus CwFTelescope CwFInterp CwFSound CwFSoundSub CwFSoundPi.

Section SoundSigma.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation iT := (int_ty M N1 I P S ob).
  Local Notation iS := (int_sub M N1 I P S ob).
  Local Notation iM := (int_tm M N1 I P S ob).
  Local Notation STyEq := (STyEq M N1 I P S ob).
  Local Notation SSubEq := (SSubEq M N1 I P S ob).
  Local Notation STmEq := (STmEq M N1 I P S ob).
  Local Notation ty_at := (ty_at M N1 I P S ob).
  Local Notation tm_at := (tm_at M N1 I P S ob).
  Local Notation ctx_ext := (pdef_ctx_ext M N1 I P S ob).
  Local Notation ctx_ext_inv := (pdef_ctx_ext_inv M N1 I P S ob).
  Local Notation ty_sub := (pdef_ty_sub M N1 I P S ob).
  Local Notation tm_sub := (pdef_tm_sub M N1 I P S ob).
  Local Notation sub_weak := (pdef_sub_weak M N1 I P S ob).

  (** * 1. Values of the instantiation and of Σ *)

  (** [⟨id, a⟩_A] at [t] is [cwf_inst x] into [t · B], where [A] is [B] and [a] is [x]. *)
  Definition pdef_sub_inst (Γ : RCtx) (a : RTm) (A : RTy) {t : SCtx M} {B : Ty (sobj t)}
    {x : Tm (sobj t; B)} (hA : PDef (iT A t) B) (ha : PDef (iM a t) (B; x))
    : PDef (iS (rs_inst Γ a A) t) (sext t B; cwf_inst M x)
    := pdef_sub_pair M N1 I P S ob (rs_id Γ) a A (pdef_pret (t; cat_id (sobj t))) hA ha
         (ty_subst_id Ty B)^.

  (** [⟨id, tt⟩] at [t] is [cwf_inst tt]. *)
  Example pdef_sub_inst_tt (t : SCtx M)
    : PDef (iS (rs_inst rc_one rm_tt rt_unit) t)
        (sext t (unit_ty N1 (sobj t)); cwf_inst M (unit_tt N1 (sobj t)))
    := pdef_sub_inst rc_one rm_tt rt_unit (pdef_pret _) (pdef_pret _).

  (** [Σ(A, B)] is [Σ(X, Y)] where [A] is [X] and [B] is [Y] at [t · X]. *)
  Definition pdef_ty_sig (A B : RTy) {t : SCtx M} {X : Ty (sobj t)} {Y : Ty (sobj (sext t X))}
    (hA : PDef (iT A t) X) (hB : PDef (iT B (sext t X)) Y)
    : PDef (iT (rt_sig A B) t) (sig_ty S X Y)
    := pdef_pbind hA (pdef_pbind hB (pdef_pret (sig_ty S X Y))).

  Example pdef_ty_sig_base
    : PDef (iT (rt_sig rt_base (rt_sub rt_base (rs_p rt_base))) (sempty M))
        (sig_ty S ob (ty_subst Ty (cwf_p M (cwf_empty M) ob) ob))
    := pdef_ty_sig rt_base _ (t := sempty M) (pdef_pret ob)
         (pdef_ty_sub M N1 I P S ob rt_base (rs_p rt_base)
           (t := sext (sempty M) ob) (pdef_pret (sempty M; cwf_p M (cwf_empty M) ob))
           (pdef_pret ob)).

  Lemma pdef_ty_sig_inv {A B : RTy} {t : SCtx M} {Z : Ty (sobj t)}
    (h : PDef (iT (rt_sig A B) t) Z)
    : {X : Ty (sobj t) & {Y : Ty (sobj (sext t X)) &
        PDef (iT A t) X * PDef (iT B (sext t X)) Y * (sig_ty S X Y = Z)}}.
  Proof.
    destruct (pdef_pbind_inv h) as [X [hA k]]. destruct (pdef_pbind_inv k) as [Y [hB k']].
    exact (X; (Y; (hA, hB, k'.2))).
  Qed.

  (** [⟨a, b⟩_B] is the pair of [z.2] and [w.2], with [w.1 = Y[⟨id, z.2⟩]]. *)
  Definition pdef_tm_pair (B : RTy) (a b : RTm) {t : SCtx M} {z : TmOf M t}
    {Y : Ty (sobj (sext t z.1))} {w : TmOf M t} (ha : PDef (iM a t) z)
    (hB : PDef (iT B (sext t z.1)) Y) (hb : PDef (iM b t) w)
    (e : w.1 = ty_subst Ty (cwf_inst M z.2) Y)
    : PDef (iM (rm_pair B a b) t)
        (sig_ty S z.1 Y; sig_pair S ((z.2; transport (fun B' => Tm (sobj t; B')) e w.2)
          : sig_tm_pairs M z.1 Y))
    := pdef_pbind ha (pdef_pbind hB (pdef_pbind hb (pdef_pbind (pdef_pcheck_along M w _ e)
         (pdef_pret ((sig_ty S z.1 Y; sig_pair S ((z.2; transport (fun B' => Tm (sobj t; B')) e w.2)
           : sig_tm_pairs M z.1 Y)) : TmOf M t))))).

  (** [⟨tt, tt⟩_{N₁}] at [t], a pair in [Σ(N₁, N₁)], with [tt] of type [N₁[⟨id, tt⟩]]. *)
  Definition tt_pair_ty (t : SCtx M) : unit_ty N1 (sobj t)
      = ty_subst Ty (cwf_inst M (unit_tt N1 (sobj t))) (unit_ty N1 (sobj (sext t (unit_ty N1 _))))
    := (unit_ty_subst N1 (cwf_inst M (unit_tt N1 (sobj t))))^.

  Definition tt_pair (t : SCtx M)
    : sig_tm_pairs M (unit_ty N1 (sobj t)) (unit_ty N1 (sobj (sext t (unit_ty N1 _))))
    := (unit_tt N1 (sobj t); transport (fun B' => Tm (sobj t; B')) (tt_pair_ty t)
         (unit_tt N1 (sobj t))).

  Example tt_pair_fst (t : SCtx M) : (tt_pair t).1 = unit_tt N1 (sobj t) := idpath.

  Example pdef_tm_pair_tt (t : SCtx M)
    : PDef (iM (rm_pair rt_unit rm_tt rm_tt) t)
        (sig_ty S (unit_ty N1 (sobj t)) (unit_ty N1 _); sig_pair S (tt_pair t))
    := pdef_tm_pair rt_unit rm_tt rm_tt (z := (unit_ty N1 _; unit_tt N1 _))
         (w := (unit_ty N1 _; unit_tt N1 _)) (pdef_pret _) (pdef_pret _) (pdef_pret _)
         (tt_pair_ty t).

  (** [fst_{A,B} c] is [fst] of [c]'s value, a term of [Σ(X, Y)] along [e]. *)
  Definition pdef_tm_fst (A B : RTy) (c : RTm) {t : SCtx M} {X : Ty (sobj t)}
    {Y : Ty (sobj (sext t X))} {z : TmOf M t} (hA : PDef (iT A t) X)
    (hB : PDef (iT B (sext t X)) Y) (hc : PDef (iM c t) z) (e : z.1 = sig_ty S X Y)
    : PDef (iM (rm_fst A B c) t) (X; sig_fst S (transport (fun B' => Tm (sobj t; B')) e z.2))
    := pdef_pbind hA (pdef_pbind hB (pdef_pbind hc (pdef_pbind (pdef_pcheck_along M z _ e)
         (pdef_pret ((X; sig_fst S (transport (fun B' => Tm (sobj t; B')) e z.2)) : TmOf M t))))).

  (** [fst ⟨tt, tt⟩] at [t] is [fst] of the pair. *)
  Example pdef_tm_fst_tt (t : SCtx M)
    : PDef (iM (rm_fst rt_unit rt_unit (rm_pair rt_unit rm_tt rm_tt)) t)
        (unit_ty N1 (sobj t); sig_fst S (sig_pair S (tt_pair t)))
    := pdef_tm_fst rt_unit rt_unit _ (pdef_pret _) (pdef_pret _) (pdef_tm_pair_tt t) idpath.

  (** [snd_{A,B} c] is [snd] of [c]'s value, of type [Y[⟨id, fst c⟩]]. *)
  Definition pdef_tm_snd (A B : RTy) (c : RTm) {t : SCtx M} {X : Ty (sobj t)}
    {Y : Ty (sobj (sext t X))} {z : TmOf M t} (hA : PDef (iT A t) X)
    (hB : PDef (iT B (sext t X)) Y) (hc : PDef (iM c t) z) (e : z.1 = sig_ty S X Y)
    : PDef (iM (rm_snd A B c) t)
        (ty_subst Ty (cwf_inst M (sig_fst S (transport (fun B' => Tm (sobj t; B')) e z.2))) Y;
         sig_snd S (transport (fun B' => Tm (sobj t; B')) e z.2))
    := pdef_pbind hA (pdef_pbind hB (pdef_pbind hc (pdef_pbind (pdef_pcheck_along M z _ e)
         (pdef_pret ((ty_subst Ty (cwf_inst M (sig_fst S
           (transport (fun B' => Tm (sobj t; B')) e z.2))) Y;
           sig_snd S (transport (fun B' => Tm (sobj t; B')) e z.2)) : TmOf M t))))).

  (** [snd ⟨tt, tt⟩] at [t] is [snd] of the pair. *)
  Example pdef_tm_snd_tt (t : SCtx M)
    : PDef (iM (rm_snd rt_unit rt_unit (rm_pair rt_unit rm_tt rm_tt)) t)
        (ty_subst Ty (cwf_inst M (sig_fst S (sig_pair S (tt_pair t)))) (unit_ty N1 _);
         sig_snd S (sig_pair S (tt_pair t)))
    := pdef_tm_snd rt_unit rt_unit _ (pdef_pret _) (pdef_pret _) (pdef_tm_pair_tt t) idpath.

  (** Substitution commutes with transport along a path of types. *)
  Lemma tm_subst_transport {t u : SCtx M} (f : hom (sobj t) (sobj u)) {W W' : Ty (sobj u)}
    (e : W = W') (w : Tm (sobj u; W))
    : tm_subst Ty Tm f (transport (fun B' => Tm (sobj u; B')) e w)
      = transport (fun B' => Tm (sobj t; B')) (ap (ty_subst Ty f) e) (tm_subst Ty Tm f w).
  Proof. destruct e. reflexivity. Qed.

  (** * 2. The rules of Σ *)

  Lemma sound_te_sig {Γ A A' B B'}
    : STyEq Γ A A' -> STyEq (rc_ext Γ A) B B' -> STyEq Γ (rt_sig A B) (rt_sig A' B').
  Proof.
    intros [t [h [X [hA hA']]]] k. destruct (ty_at (ctx_ext h hA) k) as [Y [hB hB']].
    exact (t; (h, (sig_ty S X Y; (pdef_ty_sig A B hA hB, pdef_ty_sig A' B' hA' hB')))).
  Qed.

  Lemma sound_te_sig_sub {Γ Δ A B γ} : STyEq (rc_ext Γ A) B B -> SSubEq Δ γ γ Γ ->
    STyEq Δ (rt_sub (rt_sig A B) γ) (rt_sig (rt_sub A γ) (rt_sub B (rs_weak γ A))).
  Proof.
    intros [v [hv [Y [hB _]]]] [t [u [[h hu] [f [hf _]]]]].
    destruct (ctx_ext_inv hv) as [u' [X [[hu' hA] e]]]. destruct e.
    pose proof (pdef_unique hu hu') as e. destruct e.
    refine (t; (h, (_; (pdef_path (ty_sub _ γ hf (pdef_ty_sig A B hA hB))
      (sig_ty_subst M S _ _ f X Y), _)))).
    exact (pdef_ty_sig _ _ (ty_sub A γ hf hA) (ty_sub B (rs_weak γ A) (sub_weak γ A hf hA) hB)).
  Qed.

  Lemma sound_me_pair {Γ A B B' a a' b b'} : STyEq (rc_ext Γ A) B B' -> STmEq Γ a a' A ->
    STmEq Γ b b' (rt_sub B (rs_inst Γ a A)) ->
    STmEq Γ (rm_pair B a b) (rm_pair B' a' b') (rt_sig A B).
  Proof.
    intros k [t [h [[X x] [hX [ha ha']]]]] m.
    destruct (ty_at (ctx_ext h hX) k) as [Y [hB hB']].
    destruct (tm_at h m) as [w [hw [hb hb']]].
    pose (e := pdef_unique hw (ty_sub B _ (pdef_sub_inst Γ a A hX ha) hB)).
    exact (t; (h, ((sig_ty S X Y; sig_pair S ((x; transport (fun B' => Tm (sobj t; B')) e w.2)
      : sig_tm_pairs M X Y)) : TmOf M t; (pdef_ty_sig A B hX hB,
      (pdef_tm_pair B a b ha hB hb e, pdef_tm_pair B' a' b' ha' hB' hb' e))))).
  Qed.

  Lemma sound_me_fst {Γ A A' B B' c c'} : STyEq Γ A A' -> STyEq (rc_ext Γ A) B B' ->
    STmEq Γ c c' (rt_sig A B) -> STmEq Γ (rm_fst A B c) (rm_fst A' B' c') A.
  Proof.
    intros [t [h [X [hA hA']]]] k m. destruct (ty_at (ctx_ext h hA) k) as [Y [hB hB']].
    destruct (tm_at h m) as [z [hz [hc hc']]].
    pose (e := pdef_unique hz (pdef_ty_sig A B hA hB)).
    exact (t; (h, ((X; sig_fst S (transport (fun B' => Tm (sobj t; B')) e z.2)) : TmOf M t;
      (hA, (pdef_tm_fst A B c hA hB hc e, pdef_tm_fst A' B' c' hA' hB' hc' e))))).
  Qed.

  Lemma sound_me_snd {Γ A A' B B' c c'} : STyEq Γ A A' -> STyEq (rc_ext Γ A) B B' ->
    STmEq Γ c c' (rt_sig A B) ->
    STmEq Γ (rm_snd A B c) (rm_snd A' B' c') (rt_sub B (rs_inst Γ (rm_fst A B c) A)).
  Proof.
    intros [t [h [X [hA hA']]]] k m. destruct (ty_at (ctx_ext h hA) k) as [Y [hB hB']].
    destruct (tm_at h m) as [z [hz [hc hc']]].
    pose (e := pdef_unique hz (pdef_ty_sig A B hA hB)).
    exact (t; (h, ((ty_subst Ty (cwf_inst M (sig_fst S
      (transport (fun B' => Tm (sobj t; B')) e z.2))) Y;
      sig_snd S (transport (fun B' => Tm (sobj t; B')) e z.2)) : TmOf M t;
      (ty_sub B _ (pdef_sub_inst Γ _ A hA (pdef_tm_fst A B c hA hB hc e)) hB,
      (pdef_tm_snd A B c hA hB hc e, pdef_tm_snd A' B' c' hA' hB' hc' e))))).
  Qed.

  Lemma sound_me_sig_fst_beta {Γ A B a b} : STyEq (rc_ext Γ A) B B -> STmEq Γ a a A ->
    STmEq Γ b b (rt_sub B (rs_inst Γ a A)) -> STmEq Γ (rm_fst A B (rm_pair B a b)) a A.
  Proof.
    intros k [t [h [[X x] [hX [ha _]]]]] m.
    destruct (ty_at (ctx_ext h hX) k) as [Y [hB _]].
    destruct (tm_at h m) as [w [hw [hb _]]].
    pose (e := pdef_unique hw (ty_sub B _ (pdef_sub_inst Γ a A hX ha) hB)).
    refine (t; (h, ((X; x); (hX, (_, ha))))).
    exact (pdef_path (pdef_tm_fst A B _ hX hB (pdef_tm_pair B a b ha hB hb e) idpath)
      (ap (exist _ X) (sig_fst_pair M S _))).
  Qed.

  Lemma sound_me_sig_snd_beta {Γ A B a b} : STyEq (rc_ext Γ A) B B -> STmEq Γ a a A ->
    STmEq Γ b b (rt_sub B (rs_inst Γ a A)) ->
    STmEq Γ (rm_snd A B (rm_pair B a b)) b (rt_sub B (rs_inst Γ a A)).
  Proof.
    intros k [t [h [[X x] [hX [ha _]]]]] m.
    destruct (ty_at (ctx_ext h hX) k) as [Y [hB _]].
    destruct (tm_at h m) as [w [hw [hb _]]].
    pose (e := pdef_unique hw (ty_sub B _ (pdef_sub_inst Γ a A hX ha) hB)).
    refine (t; (h, (w; (hw, (_, hb))))).
    refine (pdef_path (pdef_tm_snd A B _ hX hB (pdef_tm_pair B a b ha hB hb e) idpath) _).
    exact (ap (fun p : sig_tm_pairs M X Y => ((ty_subst Ty (cwf_inst M p.1) Y; p.2) : TmOf M t))
      (@eissect _ _ _ (sig_pair_equiv M S _ X Y)
        (x; transport (fun B' => Tm (sobj t; B')) e w.2)) @ path_tmof M w e).
  Qed.

  Lemma sound_me_sig_eta {Γ A B c} : STyEq (rc_ext Γ A) B B -> STmEq Γ c c (rt_sig A B) ->
    STmEq Γ (rm_pair B (rm_fst A B c) (rm_snd A B c)) c (rt_sig A B).
  Proof.
    intros _ [t [h [z [hz [hc _]]]]].
    destruct (pdef_ty_sig_inv (Z := z.1) hz) as [X [Y [[hA hB] e]]].
    refine (t; (h, (z; (hz, (_, hc))))).
    refine (pdef_path (pdef_tm_pair B _ _ (pdef_tm_fst A B c hA hB hc e^) hB
      (pdef_tm_snd A B c hA hB hc e^) idpath) _).
    exact (ap (exist _ (sig_ty S X Y)) (sig_pair_eta M S _) @ path_tmof M z e^).
  Qed.

  Lemma sound_me_pair_sub {Γ Δ A B a b γ} : STyEq (rc_ext Γ A) B B -> STmEq Γ a a A ->
    STmEq Γ b b (rt_sub B (rs_inst Γ a A)) -> SSubEq Δ γ γ Γ ->
    STmEq Δ (rm_sub (rm_pair B a b) γ)
      (rm_pair (rt_sub B (rs_weak γ A)) (rm_sub a γ) (rm_sub b γ)) (rt_sub (rt_sig A B) γ).
  Proof.
    intros k ma m [t [u [[h hu] [f [hf _]]]]].
    destruct (tm_at hu ma) as [[X x] [hX [ha _]]].
    destruct (ty_at (ctx_ext hu hX) k) as [Y [hB _]].
    destruct (tm_at hu m) as [w [hw [hb _]]].
    pose (e := pdef_unique hw (ty_sub B _ (pdef_sub_inst Γ a A hX ha) hB)).
    refine (t; (h, (total_tm_fmor M f ((sig_ty S X Y; sig_pair S
      ((x; transport (fun B' => Tm (sobj u; B')) e w.2) : sig_tm_pairs M X Y)) : TmOf M u);
      (ty_sub _ γ hf (pdef_ty_sig A B hX hB),
      (tm_sub _ γ hf (pdef_tm_pair B a b ha hB hb e), _))))).
    refine (pdef_path (pdef_tm_pair _ _ _ (tm_sub a γ hf ha)
      (ty_sub B (rs_weak γ A) (sub_weak γ A hf hX) hB) (tm_sub b γ hf hb)
      (ap (ty_subst Ty f) e @ cwf_inst_subst_ty M f x Y)) _).
    refine (path_sigma' _ (sig_ty_subst M S _ _ f X Y) (sig_pair_subst M S _ _ f X Y _) @ _)^.
    refine (ap (fun q => ((sig_ty S (ty_subst Ty f X) (ty_subst Ty (cwf_weaken M f X) Y);
      sig_pair S ((tm_subst Ty Tm f x; q) : sig_tm_pairs M _ _)) : TmOf M t)) _).
    exact (ap (transport (fun B' => Tm (sobj t; B')) _) (tm_subst_transport f e w.2)
      @ (transport_pp (fun B' => Tm (sobj t; B')) _ _ _)^).
  Qed.

End SoundSigma.
