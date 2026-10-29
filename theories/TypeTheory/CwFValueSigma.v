(** The values of the interpretation of [CwFInterp] at the instantiation
    and at Σ-types: [⟨id, a⟩] has as its value [CwFWeaken]'s
    [cwf_inst]; [Σ(A, B)] the type [CwFSigma]'s structure gives the
    values of [A] and [B]; the pair [⟨a, b⟩_B] and the projections
    [fst] and [snd] the pairing and projections of that structure, at a
    path of types that their values check. Each value is a definition
    from the values of the parts, and each comes with an example at the
    unit type. Substitution commutes with transport along a path of
    types. [CwFSoundSigma] proves the rules of Σ sound from these.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), Theorem 3.35, as [CwFSound] does; split from
    [CwFSoundSigma] on 2026-10-28 (S17-4).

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

Section ValueSigma.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (V : Partial (UnivCodesStr N1 P S)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation iT := (int_ty_u M N1 I P S ob V).
  Local Notation iS := (int_sub_u M N1 I P S ob V).
  Local Notation iM := (int_tm_u M N1 I P S ob V).

  (** [⟨id, a⟩_A] at [t] is [cwf_inst x] into [t · B], where [A] is [B] and [a] is [x]. *)
  Definition pdef_sub_inst (Γ : RCtx) (a : RTm) (A : RTy) {t : SCtx M} {B : Ty (sobj t)}
    {x : Tm (sobj t; B)} (hA : PDef (iT A t) B) (ha : PDef (iM a t) (B; x))
    : PDef (iS (rs_inst Γ a A) t) (sext t B; cwf_inst M x)
    := pdef_sub_pair M N1 I P S ob V (rs_id Γ) a A (pdef_pret (t; cat_id (sobj t))) hA ha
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
         (pdef_ty_sub M N1 I P S ob V rt_base (rs_p rt_base)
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

End ValueSigma.
