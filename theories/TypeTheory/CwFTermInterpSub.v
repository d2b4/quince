(** The interpretation of the term model's classes of substitutions and
    terms. Over [CwFTermInterp]'s telescopes of classes of contexts and
    types of classes of types, in a category with families [M] with a
    unit type, extensional identity types, Π- and Σ-types and a closed
    base type, a class of substitutions goes to a morphism of [M]
    ([int_tsub]) and a class of terms to a term ([int_ttm]), each the
    one value the partial interpretation of [CwFInterp] takes at all its
    members, chosen by unique choice. The class of [id] goes to the
    identity ([int_tsub_id]), and the class of [tt] to [tt].

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43), as [CwFTermInterp] does.

    Contents:
    1. Substitutions
    2. Terms

    Layer: TypeTheory.
    Dependencies: CwF, CwFUnit, CwFIdentity, CwFPi, CwFSigma,
    CwFCalculus, CwFTelescope, CwFInterp, CwFSound, CwFSoundness,
    CwFTermClasses, CwFTermCategory, CwFTermTypes, CwFTermTerms,
    CwFTermUnitId, CwFTermInterp; Hierarchy UniqueChoice; Categories
    Category, Functor; HoTT Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import UniqueChoice.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF CwFUnit CwFIdentity CwFPi CwFSigma CwFCalculus
  CwFTelescope CwFInterp CwFSound CwFSoundness CwFTermClasses CwFTermCategory CwFTermTypes
  CwFTermTerms CwFTermUnitId CwFTermInterp.

Section InterpSub.

  Context `{Univalence} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation iS := (int_sub M N1 I P S ob).
  Local Notation iM := (int_tm M N1 I P S ob).
  Local Notation int_tctx := (int_tctx M N1 I P S ob).
  Local Notation pdef_int_tctx := (pdef_int_tctx M N1 I P S ob).
  Local Notation int_tty := (int_tty M N1 I P S ob).
  Local Notation pdef_int_tty := (pdef_int_tty M N1 I P S ob).

  (** * 1. Substitutions *)

  (** A sound equation of substitutions at members of [X] and [Y] holds
      at their telescopes. *)
  Lemma subat_tctx {X Y : TCtx} {Δ Γ : RCtx} {γ γ' : RSub} (m : CIn X Δ) (n : CIn Y Γ)
    (e : SSubEq M N1 I P S ob pnone Δ γ γ' Γ)
    : SubAt M N1 I P S ob pnone (int_tctx X) (int_tctx Y) γ γ'.
  Proof.
    destruct e as [t [u [[d d'] a]]].
    pose proof (transport (fun v => SubAt M N1 I P S ob pnone v u γ γ') (pdef_unique d (pdef_int_tctx m)) a)
      as a'.
    exact (transport (fun v => SubAt M N1 I P S ob pnone (int_tctx X) v γ γ')
             (pdef_unique d' (pdef_int_tctx n)) a').
  Qed.

  (** [f] is the value at some member of [s]. *)
  Definition IsISub (X Y : TCtx) (s : TSub X Y) (f : hom (sobj (int_tctx X)) (sobj (int_tctx Y)))
    : Type
    := merely {Δ : RCtx & {Γ : RCtx & {γ : RSub &
         CIn X Δ * CIn Y Γ * PIn s γ * PDef (iS γ (int_tctx X)) (int_tctx Y; f)}}}.

  Lemma isub_at {X Y : TCtx} {s : TSub X Y} {Δ Γ : RCtx} {γ : RSub}
    {f : hom (sobj (int_tctx X)) (sobj (int_tctx Y))}
    (m : CIn X Δ) (n : CIn Y Γ) (ms : PIn s γ) (i : IsISub X Y s f)
    : PDef (iS γ (int_tctx X)) (int_tctx Y; f).
  Proof.
    strip_truncations. destruct i as [Δ0 [Γ0 [γ0 [[[m0 n0] ms0] d0]]]].
    pose proof (sub_rel_at m0 n0 (pin_rel _ (sub_rel_sym X Y) (sub_rel_trans X Y) ms0 ms)) as r.
    strip_truncations.
    destruct (subat_tctx m0 n0 (sound_sub M N1 I P S ob pnone r)) as [g [d1 d2]].
    exact (transport (fun z => PDef (iS γ (int_tctx X)) z) (pdef_unique d1 d0) d2).
  Qed.

  Lemma isub_unique (X Y : TCtx) (s : TSub X Y) (f f' : hom (sobj (int_tctx X)) (sobj (int_tctx Y)))
    : IsISub X Y s f -> IsISub X Y s f' -> f = f'.
  Proof.
    intros i i'.
    pose proof (fun Δ Γ γ (m : CIn X Δ) (n : CIn Y Γ) (ms : PIn s γ) => isub_at m n ms i') as a.
    strip_truncations. destruct i as [Δ [Γ [γ [[[m n] ms] d]]]].
    exact (path_pair_hset (pdef_unique d (a Δ Γ γ m n ms))).
  Qed.

  Lemma isub_exists (X Y : TCtx) (s : TSub X Y)
    : merely {f : hom (sobj (int_tctx X)) (sobj (int_tctx Y)) & IsISub X Y s f}.
  Proof.
    pose proof (tsub_rep s) as w. strip_truncations. destruct w as [Δ [Γ [γ [[[m n] ms] e]]]].
    destruct (subat_tctx m n (sound_sub M N1 I P S ob pnone e)) as [f [d _]].
    exact (tr (f; tr (Δ; (Γ; (γ; (((m, n), ms), d)))))).
  Qed.

  (** The morphism of a class of substitutions. *)
  Definition int_tsub {X Y : TCtx} (s : TSub X Y) : hom (sobj (int_tctx X)) (sobj (int_tctx Y))
    := (iota (IsISub X Y s) _ (isub_exists X Y s, isub_unique X Y s)).1.

  Lemma pdef_int_tsub {X Y : TCtx} {s : TSub X Y} {Δ Γ : RCtx} {γ : RSub}
    (m : CIn X Δ) (n : CIn Y Γ) (ms : PIn s γ)
    : PDef (iS γ (int_tctx X)) (int_tctx Y; int_tsub s).
  Proof. exact (isub_at m n ms (iota (IsISub X Y s) _ (isub_exists X Y s, isub_unique X Y s)).2). Qed.

  (** The class of [id] goes to the identity. *)
  Lemma int_tsub_id (X : TCtx) : int_tsub (tsub_id X) = cat_id _.
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    exact (path_pair_hset (pdef_unique (pdef_int_tsub m m (pin_tsub_id m)) (pdef_pret _))).
  Qed.

  Example int_tsub_id_one : int_tsub (tsub_id tctx_one) = cat_id _ := int_tsub_id tctx_one.

  (** * 2. Terms *)

  (** A sound equation of terms at a member of [X] holds at its telescope. *)
  Lemma tmat_tctx {X : TCtx} {Γ : RCtx} {a a' : RTm} {B : RTy} (m : CIn X Γ)
    (e : STmEq M N1 I P S ob pnone Γ a a' B)
    : TmAt M N1 I P S ob pnone (int_tctx X) a a' B.
  Proof.
    destruct e as [t [d z]].
    exact (transport (fun u => TmAt M N1 I P S ob pnone u a a' B) (pdef_unique d (pdef_int_tctx m)) z).
  Qed.

  (** [u] is the value at some member of [t]. *)
  Definition IsITm (X : TCtx) (A : TTy X) (t : TTm X A) (u : Tm (sobj (int_tctx X); int_tty A))
    : Type
    := merely {Γ : RCtx & {B : RTy & {a : RTm &
         CIn X Γ * PIn A B * PIn t a * PDef (iM a (int_tctx X)) (int_tty A; u)}}}.

  Lemma itm_at {X : TCtx} {A : TTy X} {t : TTm X A} {Γ : RCtx} {B : RTy} {a : RTm}
    {u : Tm (sobj (int_tctx X); int_tty A)}
    (m : CIn X Γ) (mA : PIn A B) (mt : PIn t a) (i : IsITm X A t u)
    : PDef (iM a (int_tctx X)) (int_tty A; u).
  Proof.
    strip_truncations. destruct i as [Γ0 [B0 [a0 [[[m0 mA0] mt0] d0]]]].
    pose proof (tm_rel_at m0 mA0 (pin_rel _ (tm_rel_sym X A) (tm_rel_trans X A) mt0 mt)) as r.
    strip_truncations.
    destruct (tmat_tctx m0 (sound_tm M N1 I P S ob pnone r)) as [z [_ [d1 d2]]].
    exact (transport (fun w => PDef (iM a (int_tctx X)) w) (pdef_unique d1 d0) d2).
  Qed.

  Lemma itm_unique (X : TCtx) (A : TTy X) (t : TTm X A) (u u' : Tm (sobj (int_tctx X); int_tty A))
    : IsITm X A t u -> IsITm X A t u' -> u = u'.
  Proof.
    intros i i'.
    pose proof (fun Γ B a (m : CIn X Γ) (mA : PIn A B) (mt : PIn t a) => itm_at m mA mt i') as w.
    strip_truncations. destruct i as [Γ [B [a [[[m mA] mt] d]]]].
    exact (path_pair_hset (pdef_unique d (w Γ B a m mA mt))).
  Qed.

  Lemma itm_exists (X : TCtx) (A : TTy X) (t : TTm X A)
    : merely {u : Tm (sobj (int_tctx X); int_tty A) & IsITm X A t u}.
  Proof.
    pose proof (ttm_rep t) as w. strip_truncations. destruct w as [Γ [B [a [[[m mA] mt] e]]]].
    destruct (tmat_tctx m (sound_tm M N1 I P S ob pnone e)) as [z [dB [da _]]].
    pose proof (pdef_unique dB (pdef_int_tty m mA)) as p.
    refine (tr (transport (fun A' => Tm (sobj (int_tctx X); A')) p z.2;
                tr (Γ; (B; (a; (((m, mA), mt), _)))))).
    exact (transport (fun w => PDef (iM a (int_tctx X)) w) (path_sigma' _ p idpath) da).
  Qed.

  (** The term of a class of terms. *)
  Definition int_ttm {X : TCtx} {A : TTy X} (t : TTm X A) : Tm (sobj (int_tctx X); int_tty A)
    := (iota (IsITm X A t) _ (itm_exists X A t, itm_unique X A t)).1.

  Lemma pdef_int_ttm {X : TCtx} {A : TTy X} {t : TTm X A} {Γ : RCtx} {B : RTy} {a : RTm}
    (m : CIn X Γ) (mA : PIn A B) (mt : PIn t a)
    : PDef (iM a (int_tctx X)) (int_tty A; int_ttm t).
  Proof. exact (itm_at m mA mt (iota (IsITm X A t) _ (itm_exists X A t, itm_unique X A t)).2). Qed.

  (** The class of [1] goes to the unit type, and that of [tt] to [tt]. *)
  Lemma int_tty_unit (X : TCtx) : int_tty (tunit X) = unit_ty N1 (sobj (int_tctx X)).
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    exact (pdef_unique (pdef_int_tty m (pin_tunit X)) (pdef_pret _)).
  Qed.

  Example int_ttm_tt (X : TCtx)
    : transport (fun B : Ty (sobj (int_tctx X)) => Tm (sobj (int_tctx X); B)) (int_tty_unit X)
        (int_ttm (ttt X))
      = unit_tt N1 (sobj (int_tctx X)).
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    pose proof (pdef_unique (pdef_int_ttm m (pin_tunit X) (pin_pcl rm_tt (ttt_wf X))) (pdef_pret _))
      as e.
    refine (_ @ pr2_path e).
    apply (ap (fun p => transport (fun B : Ty (sobj (int_tctx X)) => Tm (sobj (int_tctx X); B)) p
                          (int_ttm (ttt X)))).
    apply path_ishprop.
  Qed.

End InterpSub.
