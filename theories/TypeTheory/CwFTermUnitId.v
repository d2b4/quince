(** The unit type and extensional identity types on the term model. The
    class of [N₁] is a type in every class of contexts, stable under
    substitution by [N₁[γ] = N₁], and every term of it is the class of
    [tt] by [a = tt]: an [N₁]-structure. The class of [I_B(a, a')], for
    members [B], [a], [a'] of a type and two of its terms, and the class
    of [r(a)] are chosen as the unique classes with such members. By
    reflection a term of [I_A(t, t')] forces [t = t'], and by [c = r(a)]
    any two of its terms are equal, so the pairs [(t', c)] form a
    contractible type: an [Iₑₓₜ]-structure.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definitions 24 and 25 (pages 35-36) on the cwf [T] of
    Theorem 6 (page 34), for the unit and identity rules of
    [CwFCalculus]; Theorem 10 (page 43) states that [T] with these
    rules carries the structures, and the paper gives no proof here.

    Contents:
    1. The unit type
    2. The identity type
    3. Reflexivity
    4. The structures

    Layer: TypeTheory.
    Dependencies: CwF, CwFUnit, CwFIdentity, CwFCalculus,
    CwFCalculusBoundary, CwFTermClasses, CwFTermCategory, CwFTermTypes,
    CwFTermTerms, CwFTermModel; Hierarchy UniqueChoice; HoTT Basics,
    Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import UniqueChoice.
From Quince.TypeTheory Require Import CwF CwFUnit CwFIdentity CwFCalculus CwFCalculusBoundary
  CwFTermClasses CwFTermCategory CwFTermTypes CwFTermTerms CwFTermModel.

Section UnitId.

  Context `{Univalence}.

  (** * 1. The unit type *)

  Lemma tunit_wf (X : TCtx) : merely (TyRel X rt_unit rt_unit).
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    pose proof m.1 as h. strip_truncations. exact (tr (tr (Γ; (m, te_unit h)))).
  Qed.

  (** [N₁] in [X]. *)
  Definition tunit (X : TCtx) : TTy X := pcl rt_unit (tunit_wf X).

  Definition pin_tunit (X : TCtx) : PIn (tunit X) rt_unit := pin_pcl _ _.

  Example pin_tunit_one : PIn (tunit tctx_one) rt_unit := pin_tunit tctx_one.

  Lemma tunit_sub {X Y : TCtx} (s : TSub Y X) : tty_sub (tunit X) s = tunit Y.
  Proof.
    pose proof (tsub_rep s) as w. strip_truncations. destruct w as [Δ [Γ [γ [[[n m] ms] g]]]].
    exact (tty_path (pin_tty_sub (pin_tunit X) ms) (pin_tunit Y) n (te_unit_sub g)).
  Qed.

  Lemma ttt_wf (X : TCtx) : merely (TmRel X (tunit X) rm_tt rm_tt).
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    pose proof m.1 as h. strip_truncations. exact (tr (tm_rel_in m (pin_tunit X) (me_tt h))).
  Qed.

  (** [tt]. *)
  Definition ttt (X : TCtx) : TTm X (tunit X) := pcl rm_tt (ttt_wf X).

  Example pin_ttt (X : TCtx) : PIn (ttt X) rm_tt := pin_pcl _ _.

  Lemma ttm_unit_eta {X : TCtx} (t : TTm X (tunit X)) : t = ttt X.
  Proof.
    pose proof (ttm_rep t) as w. strip_truncations. destruct w as [Γ [B [a [[[m mA] mt] e]]]].
    pose proof (tty_rel mA (pin_tunit X) m) as f. strip_truncations.
    exact (ttm_path mt (pin_pcl _ _) m (pin_tunit X) (me_unit_eta (me_conv f e))).
  Qed.

  (** * 2. The identity type *)

  Lemma teq_rel {X : TCtx} {A : TTy X} {t t' : TTm X A} {B B' : RTy} {a a' b b' : RTm}
    (mA : PIn A B) (mA' : PIn A B') (mt : PIn t a) (mt' : PIn t' a') (nt : PIn t b)
    (nt' : PIn t' b')
    : merely (TyRel X (rt_eq B a a') (rt_eq B' b b')).
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    pose proof (tty_rel mA mA' m) as e.
    pose proof (tm_rel_at m mA (pin_rel _ (tm_rel_sym X A) (tm_rel_trans X A) mt nt)) as f.
    pose proof (tm_rel_at m mA (pin_rel _ (tm_rel_sym X A) (tm_rel_trans X A) mt' nt')) as g.
    strip_truncations. exact (tr (tr (Γ; (m, te_eq e f g)))).
  Qed.

  (** The class of [I_B(a, a')], for members [B] of [A], [a] of [t] and
      [a'] of [t']. *)
  Definition IsTEq {X : TCtx} (A : TTy X) (t t' : TTm X A) (E : TTy X) : Type
    := merely {B : RTy & {a : RTm & {a' : RTm & PIn A B * PIn t a * PIn t' a'
                                                * PIn E (rt_eq B a a')}}}.

  Lemma teq_unique {X : TCtx} (A : TTy X) (t t' : TTm X A) (E E' : TTy X)
    : IsTEq A t t' E -> IsTEq A t t' E' -> E = E'.
  Proof.
    unfold IsTEq. intros i i'. strip_truncations.
    destruct i as [B [a [a' [[[mA mt] mt'] mE]]]], i' as [B' [b [b' [[[nA nt] nt'] nE]]]].
    exact (pin_unique _ mE nE (teq_rel mA nA mt mt' nt nt')).
  Qed.

  Lemma teq_exists {X : TCtx} (A : TTy X) (t t' : TTm X A) : merely {E : TTy X & IsTEq A t t' E}.
  Proof.
    pose proof (pin_exists _ A) as wA. pose proof (pin_exists _ t) as wt.
    pose proof (pin_exists _ t') as wt'. strip_truncations.
    destruct wA as [B mA], wt as [a mt], wt' as [a' mt'].
    exact (tr (pcl (rt_eq B a a') (teq_rel mA mA mt mt' mt mt');
               tr (B; (a; (a'; (((mA, mt), mt'), pin_pcl _ _)))))).
  Qed.

  (** [I_A(t, t')]. *)
  Definition teq {X : TCtx} (A : TTy X) (t t' : TTm X A) : TTy X
    := (iota (IsTEq A t t') _ (teq_exists A t t', teq_unique A t t')).1.

  Lemma pin_teq {X : TCtx} {A : TTy X} {t t' : TTm X A} {B : RTy} {a a' : RTm} (mA : PIn A B)
    (mt : PIn t a) (mt' : PIn t' a')
    : PIn (teq A t t') (rt_eq B a a').
  Proof.
    pose proof (iota (IsTEq A t t') _ (teq_exists A t t', teq_unique A t t')).2 as i.
    unfold IsTEq in i. strip_truncations. destruct i as [B' [b [b' [[[nA nt] nt'] nE]]]].
    exact (pin_pres _ (ty_rel_sym X) (ty_rel_trans X) nE (teq_rel nA mA nt nt' mt mt')).
  Qed.

  Example pin_teq_unit (X : TCtx) : PIn (teq (tunit X) (ttt X) (ttt X)) (rt_eq rt_unit rm_tt rm_tt)
    := pin_teq (pin_tunit X) (pin_pcl _ _) (pin_pcl _ _).

  Lemma teq_sub {X Y : TCtx} (s : TSub Y X) (A : TTy X) (t t' : TTm X A)
    : tty_sub (teq A t t') s = teq (tty_sub A s) (ttm_sub s t) (ttm_sub s t').
  Proof.
    pose proof (tsub_rep s) as w. pose proof (pin_exists _ A) as wA.
    pose proof (pin_exists _ t) as wt. pose proof (pin_exists _ t') as wt'. strip_truncations.
    destruct w as [Δ [Γ [γ [[[n m] ms] g]]]], wA as [B mA], wt as [a mt], wt' as [a' mt'].
    pose proof (tty_rel mA mA m) as e. pose proof (tm_wf_at mt m mA) as f.
    pose proof (tm_wf_at mt' m mA) as f'. strip_truncations.
    exact (tty_path (pin_tty_sub (pin_teq mA mt mt') ms)
             (pin_teq (pin_tty_sub mA ms) (pin_ttm_sub ms mt) (pin_ttm_sub ms mt')) n
             (te_eq_sub e f f' g)).
  Qed.

  (** Any two terms of [I_A(t, t')] are equal: each is [r(a)]. *)
  Lemma teq_tm_path {X : TCtx} {A : TTy X} {t t' : TTm X A} (c c' : TTm X (teq A t t'))
    : c = c'.
  Proof.
    pose proof (pin_exists _ X) as wX. pose proof (pin_exists _ A) as wA.
    pose proof (pin_exists _ t) as wt. pose proof (pin_exists _ t') as wt'.
    pose proof (pin_exists _ c) as wc. pose proof (pin_exists _ c') as wc'. strip_truncations.
    destruct wX as [Γ m], wA as [B mA], wt as [a mt], wt' as [a' mt'], wc as [k mc],
      wc' as [k' mc'].
    pose proof (tm_wf_at mc m (pin_teq mA mt mt')) as h.
    pose proof (tm_wf_at mc' m (pin_teq mA mt mt')) as h'. strip_truncations.
    exact (ttm_path mc mc' m (pin_teq mA mt mt')
             (me_trans (me_eq_uip h) (me_sym (me_eq_uip h')))).
  Qed.

  (** Reflection: a term of [I_A(t, t')] forces [t = t']. *)
  Lemma teq_reflect {X : TCtx} {A : TTy X} {t t' : TTm X A} (c : TTm X (teq A t t')) : t = t'.
  Proof.
    pose proof (pin_exists _ X) as wX. pose proof (pin_exists _ A) as wA.
    pose proof (pin_exists _ t) as wt. pose proof (pin_exists _ t') as wt'.
    pose proof (pin_exists _ c) as wc. strip_truncations.
    destruct wX as [Γ m], wA as [B mA], wt as [a mt], wt' as [a' mt'], wc as [k mc].
    pose proof (tm_wf_at mc m (pin_teq mA mt mt')) as h. pose proof (tm_wf_at mt m mA) as f.
    pose proof (tm_wf_at mt' m mA) as f'. strip_truncations.
    exact (ttm_path mt mt' m mA (me_reflect f f' h)).
  Qed.

  (** * 3. Reflexivity *)

  Lemma trefl_rel {X : TCtx} {A : TTy X} {t : TTm X A} {a a' : RTm} (mt : PIn t a)
    (mt' : PIn t a')
    : merely (TmRel X (teq A t t) (rm_refl a) (rm_refl a')).
  Proof.
    pose proof (tty_rep A) as w. strip_truncations. destruct w as [Γ [B [[m mA] _]]].
    pose proof (tm_rel_at m mA (pin_rel _ (tm_rel_sym X A) (tm_rel_trans X A) mt mt')) as f.
    strip_truncations. exact (tr (tm_rel_in m (pin_teq mA mt mt) (me_refl f))).
  Qed.

  (** The class of [r(a)], for a member [a] of [t]. *)
  Definition IsTRefl {X : TCtx} {A : TTy X} (t : TTm X A) (u : TTm X (teq A t t)) : Type
    := merely {a : RTm & PIn t a * PIn u (rm_refl a)}.

  Lemma trefl_unique {X : TCtx} {A : TTy X} (t : TTm X A) (u u' : TTm X (teq A t t))
    : IsTRefl t u -> IsTRefl t u' -> u = u'.
  Proof.
    unfold IsTRefl. intros i i'. strip_truncations.
    destruct i as [a [mt mu]], i' as [a' [mt' mu']].
    exact (pin_unique _ mu mu' (trefl_rel mt mt')).
  Qed.

  Lemma trefl_exists {X : TCtx} {A : TTy X} (t : TTm X A)
    : merely {u : TTm X (teq A t t) & IsTRefl t u}.
  Proof.
    pose proof (pin_exists _ t) as wt. strip_truncations. destruct wt as [a mt].
    exact (tr (pcl (rm_refl a) (trefl_rel mt mt); tr (a; (mt, pin_pcl _ _)))).
  Qed.

  (** [r(t)], a term of [I_A(t, t)]. *)
  Definition trefl {X : TCtx} {A : TTy X} (t : TTm X A) : TTm X (teq A t t)
    := (iota (IsTRefl t) _ (trefl_exists t, trefl_unique t)).1.

  Lemma pin_trefl {X : TCtx} {A : TTy X} {t : TTm X A} {a : RTm} (mt : PIn t a)
    : PIn (trefl t) (rm_refl a).
  Proof.
    pose proof (iota (IsTRefl t) _ (trefl_exists t, trefl_unique t)).2 as i.
    unfold IsTRefl in i. strip_truncations. destruct i as [a' [mt' mu]].
    exact (pin_pres _ (tm_rel_sym X _) (tm_rel_trans X _) mu (trefl_rel mt' mt)).
  Qed.

  Example pin_trefl_tt (X : TCtx) : PIn (trefl (ttt X)) (rm_refl rm_tt)
    := pin_trefl (pin_pcl _ _).

  (** * 4. The structures *)

  (** The [N₁]-structure on [T]. *)
  Definition term_unit_str : UnitStr term_cwf
    := @Build_UnitStr _ _ term_cwf tunit (fun X Y s => tunit_sub s)
         (fun X => Build_Contr _ (ttt X) (fun t => (ttm_unit_eta t)^)).

  Example term_unit_str_ty (X : TCtx) : unit_ty term_unit_str X = tunit X := idpath.

  Lemma teq_contr {X : TCtx} {A : TTy X} (t : TTm X A)
    : Contr {t' : TTm X A & TTm X (teq A t t')}.
  Proof.
    snapply (Build_Contr _ (t; trefl t)). intros [t' c].
    srapply path_sigma.
    - exact (teq_reflect c).
    - apply teq_tm_path.
  Defined. (* data: the center is [(t, r(t))] *)

  (** The [Iₑₓₜ]-structure on [T]. *)
  Definition term_id_str : IdStr term_cwf
    := @Build_IdStr _ _ term_cwf (fun X A t t' => teq A t t') (fun X A t => trefl t)
         (fun X A t => teq_contr t) (fun X Y s A t t' => teq_sub s A t t').

  Example term_id_str_refl {X : TCtx} {A : TTy X} (t : TTm X A)
    : id_refl term_id_str t = trefl t
    := idpath.

End UnitId.
