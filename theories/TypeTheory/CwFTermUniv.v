(** The universe on the term model of the calculus with a universe, the
    value [true] of the flag [u] of [CwFCalculus]. [U] in [X] is the
    class of the raw type [U], stable under substitution by the rule
    for [U[γ]]. [El t], for a term [t] of [U], is chosen as the unique
    class with the member [El a] for each member [a] of [t], and
    [(El a)[γ] = El(a[γ])] makes it stable under substitution. The code
    [N̂₁] of the unit type is the class of the raw code, with
    [El N̂₁ = N₁]. [CwFTermUnivCodes] gives the codes of Π and Σ.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), section 2.1.6, pages 12-13, for the rules U-F and
    El-F and the code of the unit type, as [CwFUniverse] gives them
    semantically, on the cwf [T] of Castellan, Clairambault and Dybjer,
    "Categories with families: unityped, simply typed, dependently
    typed", arXiv 1904.00827v2, Theorem 6 (page 34); their Theorem 10
    (page 43) states initiality without a universe, and neither source
    builds the universe on [T].

    Contents:
    1. The universe
    2. The decoding
    3. The universe structure
    4. The code of the unit type

    Layer: TypeTheory.
    Dependencies: CwF, CwFUnit, CwFUniverse, CwFCalculus,
    CwFCalculusBoundary, CwFTermClasses, CwFTermCategory, CwFTermTypes,
    CwFTermTerms, CwFTermModel, CwFTermUnitId; Hierarchy UniqueChoice;
    HoTT Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import UniqueChoice.
From Quince.TypeTheory Require Import CwF CwFUnit CwFUniverse CwFCalculus CwFCalculusBoundary
  CwFTermClasses CwFTermCategory CwFTermTypes CwFTermTerms CwFTermModel CwFTermUnitId.

Section Univ.

  Context `{Univalence}.

  (** * 1. The universe *)

  Lemma tuniv_wf (X : TCtxU true) : merely (TyRel X rt_univ rt_univ).
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    pose proof m.1 as h. strip_truncations. exact (tr (tr (Γ; (m, te_univ idpath h)))).
  Qed.

  (** [U] in [X]. *)
  Definition tuniv (X : TCtxU true) : TTy X := pcl rt_univ (tuniv_wf X).

  Definition pin_tuniv (X : TCtxU true) : PIn (tuniv X) rt_univ := pin_pcl _ _.

  Example pin_tuniv_one : PIn (tuniv (tctx_one_u true)) rt_univ := pin_tuniv (tctx_one_u true).

  Lemma tuniv_sub {X Y : TCtxU true} (s : TSub Y X) : tty_sub (tuniv X) s = tuniv Y.
  Proof.
    pose proof (tsub_rep s) as w. strip_truncations. destruct w as [Δ [Γ [γ [[[n m] ms] g]]]].
    exact (tty_path (pin_tty_sub (pin_tuniv X) ms) (pin_tuniv Y) n (te_univ_sub idpath g)).
  Qed.

  (** [a[s]], a term of [U] in [Y]. *)
  Definition tuniv_tm_sub {X Y : TCtxU true} (s : TSub Y X) (t : TTm X (tuniv X))
    : TTm Y (tuniv Y)
    := transport (TTm Y) (tuniv_sub s) (ttm_sub s t).

  Lemma pin_tuniv_tm_sub {X Y : TCtxU true} {s : TSub Y X} {t : TTm X (tuniv X)} {γ : RSub}
    {a : RTm} (ms : PIn s γ) (mt : PIn t a)
    : PIn (tuniv_tm_sub s t) (rm_sub a γ).
  Proof. exact (pin_ttm_transport _ (pin_ttm_sub ms mt)). Qed.

  (** * 2. The decoding *)

  Lemma tel_rel {X : TCtxU true} {t : TTm X (tuniv X)} {a a' : RTm} (mt : PIn t a)
    (mt' : PIn t a')
    : merely (TyRel X (rt_el a) (rt_el a')).
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    pose proof (tm_rel_at m (pin_tuniv X)
                  (pin_rel _ (tm_rel_sym X _) (tm_rel_trans X _) mt mt')) as f.
    strip_truncations. exact (tr (tr (Γ; (m, te_el idpath (tm_eq_ctx f) f)))).
  Qed.

  (** The class of [El a], for a member [a] of [t]. *)
  Definition IsTEl {X : TCtxU true} (t : TTm X (tuniv X)) (E : TTy X) : Type
    := merely {a : RTm & PIn t a * PIn E (rt_el a)}.

  Lemma tel_unique {X : TCtxU true} (t : TTm X (tuniv X)) (E E' : TTy X)
    : IsTEl t E -> IsTEl t E' -> E = E'.
  Proof.
    unfold IsTEl. intros i i'. strip_truncations.
    destruct i as [a [mt mE]], i' as [a' [mt' mE']].
    exact (pin_unique _ mE mE' (tel_rel mt mt')).
  Qed.

  Lemma tel_exists {X : TCtxU true} (t : TTm X (tuniv X)) : merely {E : TTy X & IsTEl t E}.
  Proof.
    pose proof (pin_exists _ t) as wt. strip_truncations. destruct wt as [a mt].
    exact (tr (pcl (rt_el a) (tel_rel mt mt); tr (a; (mt, pin_pcl _ _)))).
  Qed.

  (** [El t]. *)
  Definition tel {X : TCtxU true} (t : TTm X (tuniv X)) : TTy X
    := (iota (IsTEl t) _ (tel_exists t, tel_unique t)).1.

  Lemma pin_tel {X : TCtxU true} {t : TTm X (tuniv X)} {a : RTm} (mt : PIn t a)
    : PIn (tel t) (rt_el a).
  Proof.
    pose proof (iota (IsTEl t) _ (tel_exists t, tel_unique t)).2 as i.
    unfold IsTEl in i. strip_truncations. destruct i as [a' [mt' mE]].
    exact (pin_pres _ (ty_rel_sym X) (ty_rel_trans X) mE (tel_rel mt' mt)).
  Qed.

  (** [El t[s] = El(t[s])]. *)
  Lemma tel_sub {X Y : TCtxU true} (s : TSub Y X) (t : TTm X (tuniv X))
    : tty_sub (tel t) s = tel (tuniv_tm_sub s t).
  Proof.
    pose proof (tsub_rep s) as w. pose proof (pin_exists _ t) as wt. strip_truncations.
    destruct w as [Δ [Γ [γ [[[n m] ms] g]]]], wt as [a mt].
    pose proof (tm_wf_at mt m (pin_tuniv X)) as f. strip_truncations.
    exact (tty_path (pin_tty_sub (pin_tel mt) ms) (pin_tel (pin_tuniv_tm_sub ms mt)) n
             (te_el_sub idpath f g)).
  Qed.

  (** * 3. The universe structure *)

  (** The universe on [T] at [true]. *)
  Definition term_univ_str : UnivStr (term_cwf_u true)
    := @Build_UnivStr _ _ (term_cwf_u true) tuniv (fun X Y s => tuniv_sub s) (fun X t => tel t)
         (fun X Y s t => tel_sub s t).

  Example term_univ_str_el {X : TCtxU true} (t : TTm X (tuniv X))
    : univ_el term_univ_str t = tel t
    := idpath.

  Example term_univ_subst {X Y : TCtxU true} (s : TSub Y X) (t : TTm X (tuniv X))
    : univ_subst term_univ_str s t = tuniv_tm_sub s t
    := idpath.

  (** * 4. The code of the unit type *)

  Lemma tcunit_wf (X : TCtxU true) : merely (TmRel X (tuniv X) rm_cunit rm_cunit).
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    pose proof m.1 as h. strip_truncations.
    exact (tr (tm_rel_in m (pin_tuniv X) (me_cunit idpath h))).
  Qed.

  (** [N̂₁] in [X]. *)
  Definition tcunit (X : TCtxU true) : TTm X (tuniv X) := pcl rm_cunit (tcunit_wf X).

  Example pin_tcunit (X : TCtxU true) : PIn (tcunit X) rm_cunit := pin_pcl _ _.

  (** [El N̂₁ = N₁]. *)
  Lemma tel_cunit (X : TCtxU true) : tel (tcunit X) = tunit X.
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    pose proof m.1 as h. strip_truncations.
    exact (tty_path (pin_tel (pin_pcl _ _)) (pin_tunit X) m (te_el_cunit idpath h)).
  Qed.

  Lemma tcunit_sub {X Y : TCtxU true} (s : TSub Y X) : tuniv_tm_sub s (tcunit X) = tcunit Y.
  Proof.
    pose proof (tsub_rep s) as w. strip_truncations. destruct w as [Δ [Γ [γ [[[n m] ms] g]]]].
    exact (ttm_path (pin_tuniv_tm_sub ms (pin_pcl _ _)) (pin_pcl _ _) n (pin_tuniv Y)
             (me_cunit_sub idpath g)).
  Qed.

  (** The code of the unit type of [term_unit_str_u true]. *)
  Definition term_univ_unit : UnivUnit term_univ_str (term_unit_str_u true)
    := @Build_UnivUnit _ _ (term_cwf_u true) term_univ_str (term_unit_str_u true) tcunit tel_cunit
         (fun X Y s => tcunit_sub s).

  Example term_univ_unit_code (X : TCtxU true) : univ_unit_code term_univ_unit X = tcunit X
    := idpath.

End Univ.
