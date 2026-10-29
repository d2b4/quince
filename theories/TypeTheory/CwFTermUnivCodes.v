(** The codes of Π and Σ in the universe of [CwFTermUniv], on the term
    model at the value [true] of the flag [u] of [CwFCalculus]. The
    code [Π̂(t, b)], for a code [t] in [X] and a code [b] over
    [X.El t], is chosen as the unique class with the member [Π̂(a, b₀)]
    for members [a] of [t] and [b₀] of [b]; it decodes to
    [Π(El t, El b)] and is stable under substitution, with [b]
    substituted along the weakening [s⁺] of [CwFUniverseCodes], which
    has the class of the raw weakening [γ⁺] as a member. [Σ̂(t, b)] is
    the same with Σ. With the code of the unit type they make the
    universe with codes of [CwFUniverseStr].

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), section 2.1.6, page 13, the rule U-Π and its
    analogue for Σ, as [CwFUniverseCodes] and [CwFUniverseSigma] give
    them semantically, on the cwf [T] of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 6 (page 34); neither
    source builds the codes on [T].

    Contents:
    1. Weakening along a decoded code
    2. The code of Π
    3. The code of Σ
    4. The universe with codes

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, CwFUniverse, CwFUniverseCodes,
    CwFUniverseSigma, CwFUniverseStr, CwFCalculus, CwFCalculusBoundary,
    CwFTermClasses, CwFTermCategory, CwFTermTypes, CwFTermTerms,
    CwFTermModel, CwFTermUnitId, CwFTermPi, CwFTermLam, CwFTermSigma,
    CwFTermProj, CwFTermUniv;
    Hierarchy UniqueChoice; HoTT Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import UniqueChoice.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFUniverse CwFUniverseCodes CwFUniverseSigma
  CwFUniverseStr CwFCalculus CwFCalculusBoundary CwFTermClasses CwFTermCategory CwFTermTypes
  CwFTermTerms CwFTermModel CwFTermUnitId CwFTermPi CwFTermLam CwFTermSigma CwFTermProj
  CwFTermUniv.

Section UnivCodes.

  Context `{Univalence}.

  Local Notation UTm X := (TTm X (tuniv X)).

  (** * 1. Weakening along a decoded code *)

  (** A transport along a path of types in the domain keeps the members. *)
  Lemma pin_tsub_transport_dom {X Y : TCtxU true} {A A' : TTy Y} (e : A = A')
    {s : TSub (text Y A) X} {γ : RSub} (ms : PIn s γ)
    : PIn (transport (fun B => TSub (text Y B) X) e s) γ.
  Proof. destruct e. exact ms. Qed.

  (** [s⁺ : Y.El(t[s]) -> X.El t] has the member [γ⁺]. *)
  Lemma pin_tuniv_weaken {X Y : TCtxU true} {s : TSub Y X} {t : UTm X} {γ : RSub} {a : RTm}
    (ms : PIn s γ) (mt : PIn t a)
    : PIn (univ_weaken term_univ_str s t) (rs_weak γ (rt_el a)).
  Proof. exact (pin_tsub_transport_dom _ (pin_tweaken ms (pin_tel mt))). Qed.

  (** [b[s⁺]] has the member [b₀[γ⁺]]. *)
  Example pin_tuniv_subst_ext {X Y : TCtxU true} {s : TSub Y X} {t : UTm X}
    {b : UTm (text X (tel t))} {γ : RSub} {a b0 : RTm} (ms : PIn s γ) (mt : PIn t a)
    (mb : PIn b b0)
    : PIn (univ_subst_ext term_univ_str s t b) (rm_sub b0 (rs_weak γ (rt_el a)))
    := pin_tuniv_tm_sub (pin_tuniv_weaken ms mt) mb.

  (** * 2. The code of Π *)

  Lemma tcpi_rel {X : TCtxU true} {t : UTm X} {b : UTm (text X (tel t))} {a0 a1 b0 b1 : RTm}
    (ma : PIn t a0) (ma' : PIn t a1) (mb : PIn b b0) (mb' : PIn b b1)
    : merely (TmRel X (tuniv X) (rm_cpi a0 b0) (rm_cpi a1 b1)).
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    pose proof (tm_rel_at m (pin_tuniv X)
                  (pin_rel _ (tm_rel_sym X _) (tm_rel_trans X _) ma ma')) as f.
    pose proof (tm_rel_at (cin_text m (pin_tel ma)) (pin_tuniv _)
                  (pin_rel _ (tm_rel_sym _ _) (tm_rel_trans _ _) mb mb')) as g.
    strip_truncations. exact (tr (tm_rel_in m (pin_tuniv X) (me_cpi idpath f g))).
  Qed.

  (** The class of [Π̂(a, b₀)], for members [a] of [t] and [b₀] of [b]. *)
  Definition IsTCPi {X : TCtxU true} (t : UTm X) (b : UTm (text X (tel t))) (v : UTm X) : Type
    := merely {a : RTm & {b0 : RTm & PIn t a * PIn b b0 * PIn v (rm_cpi a b0)}}.

  Lemma tcpi_unique {X : TCtxU true} (t : UTm X) (b : UTm (text X (tel t))) (v v' : UTm X)
    : IsTCPi t b v -> IsTCPi t b v' -> v = v'.
  Proof.
    unfold IsTCPi. intros i i'. strip_truncations.
    destruct i as [a [b0 [[ma mb] mv]]], i' as [a' [b1 [[ma' mb'] mv']]].
    exact (pin_unique _ mv mv' (tcpi_rel ma ma' mb mb')).
  Qed.

  Lemma tcpi_exists {X : TCtxU true} (t : UTm X) (b : UTm (text X (tel t)))
    : merely {v : UTm X & IsTCPi t b v}.
  Proof.
    pose proof (pin_exists _ t) as wt. pose proof (pin_exists _ b) as wb. strip_truncations.
    destruct wt as [a ma], wb as [b0 mb].
    exact (tr (pcl (rm_cpi a b0) (tcpi_rel ma ma mb mb); tr (a; (b0; ((ma, mb), pin_pcl _ _))))).
  Qed.

  (** [Π̂(t, b)]. *)
  Definition tcpi {X : TCtxU true} (t : UTm X) (b : UTm (text X (tel t))) : UTm X
    := (iota (IsTCPi t b) _ (tcpi_exists t b, tcpi_unique t b)).1.

  Lemma pin_tcpi {X : TCtxU true} {t : UTm X} {b : UTm (text X (tel t))} {a b0 : RTm}
    (ma : PIn t a) (mb : PIn b b0)
    : PIn (tcpi t b) (rm_cpi a b0).
  Proof.
    pose proof (iota (IsTCPi t b) _ (tcpi_exists t b, tcpi_unique t b)).2 as i.
    unfold IsTCPi in i. strip_truncations. destruct i as [a' [b1 [[ma' mb'] mv]]].
    exact (pin_pres _ (tm_rel_sym X _) (tm_rel_trans X _) mv (tcpi_rel ma' ma mb' mb)).
  Qed.

  Example pin_tcpi_cunit (X : TCtxU true)
    : PIn (tcpi (tcunit X) (tcunit (text X (tel (tcunit X))))) (rm_cpi rm_cunit rm_cunit)
    := pin_tcpi (pin_pcl _ _) (pin_pcl _ _).

  (** [El Π̂(t, b) = Π(El t, El b)]. *)
  Lemma tel_cpi {X : TCtxU true} (t : UTm X) (b : UTm (text X (tel t)))
    : tel (tcpi t b) = tpi (tel t) (tel b).
  Proof.
    pose proof (pin_exists _ X) as w. pose proof (pin_exists _ t) as wt.
    pose proof (pin_exists _ b) as wb. strip_truncations.
    destruct w as [Γ m], wt as [a ma], wb as [b0 mb].
    pose proof (tm_wf_at ma m (pin_tuniv X)) as f.
    pose proof (tm_wf_at mb (cin_text m (pin_tel ma)) (pin_tuniv _)) as g. strip_truncations.
    exact (tty_path (pin_tel (pin_tcpi ma mb)) (pin_tpi (pin_tel ma) (pin_tel mb)) m
             (te_el_cpi idpath (tm_eq_ctx f) f g)).
  Qed.

  (** [Π̂(t, b)[s] = Π̂(t[s], b[s⁺])]. *)
  Lemma tcpi_sub {X Y : TCtxU true} (s : TSub Y X) (t : UTm X) (b : UTm (text X (tel t)))
    : tuniv_tm_sub s (tcpi t b)
      = tcpi (tuniv_tm_sub s t) (univ_subst_ext term_univ_str s t b).
  Proof.
    pose proof (tsub_rep s) as w. pose proof (pin_exists _ t) as wt.
    pose proof (pin_exists _ b) as wb. strip_truncations.
    destruct w as [Δ [Γ [γ [[[n m] ms] g]]]], wt as [a ma], wb as [b0 mb].
    pose proof (tm_wf_at ma m (pin_tuniv X)) as f.
    pose proof (tm_wf_at mb (cin_text m (pin_tel ma)) (pin_tuniv _)) as h. strip_truncations.
    exact (ttm_path (pin_tuniv_tm_sub ms (pin_tcpi ma mb))
             (pin_tcpi (pin_tuniv_tm_sub ms ma) (pin_tuniv_subst_ext ms ma mb)) n (pin_tuniv Y)
             (me_cpi_sub idpath f h g)).
  Qed.

  (** The universe of [term_univ_str] closed under the Π of [term_pi_str_u true]. *)
  Definition term_univ_pi : UnivPi term_univ_str (term_pi_str_u true)
    := @Build_UnivPi _ _ (term_cwf_u true) term_univ_str (term_pi_str_u true)
         (fun X t b => tcpi t b) (fun X Y s t b => tcpi_sub s t b) (fun X t b => tel_cpi t b).

  Example term_univ_pi_code {X : TCtxU true} (t : UTm X) (b : UTm (text X (tel t)))
    : univ_pi term_univ_pi t b = tcpi t b
    := idpath.

  (** * 3. The code of Σ *)

  Lemma tcsig_rel {X : TCtxU true} {t : UTm X} {b : UTm (text X (tel t))} {a0 a1 b0 b1 : RTm}
    (ma : PIn t a0) (ma' : PIn t a1) (mb : PIn b b0) (mb' : PIn b b1)
    : merely (TmRel X (tuniv X) (rm_csig a0 b0) (rm_csig a1 b1)).
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    pose proof (tm_rel_at m (pin_tuniv X)
                  (pin_rel _ (tm_rel_sym X _) (tm_rel_trans X _) ma ma')) as f.
    pose proof (tm_rel_at (cin_text m (pin_tel ma)) (pin_tuniv _)
                  (pin_rel _ (tm_rel_sym _ _) (tm_rel_trans _ _) mb mb')) as g.
    strip_truncations. exact (tr (tm_rel_in m (pin_tuniv X) (me_csig idpath f g))).
  Qed.

  (** The class of [Σ̂(a, b₀)], for members [a] of [t] and [b₀] of [b]. *)
  Definition IsTCSig {X : TCtxU true} (t : UTm X) (b : UTm (text X (tel t))) (v : UTm X) : Type
    := merely {a : RTm & {b0 : RTm & PIn t a * PIn b b0 * PIn v (rm_csig a b0)}}.

  Lemma tcsig_unique {X : TCtxU true} (t : UTm X) (b : UTm (text X (tel t))) (v v' : UTm X)
    : IsTCSig t b v -> IsTCSig t b v' -> v = v'.
  Proof.
    unfold IsTCSig. intros i i'. strip_truncations.
    destruct i as [a [b0 [[ma mb] mv]]], i' as [a' [b1 [[ma' mb'] mv']]].
    exact (pin_unique _ mv mv' (tcsig_rel ma ma' mb mb')).
  Qed.

  Lemma tcsig_exists {X : TCtxU true} (t : UTm X) (b : UTm (text X (tel t)))
    : merely {v : UTm X & IsTCSig t b v}.
  Proof.
    pose proof (pin_exists _ t) as wt. pose proof (pin_exists _ b) as wb. strip_truncations.
    destruct wt as [a ma], wb as [b0 mb].
    exact (tr (pcl (rm_csig a b0) (tcsig_rel ma ma mb mb); tr (a; (b0; ((ma, mb), pin_pcl _ _))))).
  Qed.

  (** [Σ̂(t, b)]. *)
  Definition tcsig {X : TCtxU true} (t : UTm X) (b : UTm (text X (tel t))) : UTm X
    := (iota (IsTCSig t b) _ (tcsig_exists t b, tcsig_unique t b)).1.

  Lemma pin_tcsig {X : TCtxU true} {t : UTm X} {b : UTm (text X (tel t))} {a b0 : RTm}
    (ma : PIn t a) (mb : PIn b b0)
    : PIn (tcsig t b) (rm_csig a b0).
  Proof.
    pose proof (iota (IsTCSig t b) _ (tcsig_exists t b, tcsig_unique t b)).2 as i.
    unfold IsTCSig in i. strip_truncations. destruct i as [a' [b1 [[ma' mb'] mv]]].
    exact (pin_pres _ (tm_rel_sym X _) (tm_rel_trans X _) mv (tcsig_rel ma' ma mb' mb)).
  Qed.

  Example pin_tcsig_cunit (X : TCtxU true)
    : PIn (tcsig (tcunit X) (tcunit (text X (tel (tcunit X))))) (rm_csig rm_cunit rm_cunit)
    := pin_tcsig (pin_pcl _ _) (pin_pcl _ _).

  (** [El Σ̂(t, b) = Σ(El t, El b)]. *)
  Lemma tel_csig {X : TCtxU true} (t : UTm X) (b : UTm (text X (tel t)))
    : tel (tcsig t b) = tsig (tel t) (tel b).
  Proof.
    pose proof (pin_exists _ X) as w. pose proof (pin_exists _ t) as wt.
    pose proof (pin_exists _ b) as wb. strip_truncations.
    destruct w as [Γ m], wt as [a ma], wb as [b0 mb].
    pose proof (tm_wf_at ma m (pin_tuniv X)) as f.
    pose proof (tm_wf_at mb (cin_text m (pin_tel ma)) (pin_tuniv _)) as g. strip_truncations.
    exact (tty_path (pin_tel (pin_tcsig ma mb)) (pin_tsig (pin_tel ma) (pin_tel mb)) m
             (te_el_csig idpath (tm_eq_ctx f) f g)).
  Qed.

  (** [Σ̂(t, b)[s] = Σ̂(t[s], b[s⁺])]. *)
  Lemma tcsig_sub {X Y : TCtxU true} (s : TSub Y X) (t : UTm X) (b : UTm (text X (tel t)))
    : tuniv_tm_sub s (tcsig t b)
      = tcsig (tuniv_tm_sub s t) (univ_subst_ext term_univ_str s t b).
  Proof.
    pose proof (tsub_rep s) as w. pose proof (pin_exists _ t) as wt.
    pose proof (pin_exists _ b) as wb. strip_truncations.
    destruct w as [Δ [Γ [γ [[[n m] ms] g]]]], wt as [a ma], wb as [b0 mb].
    pose proof (tm_wf_at ma m (pin_tuniv X)) as f.
    pose proof (tm_wf_at mb (cin_text m (pin_tel ma)) (pin_tuniv _)) as h. strip_truncations.
    exact (ttm_path (pin_tuniv_tm_sub ms (pin_tcsig ma mb))
             (pin_tcsig (pin_tuniv_tm_sub ms ma) (pin_tuniv_subst_ext ms ma mb)) n (pin_tuniv Y)
             (me_csig_sub idpath f h g)).
  Qed.

  (** The universe of [term_univ_str] closed under the Σ of [term_sigma_str_u true]. *)
  Definition term_univ_sigma : UnivSigma term_univ_str (term_sigma_str_u true)
    := @Build_UnivSigma _ _ (term_cwf_u true) term_univ_str (term_sigma_str_u true)
         (fun X t b => tcsig t b) (fun X Y s t b => tcsig_sub s t b) (fun X t b => tel_csig t b).

  Example term_univ_sigma_code {X : TCtxU true} (t : UTm X) (b : UTm (text X (tel t)))
    : univ_sig term_univ_sigma t b = tcsig t b
    := idpath.

  (** * 4. The universe with codes *)

  (** The universe with codes on [T] at [true]. *)
  Definition term_univ_codes
    : UnivCodesStr (term_unit_str_u true) (term_pi_str_u true) (term_sigma_str_u true)
    := Build_UnivCodesStr term_univ_str term_univ_unit term_univ_pi term_univ_sigma.

  Example term_univ_codes_univ : ucs_univ term_univ_codes = term_univ_str := idpath.

End UnivCodes.
