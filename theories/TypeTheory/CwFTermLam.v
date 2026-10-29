(** Π-types on the term model, abstraction and the Π-structure. The
    classes of [λ(b₀)] and [λ⁻¹(c₀)], for members [b₀] of [b] and [c₀]
    of [c], are chosen as the unique classes with such members. The
    rules [λ⁻¹(λ(b)) = b] and [λ(λ⁻¹(c)) = c] make [λ] a bijection, and
    [λ(b)[γ] = λ(b[γ⁺])] its stability under substitution along
    [CwFTermPi]'s [Π(A, B)[γ] = Π(A[γ], B[γ⁺])]: a Π-structure.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 28 (page 40) on the cwf [T] of Theorem 6
    (page 34), for the Π rules of [CwFCalculus]; Theorem 10 (page 43)
    states that [T] with these rules carries the structure, and the
    paper gives no proof here.

    Contents:
    1. Abstraction and its inverse
    2. The Π-structure

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, CwFPi, CwFCalculus,
    CwFCalculusBoundary, CwFTermClasses, CwFTermCategory, CwFTermTypes,
    CwFTermTerms, CwFTermModel, CwFTermPi; Hierarchy UniqueChoice; HoTT
    Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import UniqueChoice.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFPi CwFCalculus CwFCalculusBoundary
  CwFTermClasses CwFTermCategory CwFTermTypes CwFTermTerms CwFTermModel CwFTermPi.

Section Lam.

  Context `{Univalence}.

  (** * 1. Abstraction and its inverse *)

  Lemma tlam_rel {X : TCtx} {A : TTy X} {B : TTy (text X A)} {b : TTm (text X A) B}
    {b0 b1 : RTm} (mb : PIn b b0) (mb' : PIn b b1)
    : merely (TmRel X (tpi A B) (rm_lam b0) (rm_lam b1)).
  Proof.
    pose proof (tty_rep A) as w. pose proof (pin_exists _ B) as wB. strip_truncations.
    destruct w as [Γ [A0 [[m mA] e]]], wB as [B0 mB].
    pose proof (tm_rel_at (cin_text m mA) mB (pin_rel _ (tm_rel_sym _ B) (tm_rel_trans _ B) mb mb'))
      as f.
    strip_truncations. exact (tr (tm_rel_in m (pin_tpi mA mB) (me_lam e f))).
  Qed.

  (** The class of [λ(b₀)], for a member [b₀] of [b]. *)
  Definition IsTLam {X : TCtx} {A : TTy X} {B : TTy (text X A)} (b : TTm (text X A) B)
    (u : TTm X (tpi A B))
    : Type
    := merely {b0 : RTm & PIn b b0 * PIn u (rm_lam b0)}.

  Lemma tlam_unique {X : TCtx} {A : TTy X} {B : TTy (text X A)} (b : TTm (text X A) B)
    (u u' : TTm X (tpi A B))
    : IsTLam b u -> IsTLam b u' -> u = u'.
  Proof.
    unfold IsTLam. intros i i'. strip_truncations.
    destruct i as [b0 [mb mu]], i' as [b1 [mb' mu']].
    exact (pin_unique _ mu mu' (tlam_rel mb mb')).
  Qed.

  Lemma tlam_exists {X : TCtx} {A : TTy X} {B : TTy (text X A)} (b : TTm (text X A) B)
    : merely {u : TTm X (tpi A B) & IsTLam b u}.
  Proof.
    pose proof (pin_exists _ b) as wb. strip_truncations. destruct wb as [b0 mb].
    exact (tr (pcl (rm_lam b0) (tlam_rel mb mb); tr (b0; (mb, pin_pcl _ _)))).
  Qed.

  (** [λ(b)]. *)
  Definition tlam {X : TCtx} {A : TTy X} {B : TTy (text X A)} (b : TTm (text X A) B)
    : TTm X (tpi A B)
    := (iota (IsTLam b) _ (tlam_exists b, tlam_unique b)).1.

  Lemma pin_tlam {X : TCtx} {A : TTy X} {B : TTy (text X A)} {b : TTm (text X A) B} {b0 : RTm}
    (mb : PIn b b0)
    : PIn (tlam b) (rm_lam b0).
  Proof.
    pose proof (iota (IsTLam b) _ (tlam_exists b, tlam_unique b)).2 as i.
    unfold IsTLam in i. strip_truncations. destruct i as [b1 [mb' mu]].
    exact (pin_pres _ (tm_rel_sym X _) (tm_rel_trans X _) mu (tlam_rel mb' mb)).
  Qed.

  Example pin_tlam_q
    : PIn (tlam (tq tctx_one term_cwf_base)) (rm_lam (rm_q rt_base))
    := pin_tlam (pin_tq cin_one (pin_pcl _ _)).

  Lemma tunlam_rel {X : TCtx} {A : TTy X} {B : TTy (text X A)} {c : TTm X (tpi A B)}
    {c0 c1 : RTm} (mc : PIn c c0) (mc' : PIn c c1)
    : merely (TmRel (text X A) B (rm_unlam c0) (rm_unlam c1)).
  Proof.
    pose proof (tty_rep A) as w. pose proof (pin_exists _ B) as wB. strip_truncations.
    destruct w as [Γ [A0 [[m mA] _]]], wB as [B0 mB].
    pose proof (tty_rel mB mB (cin_text m mA)) as e.
    pose proof (tm_rel_at m (pin_tpi mA mB)
                  (pin_rel _ (tm_rel_sym _ _) (tm_rel_trans _ _) mc mc')) as f.
    strip_truncations. exact (tr (tm_rel_in (cin_text m mA) mB (me_unlam e f))).
  Qed.

  (** The class of [λ⁻¹(c₀)], for a member [c₀] of [c]. *)
  Definition IsTUnlam {X : TCtx} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tpi A B))
    (u : TTm (text X A) B)
    : Type
    := merely {c0 : RTm & PIn c c0 * PIn u (rm_unlam c0)}.

  Lemma tunlam_unique {X : TCtx} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tpi A B))
    (u u' : TTm (text X A) B)
    : IsTUnlam c u -> IsTUnlam c u' -> u = u'.
  Proof.
    unfold IsTUnlam. intros i i'. strip_truncations.
    destruct i as [c0 [mc mu]], i' as [c1 [mc' mu']].
    exact (pin_unique _ mu mu' (tunlam_rel mc mc')).
  Qed.

  Lemma tunlam_exists {X : TCtx} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tpi A B))
    : merely {u : TTm (text X A) B & IsTUnlam c u}.
  Proof.
    pose proof (pin_exists _ c) as wc. strip_truncations. destruct wc as [c0 mc].
    exact (tr (pcl (rm_unlam c0) (tunlam_rel mc mc); tr (c0; (mc, pin_pcl _ _)))).
  Qed.

  (** [λ⁻¹(c)]. *)
  Definition tunlam {X : TCtx} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tpi A B))
    : TTm (text X A) B
    := (iota (IsTUnlam c) _ (tunlam_exists c, tunlam_unique c)).1.

  Lemma pin_tunlam {X : TCtx} {A : TTy X} {B : TTy (text X A)} {c : TTm X (tpi A B)} {c0 : RTm}
    (mc : PIn c c0)
    : PIn (tunlam c) (rm_unlam c0).
  Proof.
    pose proof (iota (IsTUnlam c) _ (tunlam_exists c, tunlam_unique c)).2 as i.
    unfold IsTUnlam in i. strip_truncations. destruct i as [c1 [mc' mu]].
    exact (pin_pres _ (tm_rel_sym _ _) (tm_rel_trans _ _) mu (tunlam_rel mc' mc)).
  Qed.

  Example pin_tunlam_lam_q
    : PIn (tunlam (tlam (tq tctx_one term_cwf_base))) (rm_unlam (rm_lam (rm_q rt_base)))
    := pin_tunlam pin_tlam_q.

  (** * 2. The Π-structure *)

  Lemma tlam_isequiv {X : TCtx} (A : TTy X) (B : TTy (text X A))
    : IsEquiv (@tlam X A B).
  Proof.
    snapply (isequiv_adjointify _ tunlam).
    - intro c. pose proof (pin_exists _ c) as wc. pose proof (tty_rep A) as w.
      pose proof (pin_exists _ B) as wB. strip_truncations.
      destruct wc as [c0 mc], w as [Γ [A0 [[m mA] _]]], wB as [B0 mB].
      pose proof (tm_wf_at mc m (pin_tpi mA mB)) as h. strip_truncations.
      exact (ttm_path (pin_tlam (pin_tunlam mc)) mc m (pin_tpi mA mB) (me_pi_eta h)).
    - intro b. pose proof (pin_exists _ b) as wb. pose proof (tty_rep A) as w.
      pose proof (pin_exists _ B) as wB. strip_truncations.
      destruct wb as [b0 mb], w as [Γ [A0 [[m mA] _]]], wB as [B0 mB].
      pose proof (tm_wf_at mb (cin_text m mA) mB) as h. strip_truncations.
      exact (ttm_path (pin_tunlam (pin_tlam mb)) mb (cin_text m mA) mB (me_pi_beta h)).
  Defined. (* data: the inverse is [tunlam] *)

  (** [λ(b)[s] = λ(b[s⁺])], along [Π(A, B)[s] = Π(A[s], B[s⁺])]. *)
  Lemma tlam_sub {X Y : TCtx} (s : TSub Y X) {A : TTy X} {B : TTy (text X A)}
    (b : TTm (text X A) B)
    : transport (TTm Y) (tpi_sub s A B) (ttm_sub s (tlam b))
      = tlam (ttm_sub (cwf_weaken term_cwf s A) b).
  Proof.
    pose proof (tsub_rep s) as w. pose proof (pin_exists _ A) as wA.
    pose proof (pin_exists _ B) as wB. pose proof (pin_exists _ b) as wb. strip_truncations.
    destruct w as [Δ [Γ [γ [[[n m] ms] g]]]], wA as [A0 mA], wB as [B0 mB], wb as [b0 mb].
    pose proof (tty_rel mA mA m) as e. pose proof (tm_wf_at mb (cin_text m mA) mB) as h.
    strip_truncations.
    exact (ttm_path (pin_ttm_transport _ (pin_ttm_sub ms (pin_tlam mb)))
             (pin_tlam (pin_ttm_sub (pin_tweaken ms mA) mb)) n
             (transport (fun E => PIn E _) (tpi_sub s A B) (pin_tty_sub (pin_tpi mA mB) ms))
             (me_lam_sub e h g)).
  Qed.

  (** The Π-structure on [T]. *)
  Definition term_pi_str : PiStr term_cwf
    := @Build_PiStr _ _ term_cwf (fun X A B => tpi A B) (fun X A B => tlam)
         (fun X A B => tlam_isequiv A B) (fun X Y s A B => tpi_sub s A B)
         (fun X Y s A B b => tlam_sub s b).

  Example term_pi_str_lam {X : TCtx} {A : TTy X} {B : TTy (text X A)} (b : TTm (text X A) B)
    : pi_lam term_pi_str b = tlam b
    := idpath.

  Example term_pi_str_unlam {X : TCtx} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tpi A B))
    : pi_unlam term_cwf term_pi_str c = tunlam c
    := idpath.

End Lam.
