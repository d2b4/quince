(** Π-types on the term model, abstraction and the Π-structure. The
    classes of [λ_{A₀}(b₀)] and [λ⁻¹_{B₀}(c₀)], for members [A₀], [B₀],
    [b₀] and [c₀] of [A], [B], [b] and [c], are chosen as the unique classes with such members. The
    rules [λ⁻¹(λ(b)) = b] and [λ(λ⁻¹(c)) = c] make [λ] a bijection, and
    [λ_A(b)[γ] = λ_{A[γ]}(b[γ⁺])] its stability under substitution along
    [CwFTermPi]'s [Π(A, B)[γ] = Π(A[γ], B[γ⁺])]: a Π-structure.

    Everything here holds at either value of the flag [u] of
    [CwFCalculus], in a section over [u]: at [false] the calculus
    without a universe, at [true] the calculus with one. Where [u] is
    implicit, a class of contexts fixes it. [term_pi_str_u] takes [u]
    explicitly, since no argument fixes it; [term_pi_str] is its
    instance at [false], as a notation.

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

  Context {u : Bool} `{Univalence}.

  (** * 1. Abstraction and its inverse *)

  Lemma tlam_rel {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} {b : TTm (text X A) B}
    {A0 A1 : RTy} {b0 b1 : RTm} (mA : PIn A A0) (mA' : PIn A A1) (mb : PIn b b0)
    (mb' : PIn b b1)
    : merely (TmRel X (tpi A B) (rm_lam A0 b0) (rm_lam A1 b1)).
  Proof.
    pose proof (tty_rep A) as w. pose proof (pin_exists _ B) as wB. strip_truncations.
    destruct w as [Γ [A2 [[m _] _]]], wB as [B0 mB].
    pose proof (tty_rel mA mA' m) as e.
    pose proof (tm_rel_at (cin_text m mA) mB (pin_rel _ (tm_rel_sym _ B) (tm_rel_trans _ B) mb mb'))
      as f.
    strip_truncations. exact (tr (tm_rel_in m (pin_tpi mA mB) (me_lam e f))).
  Qed.

  (** The class of [λ_{A₀}(b₀)], for members [A₀] of [A] and [b₀] of [b]. *)
  Definition IsTLam {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (b : TTm (text X A) B)
    (v : TTm X (tpi A B))
    : Type
    := merely {A0 : RTy & {b0 : RTm & PIn A A0 * PIn b b0 * PIn v (rm_lam A0 b0)}}.

  Lemma tlam_unique {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (b : TTm (text X A) B)
    (v v' : TTm X (tpi A B))
    : IsTLam b v -> IsTLam b v' -> v = v'.
  Proof.
    unfold IsTLam. intros i i'. strip_truncations.
    destruct i as [A0 [b0 [[mA mb] mu]]], i' as [A1 [b1 [[mA' mb'] mu']]].
    exact (pin_unique _ mu mu' (tlam_rel mA mA' mb mb')).
  Qed.

  Lemma tlam_exists {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (b : TTm (text X A) B)
    : merely {v : TTm X (tpi A B) & IsTLam b v}.
  Proof.
    pose proof (pin_exists _ A) as wA. pose proof (pin_exists _ b) as wb. strip_truncations.
    destruct wA as [A0 mA], wb as [b0 mb].
    exact (tr (pcl (rm_lam A0 b0) (tlam_rel mA mA mb mb); tr (A0; (b0; ((mA, mb), pin_pcl _ _))))).
  Qed.

  (** [λ(b)]. *)
  Definition tlam {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (b : TTm (text X A) B)
    : TTm X (tpi A B)
    := (iota (IsTLam b) _ (tlam_exists b, tlam_unique b)).1.

  Lemma pin_tlam {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} {b : TTm (text X A) B}
    {A0 : RTy} {b0 : RTm} (mA : PIn A A0) (mb : PIn b b0)
    : PIn (tlam b) (rm_lam A0 b0).
  Proof.
    pose proof (iota (IsTLam b) _ (tlam_exists b, tlam_unique b)).2 as i.
    unfold IsTLam in i. strip_truncations. destruct i as [A1 [b1 [[mA' mb'] mu]]].
    exact (pin_pres _ (tm_rel_sym X _) (tm_rel_trans X _) mu (tlam_rel mA' mA mb' mb)).
  Qed.

  Example pin_tlam_q
    : PIn (tlam (tq (tctx_one_u u) (term_cwf_base_u u))) (rm_lam rt_base (rm_q rt_base))
    := pin_tlam (pin_pcl _ _) (pin_tq cin_one (pin_pcl _ _)).

  Lemma tunlam_rel {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} {c : TTm X (tpi A B)}
    {B0 B1 : RTy} {c0 c1 : RTm} (mB : PIn B B0) (mB' : PIn B B1) (mc : PIn c c0)
    (mc' : PIn c c1)
    : merely (TmRel (text X A) B (rm_unlam B0 c0) (rm_unlam B1 c1)).
  Proof.
    pose proof (tty_rep A) as w. strip_truncations.
    destruct w as [Γ [A0 [[m mA] _]]].
    pose proof (tty_rel mB mB' (cin_text m mA)) as e.
    pose proof (tm_rel_at m (pin_tpi mA mB)
                  (pin_rel _ (tm_rel_sym _ _) (tm_rel_trans _ _) mc mc')) as f.
    strip_truncations. exact (tr (tm_rel_in (cin_text m mA) mB (me_unlam e f))).
  Qed.

  (** The class of [λ⁻¹_{B₀}(c₀)], for members [B₀] of [B] and [c₀] of [c]. *)
  Definition IsTUnlam {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tpi A B))
    (v : TTm (text X A) B)
    : Type
    := merely {B0 : RTy & {c0 : RTm & PIn B B0 * PIn c c0 * PIn v (rm_unlam B0 c0)}}.

  Lemma tunlam_unique {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tpi A B))
    (v v' : TTm (text X A) B)
    : IsTUnlam c v -> IsTUnlam c v' -> v = v'.
  Proof.
    unfold IsTUnlam. intros i i'. strip_truncations.
    destruct i as [B0 [c0 [[mB mc] mu]]], i' as [B1 [c1 [[mB' mc'] mu']]].
    exact (pin_unique _ mu mu' (tunlam_rel mB mB' mc mc')).
  Qed.

  Lemma tunlam_exists {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tpi A B))
    : merely {v : TTm (text X A) B & IsTUnlam c v}.
  Proof.
    pose proof (pin_exists _ B) as wB. pose proof (pin_exists _ c) as wc. strip_truncations.
    destruct wB as [B0 mB], wc as [c0 mc].
    exact (tr (pcl (rm_unlam B0 c0) (tunlam_rel mB mB mc mc);
               tr (B0; (c0; ((mB, mc), pin_pcl _ _))))).
  Qed.

  (** [λ⁻¹(c)]. *)
  Definition tunlam {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tpi A B))
    : TTm (text X A) B
    := (iota (IsTUnlam c) _ (tunlam_exists c, tunlam_unique c)).1.

  Lemma pin_tunlam {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} {c : TTm X (tpi A B)}
    {B0 : RTy} {c0 : RTm} (mB : PIn B B0) (mc : PIn c c0)
    : PIn (tunlam c) (rm_unlam B0 c0).
  Proof.
    pose proof (iota (IsTUnlam c) _ (tunlam_exists c, tunlam_unique c)).2 as i.
    unfold IsTUnlam in i. strip_truncations. destruct i as [B1 [c1 [[mB' mc'] mu]]].
    exact (pin_pres _ (tm_rel_sym _ _) (tm_rel_trans _ _) mu (tunlam_rel mB' mB mc' mc)).
  Qed.

  Example pin_tunlam_lam_q
    : PIn (tunlam (tlam (tq (tctx_one_u u) (term_cwf_base_u u))))
        (rm_unlam (rt_sub rt_base (rs_p rt_base)) (rm_lam rt_base (rm_q rt_base)))
    := pin_tunlam (pin_tty_sub (pin_pcl _ _) (pin_tp cin_one (pin_pcl _ _))) pin_tlam_q.

  (** * 2. The Π-structure *)

  Lemma tlam_isequiv {X : TCtxU u} (A : TTy X) (B : TTy (text X A))
    : IsEquiv (@tlam X A B).
  Proof.
    snapply (isequiv_adjointify _ tunlam).
    - intro c. pose proof (pin_exists _ c) as wc. pose proof (tty_rep A) as w.
      pose proof (pin_exists _ B) as wB. strip_truncations.
      destruct wc as [c0 mc], w as [Γ [A0 [[m mA] _]]], wB as [B0 mB].
      pose proof (tm_wf_at mc m (pin_tpi mA mB)) as h. strip_truncations.
      exact (ttm_path (pin_tlam mA (pin_tunlam mB mc)) mc m (pin_tpi mA mB) (me_pi_eta h)).
    - intro b. pose proof (pin_exists _ b) as wb. pose proof (tty_rep A) as w.
      pose proof (pin_exists _ B) as wB. strip_truncations.
      destruct wb as [b0 mb], w as [Γ [A0 [[m mA] _]]], wB as [B0 mB].
      pose proof (tm_wf_at mb (cin_text m mA) mB) as h. strip_truncations.
      exact (ttm_path (pin_tunlam mB (pin_tlam mA mb)) mb (cin_text m mA) mB (me_pi_beta h)).
  Defined. (* data: the inverse is [tunlam] *)

  (** [λ(b)[s] = λ(b[s⁺])], along [Π(A, B)[s] = Π(A[s], B[s⁺])]. *)
  Lemma tlam_sub {X Y : TCtxU u} (s : TSub Y X) {A : TTy X} {B : TTy (text X A)}
    (b : TTm (text X A) B)
    : transport (TTm Y) (tpi_sub s A B) (ttm_sub s (tlam b))
      = tlam (ttm_sub (cwf_weaken (term_cwf_u u) s A) b).
  Proof.
    pose proof (tsub_rep s) as w. pose proof (pin_exists _ A) as wA.
    pose proof (pin_exists _ B) as wB. pose proof (pin_exists _ b) as wb. strip_truncations.
    destruct w as [Δ [Γ [γ [[[n m] ms] g]]]], wA as [A0 mA], wB as [B0 mB], wb as [b0 mb].
    pose proof (tty_rel mA mA m) as e. pose proof (tm_wf_at mb (cin_text m mA) mB) as h.
    strip_truncations.
    exact (ttm_path (pin_ttm_transport _ (pin_ttm_sub ms (pin_tlam mA mb)))
             (pin_tlam (pin_tty_sub mA ms) (pin_ttm_sub (pin_tweaken ms mA) mb)) n
             (transport (fun E => PIn E _) (tpi_sub s A B) (pin_tty_sub (pin_tpi mA mB) ms))
             (me_lam_sub e h g)).
  Qed.

  (** The Π-structure on [T]. *)
  Definition term_pi_str_u : PiStr (term_cwf_u u)
    := @Build_PiStr _ _ (term_cwf_u u) (fun X A B => tpi A B) (fun X A B => tlam)
         (fun X A B => tlam_isequiv A B) (fun X Y s A B => tpi_sub s A B)
         (fun X Y s A B b => tlam_sub s b).

  Example term_pi_str_lam {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (b : TTm (text X A) B)
    : pi_lam term_pi_str_u b = tlam b
    := idpath.

  Example term_pi_str_unlam {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tpi A B))
    : pi_unlam (term_cwf_u u) term_pi_str_u c = tunlam c
    := idpath.

End Lam.

Arguments term_pi_str_u u {_}.
Notation term_pi_str := (term_pi_str_u false).

Example term_pi_str_unlam_true `{Univalence} {X : TCtxU true} {A : TTy X} {B : TTy (text X A)}
  (c : TTm X (tpi A B))
  : pi_unlam (term_cwf_u true) (term_pi_str_u true) c = tunlam c
  := idpath.
