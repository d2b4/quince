(** Σ-types on the term model, the projections and the Σ-structure.
    The classes of [fst_{A₀,B₀} c₀] and [snd_{A₀,B₀} c₀], for members
    [A₀], [B₀] and [c₀] of [A], [B] and [c], are chosen as the unique classes with such members. The rules
    [fst ⟨a, b⟩ = a], [snd ⟨a, b⟩ = b] and [⟨fst c, snd c⟩ = c] make
    [CwFTermSigma]'s pairing a bijection, and [⟨a, b⟩[γ] = ⟨a[γ], b[γ]⟩]
    its stability under substitution along
    [Σ(A, B)[γ] = Σ(A[γ], B[γ⁺])]: a Σ-structure.

    Everything here holds at either value of the flag [u] of
    [CwFCalculus], in a section over [u]: at [false] the calculus
    without a universe, at [true] the calculus with one. Where [u] is
    implicit, a class of contexts fixes it. [term_sigma_str_u] takes [u]
    explicitly, since no argument fixes it; [term_sigma_str] is its
    instance at [false], as a notation.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 26 (page 36) on the cwf [T] of Theorem 6
    (page 34), for the Σ rules of [CwFCalculus]; Theorem 10 (page 43)
    states that [T] with these rules carries the structure, and the
    paper gives no proof here.

    Contents:
    1. The projections
    2. The Σ-structure

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, CwFSigma, CwFCalculus,
    CwFCalculusBoundary, CwFTermClasses, CwFTermCategory, CwFTermTypes,
    CwFTermTerms, CwFTermModel, CwFTermPi, CwFTermSigma; Hierarchy UniqueChoice;
    HoTT Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import UniqueChoice.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFSigma CwFCalculus CwFCalculusBoundary
  CwFTermClasses CwFTermCategory CwFTermTypes CwFTermTerms CwFTermModel CwFTermPi CwFTermSigma.

Section Proj.

  Context {u : Bool} `{Univalence}.

  (** * 1. The projections *)

  Lemma tsig_fst_rel {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} {c : TTm X (tsig A B)}
    {A0 A1 B0 B1 : RTy} {c0 c1 : RTm} (mA : PIn A A0) (mA' : PIn A A1) (mB : PIn B B0)
    (mB' : PIn B B1) (mc : PIn c c0) (mc' : PIn c c1)
    : merely (TmRel X A (rm_fst A0 B0 c0) (rm_fst A1 B1 c1)).
  Proof.
    pose proof (tty_rep A) as w. strip_truncations. destruct w as [Γ [A2 [[m _] _]]].
    pose proof (tty_rel mA mA' m) as e. pose proof (tty_rel mB mB' (cin_text m mA)) as f.
    pose proof (tm_rel_at m (pin_tsig mA mB)
                  (pin_rel _ (tm_rel_sym _ _) (tm_rel_trans _ _) mc mc')) as h.
    strip_truncations. exact (tr (tm_rel_in m mA (me_fst e f h))).
  Qed.

  (** The class of [fst_{A₀,B₀} c₀], for members [A₀] of [A], [B₀] of [B] and
      [c₀] of [c]. *)
  Definition IsTSigFst {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tsig A B))
    (v : TTm X A)
    : Type
    := merely {A0 : RTy & {B0 : RTy & {c0 : RTm &
         PIn A A0 * PIn B B0 * PIn c c0 * PIn v (rm_fst A0 B0 c0)}}}.

  Lemma tsig_fst_unique {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tsig A B))
    (v v' : TTm X A)
    : IsTSigFst c v -> IsTSigFst c v' -> v = v'.
  Proof.
    unfold IsTSigFst. intros i i'. strip_truncations.
    destruct i as [A0 [B0 [c0 [[[mA mB] mc] mu]]]],
      i' as [A1 [B1 [c1 [[[mA' mB'] mc'] mu']]]].
    exact (pin_unique _ mu mu' (tsig_fst_rel mA mA' mB mB' mc mc')).
  Qed.

  Lemma tsig_fst_exists {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tsig A B))
    : merely {v : TTm X A & IsTSigFst c v}.
  Proof.
    pose proof (pin_exists _ A) as wA. pose proof (pin_exists _ B) as wB.
    pose proof (pin_exists _ c) as wc. strip_truncations.
    destruct wA as [A0 mA], wB as [B0 mB], wc as [c0 mc].
    exact (tr (pcl (rm_fst A0 B0 c0) (tsig_fst_rel mA mA mB mB mc mc);
               tr (A0; (B0; (c0; (((mA, mB), mc), pin_pcl _ _)))))).
  Qed.

  (** [fst c]. *)
  Definition tsig_fst {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tsig A B))
    : TTm X A
    := (iota (IsTSigFst c) _ (tsig_fst_exists c, tsig_fst_unique c)).1.

  Lemma pin_tsig_fst {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} {c : TTm X (tsig A B)}
    {A0 B0 : RTy} {c0 : RTm} (mA : PIn A A0) (mB : PIn B B0) (mc : PIn c c0)
    : PIn (tsig_fst c) (rm_fst A0 B0 c0).
  Proof.
    pose proof (iota (IsTSigFst c) _ (tsig_fst_exists c, tsig_fst_unique c)).2 as i.
    unfold IsTSigFst in i. strip_truncations.
    destruct i as [A1 [B1 [c1 [[[mA' mB'] mc'] mu]]]].
    exact (pin_pres _ (tm_rel_sym _ _) (tm_rel_trans _ _) mu
             (tsig_fst_rel mA' mA mB' mB mc' mc)).
  Qed.

  Example pin_tsig_fst_pair {X : TCtxU u} {A : TTy X} {B : TTy (text X A)}
    {x : sig_tm_pairs (term_cwf_u u) A B} {A0 B0 : RTy} {a0 b0 : RTm} (mA : PIn A A0)
    (mB : PIn B B0) (ma : PIn x.1 a0) (mb : PIn x.2 b0)
    : PIn (tsig_fst (tsig_pair x)) (rm_fst A0 B0 (rm_pair B0 a0 b0))
    := pin_tsig_fst mA mB (pin_tsig_pair mB ma mb).

  Lemma tsig_snd_rel {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} {c : TTm X (tsig A B)}
    {A0 A1 B0 B1 : RTy} {c0 c1 : RTm} (mA : PIn A A0) (mA' : PIn A A1) (mB : PIn B B0)
    (mB' : PIn B B1) (mc : PIn c c0) (mc' : PIn c c1)
    : merely (TmRel X (tty_sub B (cwf_inst (term_cwf_u u) (tsig_fst c)))
                (rm_snd A0 B0 c0) (rm_snd A1 B1 c1)).
  Proof.
    pose proof (tty_rep A) as w. strip_truncations. destruct w as [Γ [A2 [[m _] _]]].
    pose proof (tty_rel mA mA' m) as e. pose proof (tty_rel mB mB' (cin_text m mA)) as f.
    pose proof (tm_rel_at m (pin_tsig mA mB)
                  (pin_rel _ (tm_rel_sym _ _) (tm_rel_trans _ _) mc mc')) as h.
    strip_truncations.
    exact (tr (tm_rel_in m (pin_tty_sub mB (pin_tinst m mA (pin_tsig_fst mA mB mc)))
                 (me_snd e f h))).
  Qed.

  (** The class of [snd_{A₀,B₀} c₀], for members [A₀] of [A], [B₀] of [B] and
      [c₀] of [c]. *)
  Definition IsTSigSnd {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tsig A B))
    (v : TTm X (tty_sub B (cwf_inst (term_cwf_u u) (tsig_fst c))))
    : Type
    := merely {A0 : RTy & {B0 : RTy & {c0 : RTm &
         PIn A A0 * PIn B B0 * PIn c c0 * PIn v (rm_snd A0 B0 c0)}}}.

  Lemma tsig_snd_unique {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tsig A B))
    (v v' : TTm X (tty_sub B (cwf_inst (term_cwf_u u) (tsig_fst c))))
    : IsTSigSnd c v -> IsTSigSnd c v' -> v = v'.
  Proof.
    unfold IsTSigSnd. intros i i'. strip_truncations.
    destruct i as [A0 [B0 [c0 [[[mA mB] mc] mu]]]],
      i' as [A1 [B1 [c1 [[[mA' mB'] mc'] mu']]]].
    exact (pin_unique _ mu mu' (tsig_snd_rel mA mA' mB mB' mc mc')).
  Qed.

  Lemma tsig_snd_exists {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tsig A B))
    : merely {v : TTm X (tty_sub B (cwf_inst (term_cwf_u u) (tsig_fst c))) & IsTSigSnd c v}.
  Proof.
    pose proof (pin_exists _ A) as wA. pose proof (pin_exists _ B) as wB.
    pose proof (pin_exists _ c) as wc. strip_truncations.
    destruct wA as [A0 mA], wB as [B0 mB], wc as [c0 mc].
    exact (tr (pcl (rm_snd A0 B0 c0) (tsig_snd_rel mA mA mB mB mc mc);
               tr (A0; (B0; (c0; (((mA, mB), mc), pin_pcl _ _)))))).
  Qed.

  (** [snd c], a term of [B[⟨id, fst c⟩]]. *)
  Definition tsig_snd {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tsig A B))
    : TTm X (tty_sub B (cwf_inst (term_cwf_u u) (tsig_fst c)))
    := (iota (IsTSigSnd c) _ (tsig_snd_exists c, tsig_snd_unique c)).1.

  Lemma pin_tsig_snd {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} {c : TTm X (tsig A B)}
    {A0 B0 : RTy} {c0 : RTm} (mA : PIn A A0) (mB : PIn B B0) (mc : PIn c c0)
    : PIn (tsig_snd c) (rm_snd A0 B0 c0).
  Proof.
    pose proof (iota (IsTSigSnd c) _ (tsig_snd_exists c, tsig_snd_unique c)).2 as i.
    unfold IsTSigSnd in i. strip_truncations.
    destruct i as [A1 [B1 [c1 [[[mA' mB'] mc'] mu]]]].
    exact (pin_pres _ (tm_rel_sym _ _) (tm_rel_trans _ _) mu
             (tsig_snd_rel mA' mA mB' mB mc' mc)).
  Qed.

  Example pin_tsig_snd_pair {X : TCtxU u} {A : TTy X} {B : TTy (text X A)}
    {x : sig_tm_pairs (term_cwf_u u) A B} {A0 B0 : RTy} {a0 b0 : RTm} (mA : PIn A A0)
    (mB : PIn B B0) (ma : PIn x.1 a0) (mb : PIn x.2 b0)
    : PIn (tsig_snd (tsig_pair x)) (rm_snd A0 B0 (rm_pair B0 a0 b0))
    := pin_tsig_snd mA mB (pin_tsig_pair mB ma mb).

  (** [c ↦ (fst c, snd c)]. *)
  Definition tsig_unpair {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tsig A B))
    : sig_tm_pairs (term_cwf_u u) A B
    := (tsig_fst c; tsig_snd c).

  Example tsig_unpair_fst {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tsig A B))
    : (tsig_unpair c).1 = tsig_fst c
    := idpath.

  (** * 2. The Σ-structure *)

  Lemma tsig_pair_isequiv {X : TCtxU u} (A : TTy X) (B : TTy (text X A))
    : IsEquiv (@tsig_pair _ _ X A B).
  Proof.
    snapply (isequiv_adjointify _ tsig_unpair).
    - intro c. pose proof (pin_exists _ c) as wc. pose proof (tty_rep A) as w.
      pose proof (pin_exists _ B) as wB. strip_truncations.
      destruct wc as [c0 mc], w as [Γ [A0 [[m mA] _]]], wB as [B0 mB].
      pose proof (tty_rel mB mB (cin_text m mA)) as f.
      pose proof (tm_wf_at mc m (pin_tsig mA mB)) as h. strip_truncations.
      exact (ttm_path (pin_tsig_pair (x := tsig_unpair c) mB (pin_tsig_fst mA mB mc)
                         (pin_tsig_snd mA mB mc))
               mc m (pin_tsig mA mB) (me_sig_eta f h)).
    - intros [a b]. pose proof (pin_exists _ a) as wa. pose proof (pin_exists _ b) as wb.
      pose proof (tty_rep A) as w. pose proof (pin_exists _ B) as wB. strip_truncations.
      destruct wa as [a0 ma], wb as [b0 mb], w as [Γ [A0 [[m mA] _]]], wB as [B0 mB].
      pose proof (tty_rel mB mB (cin_text m mA)) as f.
      pose proof (tm_wf_at ma m mA) as ha.
      pose proof (tm_wf_at mb m (pin_tty_sub mB (pin_tinst m mA ma))) as hb. strip_truncations.
      pose (p := ttm_path (pin_tsig_fst mA mB (pin_tsig_pair (x := (a; b)) mB ma mb)) ma m mA
                   (me_sig_fst_beta f ha hb)).
      snapply (path_sigma' _ p).
      refine (ttm_path _ mb m (pin_tty_sub mB (pin_tinst m mA ma)) (me_sig_snd_beta f ha hb)).
      exact (transport (fun v => PIn v _) (transport_compose (TTm X) _ p _)^
               (pin_ttm_transport _
                  (pin_tsig_snd mA mB (pin_tsig_pair (x := (a; b)) mB ma mb)))).
  Defined. (* data: the inverse is [tsig_unpair] *)

  (** [⟨a, b⟩[s] = ⟨a[s], b[s]⟩], along [Σ(A, B)[s] = Σ(A[s], B[s⁺])]. *)
  Lemma tsig_pair_sub {X Y : TCtxU u} (s : TSub Y X) {A : TTy X} {B : TTy (text X A)}
    (x : sig_tm_pairs (term_cwf_u u) A B)
    : transport (TTm Y) (tsig_sub s A B) (ttm_sub s (tsig_pair x))
      = tsig_pair (sig_tm_pairs_subst (term_cwf_u u) s x).
  Proof.
    pose proof (tsub_rep s) as w. pose proof (pin_exists _ A) as wA.
    pose proof (pin_exists _ B) as wB. pose proof (pin_exists _ x.1) as wa.
    pose proof (pin_exists _ x.2) as wb. strip_truncations.
    destruct w as [Δ [Γ [γ [[[n m] ms] g]]]], wA as [A0 mA], wB as [B0 mB], wa as [a0 ma],
      wb as [b0 mb].
    pose proof (tty_rel mB mB (cin_text m mA)) as f. pose proof (tm_wf_at ma m mA) as ha.
    pose proof (tm_wf_at mb m (pin_tty_sub mB (pin_tinst m mA ma))) as hb. strip_truncations.
    exact (ttm_path (pin_ttm_transport _ (pin_ttm_sub ms (pin_tsig_pair mB ma mb)))
             (pin_tsig_pair (x := sig_tm_pairs_subst (term_cwf_u u) s x)
                (pin_tty_sub mB (pin_tweaken ms mA)) (pin_ttm_sub ms ma)
                (pin_ttm_transport _ (pin_ttm_sub ms mb))) n
             (transport (fun E => PIn E _) (tsig_sub s A B) (pin_tty_sub (pin_tsig mA mB) ms))
             (me_pair_sub f ha hb g)).
  Qed.

  (** The Σ-structure on [T]. *)
  Definition term_sigma_str_u : SigmaStr (term_cwf_u u)
    := @Build_SigmaStr _ _ (term_cwf_u u) (fun X A B => tsig A B) (fun X A B => tsig_pair)
         (fun X A B => tsig_pair_isequiv A B) (fun X Y s A B => tsig_sub s A B)
         (fun X Y s A B x => tsig_pair_sub s x).

  Example term_sigma_str_pair {X : TCtxU u} {A : TTy X} {B : TTy (text X A)}
    (x : sig_tm_pairs (term_cwf_u u) A B)
    : sig_pair term_sigma_str_u x = tsig_pair x
    := idpath.

  Example term_sigma_str_fst {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tsig A B))
    : sig_fst term_sigma_str_u c = tsig_fst c
    := idpath.

End Proj.

Arguments term_sigma_str_u u {_}.
Notation term_sigma_str := (term_sigma_str_u false).

Example term_sigma_str_fst_true `{Univalence} {X : TCtxU true} {A : TTy X} {B : TTy (text X A)}
  (c : TTm X (tsig A B))
  : sig_fst (term_sigma_str_u true) c = tsig_fst c
  := idpath.
