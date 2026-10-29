(** Σ-types on the term model, the type former and pairing. The
    instantiation [⟨id, a⟩] of [CwFWeaken] has the class of the raw
    [⟨id_Γ, a₀⟩] as a member. The classes of [Σ(A₀, B₀)] and of
    [⟨a₀, b₀⟩_{B₀}], for members [A₀] of [A], [B₀] of [B], [a₀] of [a] and
    [b₀] of [b], are chosen as the unique classes with such members,
    and [Σ(A, B)[γ] = Σ(A[γ], B[γ⁺])] makes the type stable under
    substitution. [CwFTermProj] gives the projections and the
    Σ-structure.

    Everything here holds at either value of the flag [u] of
    [CwFCalculus], in a section over [u]: at [false] the calculus
    without a universe, at [true] the calculus with one. Where [u] is
    implicit, a class of contexts fixes it.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 26 (page 36) on the cwf [T] of Theorem 6
    (page 34), for the Σ rules of [CwFCalculus]; Theorem 10 (page 43)
    states that [T] with these rules carries the structure, and the
    paper gives no proof here.

    Contents:
    1. Instantiation
    2. The type [Σ(A, B)]
    3. Pairing

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, CwFSigma, CwFCalculus,
    CwFCalculusBoundary, CwFTermClasses, CwFTermCategory, CwFTermTypes,
    CwFTermTerms, CwFTermModel, CwFTermPi; Hierarchy UniqueChoice; HoTT
    Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import UniqueChoice.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFSigma CwFCalculus CwFCalculusBoundary
  CwFTermClasses CwFTermCategory CwFTermTypes CwFTermTerms CwFTermModel CwFTermPi.

Section SigmaType.

  Context {u : Bool} `{Univalence}.

  (** * 1. Instantiation *)

  (** [⟨id, a⟩] has the member [⟨id_Γ, a₀⟩], for members [Γ] of [X],
      [A₀] of [A] and [a₀] of [a]. *)
  Lemma pin_tinst {X : TCtxU u} {A : TTy X} {a : TTm X A} {Γ : RCtx} {A0 : RTy} {a0 : RTm}
    (m : CIn X Γ) (mA : PIn A A0) (ma : PIn a a0)
    : PIn (cwf_inst (term_cwf_u u) a) (rs_inst Γ a0 A0).
  Proof. exact (pin_tpair (pin_tsub_id m) (pin_ttm_transport _ ma) mA). Qed.

  (** * 2. The type [Σ(A, B)] *)

  Lemma tsig_rel {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} {A0 A1 B0 B1 : RTy}
    (mA : PIn A A0) (mA' : PIn A A1) (mB : PIn B B0) (mB' : PIn B B1)
    : merely (TyRel X (rt_sig A0 B0) (rt_sig A1 B1)).
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    pose proof (tty_rel mA mA' m) as e. pose proof (tty_rel mB mB' (cin_text m mA)) as f.
    strip_truncations. exact (tr (tr (Γ; (m, te_sig e f)))).
  Qed.

  (** The class of [Σ(A₀, B₀)], for members [A₀] of [A] and [B₀] of [B]. *)
  Definition IsTSig {X : TCtxU u} (A : TTy X) (B : TTy (text X A)) (E : TTy X) : Type
    := merely {A0 : RTy & {B0 : RTy & PIn A A0 * PIn B B0 * PIn E (rt_sig A0 B0)}}.

  Lemma tsig_unique {X : TCtxU u} (A : TTy X) (B : TTy (text X A)) (E E' : TTy X)
    : IsTSig A B E -> IsTSig A B E' -> E = E'.
  Proof.
    unfold IsTSig. intros i i'. strip_truncations.
    destruct i as [A0 [B0 [[mA mB] mE]]], i' as [A1 [B1 [[mA' mB'] mE']]].
    exact (pin_unique _ mE mE' (tsig_rel mA mA' mB mB')).
  Qed.

  Lemma tsig_exists {X : TCtxU u} (A : TTy X) (B : TTy (text X A))
    : merely {E : TTy X & IsTSig A B E}.
  Proof.
    pose proof (pin_exists _ A) as wA. pose proof (pin_exists _ B) as wB. strip_truncations.
    destruct wA as [A0 mA], wB as [B0 mB].
    exact (tr (pcl (rt_sig A0 B0) (tsig_rel mA mA mB mB); tr (A0; (B0; ((mA, mB), pin_pcl _ _))))).
  Qed.

  (** [Σ(A, B)]. *)
  Definition tsig {X : TCtxU u} (A : TTy X) (B : TTy (text X A)) : TTy X
    := (iota (IsTSig A B) _ (tsig_exists A B, tsig_unique A B)).1.

  Lemma pin_tsig {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} {A0 B0 : RTy} (mA : PIn A A0)
    (mB : PIn B B0)
    : PIn (tsig A B) (rt_sig A0 B0).
  Proof.
    pose proof (iota (IsTSig A B) _ (tsig_exists A B, tsig_unique A B)).2 as i.
    unfold IsTSig in i. strip_truncations. destruct i as [A1 [B1 [[mA' mB'] mE]]].
    exact (pin_pres _ (ty_rel_sym X) (ty_rel_trans X) mE (tsig_rel mA' mA mB' mB)).
  Qed.

  Example pin_tsig_base
    : PIn (tsig (term_cwf_base_u u) (tty_sub (term_cwf_base_u u) (tp (tctx_one_u u) (term_cwf_base_u u))))
        (rt_sig rt_base (rt_sub rt_base (rs_p rt_base)))
    := pin_tsig (pin_pcl _ _) (pin_tty_sub (pin_pcl _ _) (pin_tp cin_one (pin_pcl _ _))).

  (** [Σ(A, B)[s] = Σ(A[s], B[s⁺])]. *)
  Lemma tsig_sub {X Y : TCtxU u} (s : TSub Y X) (A : TTy X) (B : TTy (text X A))
    : tty_sub (tsig A B) s = tsig (tty_sub A s) (tty_sub B (cwf_weaken (term_cwf_u u) s A)).
  Proof.
    pose proof (tsub_rep s) as w. pose proof (pin_exists _ A) as wA.
    pose proof (pin_exists _ B) as wB. strip_truncations.
    destruct w as [Δ [Γ [γ [[[n m] ms] g]]]], wA as [A0 mA], wB as [B0 mB].
    pose proof (tty_rel mB mB (cin_text m mA)) as f. strip_truncations.
    exact (tty_path (pin_tty_sub (pin_tsig mA mB) ms)
             (pin_tsig (pin_tty_sub mA ms) (pin_tty_sub mB (pin_tweaken ms mA))) n
             (te_sig_sub f g)).
  Qed.

  (** * 3. Pairing *)

  Lemma tsig_pair_rel {X : TCtxU u} {A : TTy X} {B : TTy (text X A)}
    {x : sig_tm_pairs (term_cwf_u u) A B} {B0 B1 : RTy} {a0 a1 b0 b1 : RTm} (mB : PIn B B0)
    (mB' : PIn B B1) (ma : PIn x.1 a0) (ma' : PIn x.1 a1) (mb : PIn x.2 b0) (mb' : PIn x.2 b1)
    : merely (TmRel X (tsig A B) (rm_pair B0 a0 b0) (rm_pair B1 a1 b1)).
  Proof.
    pose proof (tty_rep A) as w. strip_truncations.
    destruct w as [Γ [A0 [[m mA] _]]].
    pose proof (tty_rel mB mB' (cin_text m mA)) as f.
    pose proof (tm_rel_at m mA (pin_rel _ (tm_rel_sym _ _) (tm_rel_trans _ _) ma ma')) as e.
    pose proof (tm_rel_at m (pin_tty_sub mB (pin_tinst m mA ma))
                  (pin_rel _ (tm_rel_sym _ _) (tm_rel_trans _ _) mb mb')) as h.
    strip_truncations. exact (tr (tm_rel_in m (pin_tsig mA mB) (me_pair f e h))).
  Qed.

  (** The class of [⟨a₀, b₀⟩_{B₀}], for members [B₀] of [B], [a₀] of [a] and [b₀]
      of [b]. *)
  Definition IsTSigPair {X : TCtxU u} {A : TTy X} {B : TTy (text X A)}
    (x : sig_tm_pairs (term_cwf_u u) A B) (v : TTm X (tsig A B))
    : Type
    := merely {B0 : RTy & {a0 : RTm & {b0 : RTm &
         PIn B B0 * PIn x.1 a0 * PIn x.2 b0 * PIn v (rm_pair B0 a0 b0)}}}.

  Lemma tsig_pair_unique {X : TCtxU u} {A : TTy X} {B : TTy (text X A)}
    (x : sig_tm_pairs (term_cwf_u u) A B) (v v' : TTm X (tsig A B))
    : IsTSigPair x v -> IsTSigPair x v' -> v = v'.
  Proof.
    unfold IsTSigPair. intros i i'. strip_truncations.
    destruct i as [B0 [a0 [b0 [[[mB ma] mb] mu]]]], i' as [B1 [a1 [b1 [[[mB' ma'] mb'] mu']]]].
    exact (pin_unique _ mu mu' (tsig_pair_rel mB mB' ma ma' mb mb')).
  Qed.

  Lemma tsig_pair_exists {X : TCtxU u} {A : TTy X} {B : TTy (text X A)}
    (x : sig_tm_pairs (term_cwf_u u) A B)
    : merely {v : TTm X (tsig A B) & IsTSigPair x v}.
  Proof.
    pose proof (pin_exists _ B) as wB. pose proof (pin_exists _ x.1) as wa.
    pose proof (pin_exists _ x.2) as wb.
    strip_truncations. destruct wB as [B0 mB], wa as [a0 ma], wb as [b0 mb].
    exact (tr (pcl (rm_pair B0 a0 b0) (tsig_pair_rel mB mB ma ma mb mb);
               tr (B0; (a0; (b0; (((mB, ma), mb), pin_pcl _ _)))))).
  Qed.

  (** [⟨a, b⟩]. *)
  Definition tsig_pair {X : TCtxU u} {A : TTy X} {B : TTy (text X A)}
    (x : sig_tm_pairs (term_cwf_u u) A B)
    : TTm X (tsig A B)
    := (iota (IsTSigPair x) _ (tsig_pair_exists x, tsig_pair_unique x)).1.

  Lemma pin_tsig_pair {X : TCtxU u} {A : TTy X} {B : TTy (text X A)}
    {x : sig_tm_pairs (term_cwf_u u) A B} {B0 : RTy} {a0 b0 : RTm} (mB : PIn B B0) (ma : PIn x.1 a0)
    (mb : PIn x.2 b0)
    : PIn (tsig_pair x) (rm_pair B0 a0 b0).
  Proof.
    pose proof (iota (IsTSigPair x) _ (tsig_pair_exists x, tsig_pair_unique x)).2 as i.
    unfold IsTSigPair in i. strip_truncations. destruct i as [B1 [a1 [b1 [[[mB' ma'] mb'] mu]]]].
    exact (pin_pres _ (tm_rel_sym _ _) (tm_rel_trans _ _) mu
             (tsig_pair_rel mB' mB ma' ma mb' mb)).
  Qed.

  Example pin_tsig_pair_mk {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} {a : TTm X A}
    {b : TTm X (tty_sub B (cwf_inst (term_cwf_u u) a))} {B0 : RTy} {a0 b0 : RTm} (mB : PIn B B0)
    (ma : PIn a a0) (mb : PIn b b0)
    : PIn (tsig_pair ((a; b) : sig_tm_pairs (term_cwf_u u) A B)) (rm_pair B0 a0 b0)
    := pin_tsig_pair (x := (a; b)) mB ma mb.

End SigmaType.
