(** Π-types on the term model, the type former. The weakening [s⁺] of
    [CwFWeaken] has the class of the raw weakening [γ⁺ = ⟨γ ∘ p, q⟩] as
    a member. The class of [Π(A₀, B₀)], for members [A₀] of [A] and [B₀]
    of [B], is chosen as the unique class with such members, and
    [Π(A, B)[γ] = Π(A[γ], B[γ⁺])] makes it stable under substitution.
    [CwFTermLam] gives abstraction and the Π-structure.

    Everything here holds at either value of the flag [u] of
    [CwFCalculus], in a section over [u]: at [false] the calculus
    without a universe, at [true] the calculus with one. Where [u] is
    implicit, a class of contexts fixes it.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 28 (page 40) on the cwf [T] of Theorem 6
    (page 34), for the Π rules of [CwFCalculus]; Theorem 10 (page 43)
    states that [T] with these rules carries the structure, and the
    paper gives no proof here.

    Contents:
    1. Weakening
    2. The type [Π(A, B)]

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, CwFCalculus,
    CwFCalculusBoundary, CwFTermClasses, CwFTermCategory, CwFTermTypes,
    CwFTermTerms, CwFTermModel; Hierarchy UniqueChoice; HoTT Basics,
    Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import UniqueChoice.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFCalculus CwFCalculusBoundary
  CwFTermClasses CwFTermCategory CwFTermTypes CwFTermTerms CwFTermModel.

Section PiType.

  Context {u : Bool} `{Univalence}.

  (** * 1. Weakening *)

  (** [s⁺] has the member [γ⁺], for members [γ] of [s] and [B] of [A]. *)
  Lemma pin_tweaken {X Y : TCtxU u} {s : TSub Y X} {A : TTy X} {γ : RSub} {B : RTy}
    (ms : PIn s γ) (mA : PIn A B)
    : PIn (cwf_weaken (term_cwf_u u) s A) (rs_weak γ B).
  Proof.
    pose proof (pin_exists _ Y) as w. strip_truncations. destruct w as [Δ n].
    exact (pin_tpair (pin_tsub_comp (pin_tp n (pin_tty_sub mA ms)) ms)
             (pin_ttm_transport _ (pin_tq n (pin_tty_sub mA ms))) mA).
  Qed.

  (** * 2. The type [Π(A, B)] *)

  Lemma tpi_rel {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} {A0 A1 B0 B1 : RTy}
    (mA : PIn A A0) (mA' : PIn A A1) (mB : PIn B B0) (mB' : PIn B B1)
    : merely (TyRel X (rt_pi A0 B0) (rt_pi A1 B1)).
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    pose proof (tty_rel mA mA' m) as e. pose proof (tty_rel mB mB' (cin_text m mA)) as f.
    strip_truncations. exact (tr (tr (Γ; (m, te_pi e f)))).
  Qed.

  (** The class of [Π(A₀, B₀)], for members [A₀] of [A] and [B₀] of [B]. *)
  Definition IsTPi {X : TCtxU u} (A : TTy X) (B : TTy (text X A)) (E : TTy X) : Type
    := merely {A0 : RTy & {B0 : RTy & PIn A A0 * PIn B B0 * PIn E (rt_pi A0 B0)}}.

  Lemma tpi_unique {X : TCtxU u} (A : TTy X) (B : TTy (text X A)) (E E' : TTy X)
    : IsTPi A B E -> IsTPi A B E' -> E = E'.
  Proof.
    unfold IsTPi. intros i i'. strip_truncations.
    destruct i as [A0 [B0 [[mA mB] mE]]], i' as [A1 [B1 [[mA' mB'] mE']]].
    exact (pin_unique _ mE mE' (tpi_rel mA mA' mB mB')).
  Qed.

  Lemma tpi_exists {X : TCtxU u} (A : TTy X) (B : TTy (text X A)) : merely {E : TTy X & IsTPi A B E}.
  Proof.
    pose proof (pin_exists _ A) as wA. pose proof (pin_exists _ B) as wB. strip_truncations.
    destruct wA as [A0 mA], wB as [B0 mB].
    exact (tr (pcl (rt_pi A0 B0) (tpi_rel mA mA mB mB); tr (A0; (B0; ((mA, mB), pin_pcl _ _))))).
  Qed.

  (** [Π(A, B)]. *)
  Definition tpi {X : TCtxU u} (A : TTy X) (B : TTy (text X A)) : TTy X
    := (iota (IsTPi A B) _ (tpi_exists A B, tpi_unique A B)).1.

  Lemma pin_tpi {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} {A0 B0 : RTy} (mA : PIn A A0)
    (mB : PIn B B0)
    : PIn (tpi A B) (rt_pi A0 B0).
  Proof.
    pose proof (iota (IsTPi A B) _ (tpi_exists A B, tpi_unique A B)).2 as i.
    unfold IsTPi in i. strip_truncations. destruct i as [A1 [B1 [[mA' mB'] mE]]].
    exact (pin_pres _ (ty_rel_sym X) (ty_rel_trans X) mE (tpi_rel mA' mA mB' mB)).
  Qed.

  Example pin_tpi_base
    : PIn (tpi (term_cwf_base_u u) (tty_sub (term_cwf_base_u u) (tp (tctx_one_u u) (term_cwf_base_u u))))
        (rt_pi rt_base (rt_sub rt_base (rs_p rt_base)))
    := pin_tpi (pin_pcl _ _) (pin_tty_sub (pin_pcl _ _) (pin_tp cin_one (pin_pcl _ _))).

  (** [Π(A, B)[s] = Π(A[s], B[s⁺])]. *)
  Lemma tpi_sub {X Y : TCtxU u} (s : TSub Y X) (A : TTy X) (B : TTy (text X A))
    : tty_sub (tpi A B) s = tpi (tty_sub A s) (tty_sub B (cwf_weaken (term_cwf_u u) s A)).
  Proof.
    pose proof (tsub_rep s) as w. pose proof (pin_exists _ A) as wA.
    pose proof (pin_exists _ B) as wB. strip_truncations.
    destruct w as [Δ [Γ [γ [[[n m] ms] g]]]], wA as [A0 mA], wB as [B0 mB].
    pose proof (tty_rel mB mB (cin_text m mA)) as f. strip_truncations.
    exact (tty_path (pin_tty_sub (pin_tpi mA mB) ms)
             (pin_tpi (pin_tty_sub mA ms) (pin_tty_sub mB (pin_tweaken ms mA))) n
             (te_pi_sub f g)).
  Qed.

End PiType.
