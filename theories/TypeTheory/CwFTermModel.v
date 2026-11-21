(** The term model of the calculus of categories with families. Over
    the category of classes of contexts of [CwFTermCategory], with the
    types of [CwFTermTypes] and the terms of [CwFTermTerms], context
    comprehension sends a class of types [A] in [X] to the class of
    [Γ · B], for members [Γ] of [X] and [B] of [A], with [p] the class of
    [p_B] and [q] the class of [q_B]. Substitution extension [⟨s, t⟩] is
    the class of [⟨γ, a⟩_B]. Each is chosen as the unique class with
    such a member, since a member of a class is only merely given. The
    rules [p ∘ ⟨γ, a⟩ = γ], [q[⟨γ, a⟩] = a] and
    [γ = ⟨p ∘ γ, q[γ]⟩] make extension inverse to [u ↦ (p ∘ u, q[u])],
    so the classes form a category with families, with the class of the
    base type [o] a type in the terminal context.

    Everything here holds at either value of the flag [u] of
    [CwFCalculus], in a section over [u]: at [false] the calculus
    without a universe, at [true] the calculus with one. Where [u] is
    implicit, a class of contexts fixes it. [term_cwf_u] and
    [term_cwf_base_u] take [u] explicitly, since no argument fixes it;
    [term_cwf] and [term_cwf_base] are their instances at [false], as
    notations.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 6 (page 34): the cwf [T] of derivable contexts,
    substitutions, types and terms up to derivable equality. The theorem
    also states that [T] is the free cwf on one base type, initial among
    cwfs with a chosen type in the terminal context under strict
    morphisms preserving it, and refers to the authors' earlier papers
    for the proof; that is not proved here.
    The calculus here is [CwFCalculus], whose rules for the identity,
    unit, Σ and Π types section 5.3.3 (page 43) adds to Theorem 6's,
    so its classes are those of the paper's [T^{Iext,N₁,Σ,Π,o}]
    (Theorem 10), with more contexts, types and terms than [T].

    Contents:
    1. Context comprehension
    2. The projections
    3. Substitution extension
    4. The category with families

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import UniqueChoice.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF CwFCalculus CwFCalculusBoundary CwFTermClasses
  CwFTermCategory CwFTermTypes CwFTermTerms.

Section Model.

  Context {u : Bool} `{Univalence}.

  (** * 1. Context comprehension *)

  (** The class of [Γ · B], for members [Γ] of [X] and [B] of [A]. *)
  Definition IsTExt (X : TCtxU u) (A : TTy X) (Y : TCtxU u) : Type
    := merely {Γ : RCtx & {B : RTy & CIn X Γ * PIn A B * CIn Y (rc_ext Γ B)}}.

  Lemma text_rel {X : TCtxU u} {A : TTy X} {Γ Γ' : RCtx} {B B' : RTy} (m : CIn X Γ) (m' : CIn X Γ')
    (mA : PIn A B) (mA' : PIn A B')
    : merely (CtxEqU u (rc_ext Γ B) (rc_ext Γ' B')).
  Proof.
    pose proof (cin_rel m m') as c. pose proof (tty_rel mA mA' m) as e. strip_truncations.
    exact (tr (ce_ext c e)).
  Qed.

  Lemma text_unique (X : TCtxU u) (A : TTy X) (Y Y' : TCtxU u) : IsTExt X A Y -> IsTExt X A Y' -> Y = Y'.
  Proof.
    unfold IsTExt. intros i i'. strip_truncations.
    destruct i as [Γ [B [[m mA] n]]], i' as [Γ' [B' [[m' mA'] n']]].
    exact (pin_unique _ n n' (text_rel m m' mA mA')).
  Qed.

  Lemma text_exists (X : TCtxU u) (A : TTy X) : merely {Y : TCtxU u & IsTExt X A Y}.
  Proof.
    pose proof (tty_rep A) as w. strip_truncations. destruct w as [Γ [B [[m mA] e]]].
    exact (tr (tctx_cl (rc_ext Γ B) (ce_ext (ty_eq_ctx e) e); tr (Γ; (B; ((m, mA), cin_cl _ _))))).
  Qed.

  (** [[Γ] · [A]]. *)
  Definition text (X : TCtxU u) (A : TTy X) : TCtxU u
    := (iota (IsTExt X A) _ (text_exists X A, text_unique X A)).1.

  Lemma cin_text {X : TCtxU u} {A : TTy X} {Γ : RCtx} {B : RTy} (m : CIn X Γ) (mA : PIn A B)
    : CIn (text X A) (rc_ext Γ B).
  Proof.
    pose proof (iota (IsTExt X A) _ (text_exists X A, text_unique X A)).2 as i.
    unfold IsTExt in i. strip_truncations. destruct i as [Γ' [B' [[m' mA'] n]]].
    exact (pin_pres _ (@ce_sym u) (@ce_trans u) n (text_rel m' m mA' mA)).
  Qed.

  (** * 2. The projections *)

  Definition IsTp (X : TCtxU u) (A : TTy X) (s : TSub (text X A) X) : Type
    := merely {Γ : RCtx & {B : RTy & CIn X Γ * PIn A B * PIn s (rs_p B)}}.

  Lemma tp_unique (X : TCtxU u) (A : TTy X) (s s' : TSub (text X A) X)
    : IsTp X A s -> IsTp X A s' -> s = s'.
  Proof.
    unfold IsTp. intros i i'. strip_truncations.
    destruct i as [Γ [B [[m mA] ms]]], i' as [Γ' [B' [[m' mA'] ms']]].
    pose proof (tty_rel mA mA' m) as e. strip_truncations.
    exact (tsub_path ms ms' (cin_text m mA) m (se_p e)).
  Qed.

  Lemma tp_exists (X : TCtxU u) (A : TTy X) : merely {s : TSub (text X A) X & IsTp X A s}.
  Proof.
    pose proof (tty_rep A) as w. strip_truncations. destruct w as [Γ [B [[m mA] e]]].
    exact (tr (pcl (rs_p B) (tr (sub_rel_in (cin_text m mA) m (se_p e)));
               tr (Γ; (B; ((m, mA), pin_pcl _ _))))).
  Qed.

  (** [p_A : [Γ] · [A] -> [Γ]]. *)
  Definition tp (X : TCtxU u) (A : TTy X) : TSub (text X A) X
    := (iota (IsTp X A) _ (tp_exists X A, tp_unique X A)).1.

  Lemma pin_tp {X : TCtxU u} {A : TTy X} {Γ : RCtx} {B : RTy} (m : CIn X Γ) (mA : PIn A B)
    : PIn (tp X A) (rs_p B).
  Proof.
    pose proof (iota (IsTp X A) _ (tp_exists X A, tp_unique X A)).2 as i.
    unfold IsTp in i. strip_truncations. destruct i as [Γ' [B' [[m' mA'] ms]]].
    pose proof (tty_rel mA' mA m') as e. strip_truncations.
    exact (pin_pres _ (sub_rel_sym _ _) (sub_rel_trans _ _) ms
             (tr (sub_rel_in (cin_text m' mA') m' (se_p e)))).
  Qed.

  Definition IsTq (X : TCtxU u) (A : TTy X) (v : TTm (text X A) (tty_sub A (tp X A))) : Type
    := merely {Γ : RCtx & {B : RTy & CIn X Γ * PIn A B * PIn v (rm_q B)}}.

  Lemma tq_unique (X : TCtxU u) (A : TTy X) (v v' : TTm (text X A) (tty_sub A (tp X A)))
    : IsTq X A v -> IsTq X A v' -> v = v'.
  Proof.
    unfold IsTq. intros i i'. strip_truncations.
    destruct i as [Γ [B [[m mA] mu]]], i' as [Γ' [B' [[m' mA'] mu']]].
    pose proof (tty_rel mA mA' m) as e. strip_truncations.
    exact (ttm_path mu mu' (cin_text m mA) (pin_tty_sub mA (pin_tp m mA)) (me_q e)).
  Qed.

  Lemma tq_exists (X : TCtxU u) (A : TTy X)
    : merely {v : TTm (text X A) (tty_sub A (tp X A)) & IsTq X A v}.
  Proof.
    pose proof (tty_rep A) as w. strip_truncations. destruct w as [Γ [B [[m mA] e]]].
    exact (tr (pcl (rm_q B) (tr (tm_rel_in (cin_text m mA) (pin_tty_sub mA (pin_tp m mA)) (me_q e)));
               tr (Γ; (B; ((m, mA), pin_pcl _ _))))).
  Qed.

  (** [q_A], a term of [A[p_A]] in [[Γ] · [A]]. *)
  Definition tq (X : TCtxU u) (A : TTy X) : TTm (text X A) (tty_sub A (tp X A))
    := (iota (IsTq X A) _ (tq_exists X A, tq_unique X A)).1.

  Lemma pin_tq {X : TCtxU u} {A : TTy X} {Γ : RCtx} {B : RTy} (m : CIn X Γ) (mA : PIn A B)
    : PIn (tq X A) (rm_q B).
  Proof.
    pose proof (iota (IsTq X A) _ (tq_exists X A, tq_unique X A)).2 as i.
    unfold IsTq in i. strip_truncations. destruct i as [Γ' [B' [[m' mA'] mu]]].
    pose proof (tty_rel mA' mA m') as e. strip_truncations.
    exact (pin_pres _ (tm_rel_sym _ _) (tm_rel_trans _ _) mu
             (tr (tm_rel_in (cin_text m' mA') (pin_tty_sub mA' (pin_tp m' mA')) (me_q e)))).
  Qed.

  (** * 3. Substitution extension *)

  Lemma tpair_rel {X Y : TCtxU u} {A : TTy X} {s : TSub Y X} {t : TTm Y (tty_sub A s)}
    {γ γ' : RSub} {a a' : RTm} {B B' : RTy} (ms : PIn s γ) (ms' : PIn s γ') (mt : PIn t a)
    (mt' : PIn t a') (mA : PIn A B) (mA' : PIn A B')
    : merely (SubRel Y (text X A) (rs_pair γ a B) (rs_pair γ' a' B')).
  Proof.
    pose proof (tsub_rep s) as w. strip_truncations. destruct w as [Δ [Γ [γ0 [[[n m] _] _]]]].
    pose proof (sub_rel_at n m (pin_rel _ (sub_rel_sym Y X) (sub_rel_trans Y X) ms ms')) as f.
    pose proof (tty_rel mA mA' m) as e.
    pose proof (tm_rel_at n (pin_tty_sub mA ms)
                  (pin_rel _ (tm_rel_sym Y _) (tm_rel_trans Y _) mt mt')) as g.
    strip_truncations. exact (tr (sub_rel_in n (cin_text m mA) (se_pair e f g))).
  Qed.

  Definition IsTPair {X Y : TCtxU u} (A : TTy X) (s : TSub Y X) (t : TTm Y (tty_sub A s))
    (w : TSub Y (text X A))
    : Type
    := merely {γ : RSub & {a : RTm & {B : RTy & PIn s γ * PIn t a * PIn A B
                                                * PIn w (rs_pair γ a B)}}}.

  Lemma tpair_unique {X Y : TCtxU u} (A : TTy X) (s : TSub Y X) (t : TTm Y (tty_sub A s))
    (w w' : TSub Y (text X A))
    : IsTPair A s t w -> IsTPair A s t w' -> w = w'.
  Proof.
    unfold IsTPair. intros i i'. strip_truncations.
    destruct i as [γ [a [B [[[ms mt] mA] mw]]]], i' as [γ' [a' [B' [[[ms' mt'] mA'] mw']]]].
    exact (pin_unique _ mw mw' (tpair_rel ms ms' mt mt' mA mA')).
  Qed.

  Lemma tpair_exists {X Y : TCtxU u} (A : TTy X) (s : TSub Y X) (t : TTm Y (tty_sub A s))
    : merely {w : TSub Y (text X A) & IsTPair A s t w}.
  Proof.
    pose proof (pin_exists _ s) as ws. pose proof (pin_exists _ t) as wt.
    pose proof (pin_exists _ A) as wA. strip_truncations.
    destruct ws as [γ ms], wt as [a mt], wA as [B mA].
    exact (tr (pcl (rs_pair γ a B) (tpair_rel ms ms mt mt mA mA);
               tr (γ; (a; (B; (((ms, mt), mA), pin_pcl _ _)))))).
  Qed.

  (** [⟨s, t⟩_A : Δ -> [Γ] · [A]]. *)
  Definition tpair {X Y : TCtxU u} {A : TTy X} (s : TSub Y X) (t : TTm Y (tty_sub A s))
    : TSub Y (text X A)
    := (iota (IsTPair A s t) _ (tpair_exists A s t, tpair_unique A s t)).1.

  Lemma pin_tpair {X Y : TCtxU u} {A : TTy X} {s : TSub Y X} {t : TTm Y (tty_sub A s)} {γ : RSub}
    {a : RTm} {B : RTy} (ms : PIn s γ) (mt : PIn t a) (mA : PIn A B)
    : PIn (tpair s t) (rs_pair γ a B).
  Proof.
    pose proof (iota (IsTPair A s t) _ (tpair_exists A s t, tpair_unique A s t)).2 as i.
    unfold IsTPair in i. strip_truncations. destruct i as [γ' [a' [B' [[[ms' mt'] mA'] mw]]]].
    exact (pin_pres _ (sub_rel_sym _ _) (sub_rel_trans _ _) mw (tpair_rel ms' ms mt' mt mA' mA)).
  Qed.

  (** * 4. The category with families *)

  Lemma isequiv_term_ext_map (X : tctx_precategory_u u) (A : (tty_functor_u u) X) (Y : tctx_precategory_u u)
    : IsEquiv (cwf_ext_map (tty_functor_u u) (ttm_functor_u u) (tp X A) (tq X A) Y).
  Proof.
    snapply (isequiv_adjointify _ (fun st => tpair st.1 st.2)).
    - intros [s t]. pose proof (tsub_rep s) as w. pose proof (pin_exists _ t) as wt.
      pose proof (pin_exists _ A) as wA. strip_truncations.
      destruct w as [Δ [Γ [γ [[[n m] ms] g]]]], wt as [a mt], wA as [B mA].
      pose proof (tty_rel mA mA m) as e. pose proof (tm_wf_at mt n (pin_tty_sub mA ms)) as h.
      strip_truncations.
      pose proof (pin_tpair ms mt mA) as mw.
      srapply path_sigma.
      + exact (tsub_path (pin_tsub_comp mw (pin_tp m mA)) ms n m (se_p_pair e g h)).
      + refine (transport_compose (TTm Y) (fun s0 => tty_sub A s0) _ _ @ _).
        exact (ttm_path (pin_ttm_transport _ (pin_ttm_transport _ (pin_ttm_sub mw (pin_tq m mA))))
                 mt n (pin_tty_sub mA ms) (me_q_pair e g h)).
    - intro v. pose proof (pin_exists _ v) as w. pose proof (pin_exists _ Y) as wY.
      pose proof (tty_rep A) as wA. strip_truncations.
      destruct w as [ζ mu], wY as [Δ n], wA as [Γ [B [[m mA] e]]].
      pose proof (sub_wf_at mu n (cin_text m mA)) as g. strip_truncations.
      exact (tsub_path (pin_tpair (pin_tsub_comp mu (pin_tp m mA))
                          (pin_ttm_transport _ (pin_ttm_sub mu (pin_tq m mA))) mA)
               mu n (cin_text m mA) (se_sym (se_pair_eta g))).
  Defined. (* data: [cwf_pair] computes to [tpair] *)

  (** Theorem 6's cwf [T]. *)
  Definition term_cwf_u : CwF (tctx_precategory_u u)
    := Build_CwF _ (tctx_precategory_u u) (tty_functor_u u) (ttm_functor_u u) (tctx_one_u u)
         isterminal_tctx_one text tp tq isequiv_term_ext_map.

  (** Its base type [o], in the terminal context. *)
  Definition term_cwf_base_u : cwf_ty term_cwf_u (cwf_empty term_cwf_u) := tty_base_u u.

  Example term_cwf_pair {X Y : tctx_precategory_u u} {A : cwf_ty term_cwf_u X} (s : hom Y X)
    (t : cwf_tm term_cwf_u (Y; ty_subst (cwf_ty term_cwf_u) s A))
    : cwf_pair term_cwf_u s t = tpair s t
    := idpath.

  Example term_cwf_ext_base
    : CIn (cwf_ext term_cwf_u (cwf_empty term_cwf_u) term_cwf_base_u) rc_one_base
    := cin_text cin_one (pin_pcl _ _).

End Model.

Arguments term_cwf_u u {_}.
Notation term_cwf := (term_cwf_u false).
Arguments term_cwf_base_u u {_}.
Notation term_cwf_base := (term_cwf_base_u false).

(** At [true], the extension of [[1]] by [o] has the member [1 · o]. *)
Example term_cwf_ext_base_true `{Univalence}
  : CIn (cwf_ext (term_cwf_u true) (cwf_empty (term_cwf_u true)) (term_cwf_base_u true)) rc_one_base
  := cin_text cin_one (pin_pcl _ _).
