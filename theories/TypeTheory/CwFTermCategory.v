(** The category of the term model of the calculus of categories with
    families. Its objects are the derivable contexts up to derivable
    equality, and its morphisms from [[Δ]] to [[Γ]] the derivable
    substitutions [Δ ⊢ γ : Γ] up to derivable equality; both are set
    quotients, by [CwFTermClasses]. A substitution relation between
    classes of contexts asks for some member of each, and by the
    preservation rules it does not matter which: members of one class of
    contexts are derivably equal, given univalence. Composition is
    [γ ∘ δ] on representatives and the identity is the class of [id_Γ]
    for any member [Γ], chosen as the unique such class; the laws are the conversion rules. The class of
    [1] is terminal, with [⟨⟩_Δ] its unique morphism from [[Δ]].

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 6 (page 34): the objects [T_0], the hom-sets
    [T([Γ], [Δ])], which the paper notes depend only on the classes, of
    the term model [T]. Its types are [CwFTermTypes].

    Contents:
    1. Classes of contexts
    2. Classes of substitutions
    3. The precategory
    4. The terminal object

    Layer: TypeTheory.
    Dependencies: CwFCalculus, CwFCalculusBoundary, CwFTermClasses;
    Hierarchy UniqueChoice; Categories Category, Terminal; HoTT Basics, Types,
    Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import UniqueChoice.
From Quince.Categories Require Import Category Terminal.
From Quince.TypeTheory Require Import CwFCalculus CwFCalculusBoundary CwFTermClasses.

(** * 1. Classes of contexts *)

Definition TCtx : Type := PerQuot CtxEq.

(** [Γ] is a member of [X]. *)
Definition CIn (X : TCtx) (Γ : RCtx) : Type := PIn X Γ.

Definition tctx_cl (Γ : RCtx) (h : CtxWf Γ) : TCtx := pcl Γ (tr h).

Definition tctx_one : TCtx := tctx_cl rc_one ce_one.

Definition cin_cl (Γ : RCtx) (h : CtxWf Γ) : CIn (tctx_cl Γ h) Γ := pin_pcl Γ (tr h).

Example cin_one : CIn tctx_one rc_one := cin_cl rc_one ce_one.

Section Term.

  Context `{Univalence}.

  Lemma cin_rel {X : TCtx} {Γ Γ' : RCtx} (m : CIn X Γ) (m' : CIn X Γ') : merely (CtxEq Γ Γ').
  Proof. exact (pin_rel CtxEq (@ce_sym false) (@ce_trans false) m m'). Qed.

  (** * 2. Classes of substitutions *)

  (** [Δ ⊢ γ = γ' : Γ] for some [Δ] in [X] and [Γ] in [Y]. *)
  Definition SubRel (X Y : TCtx) (γ γ' : RSub) : Type
    := merely {Δ : RCtx & {Γ : RCtx & CIn X Δ * CIn Y Γ * SubEq Δ γ γ' Γ}}.

  Definition sub_rel_in {X Y : TCtx} {Δ Γ : RCtx} {γ γ' : RSub} (m : CIn X Δ) (n : CIn Y Γ)
    (e : SubEq Δ γ γ' Γ)
    : SubRel X Y γ γ'
    := tr (Δ; (Γ; ((m, n), e))).

  (** It holds at every pair of members. *)
  Lemma sub_rel_at {X Y : TCtx} {Δ Γ : RCtx} {γ γ' : RSub} (m : CIn X Δ) (n : CIn Y Γ)
    (r : merely (SubRel X Y γ γ'))
    : merely (SubEq Δ γ γ' Γ).
  Proof.
    strip_truncations. destruct r as [Δ' [Γ' [[m' n'] e]]].
    pose proof (cin_rel m' m) as c. pose proof (cin_rel n' n) as c'. strip_truncations.
    exact (tr (se_pres c c' e)).
  Qed.

  Lemma sub_rel_sym (X Y : TCtx) (γ γ' : RSub) : SubRel X Y γ γ' -> SubRel X Y γ' γ.
  Proof.
    apply (Trunc_functor (-1)). intros [Δ [Γ [[m n] e]]]. exact (Δ; (Γ; ((m, n), se_sym e))).
  Qed.

  Lemma sub_rel_trans (X Y : TCtx) (γ γ' γ'' : RSub)
    : SubRel X Y γ γ' -> SubRel X Y γ' γ'' -> SubRel X Y γ γ''.
  Proof.
    intros r r'. pose proof r as r0. strip_truncations. destruct r0 as [Δ [Γ [[m n] e]]].
    pose proof (sub_rel_at m n (tr (tr r'))) as e'. strip_truncations.
    exact (sub_rel_in m n (se_trans e e')).
  Qed.

  (** [hom [Δ] [Γ]]: substitutions [Δ ⊢ γ : Γ] up to derivable equality. *)
  Definition TSub (X Y : TCtx) : Type := PerQuot (SubRel X Y).

  Definition sub_wf_at {X Y : TCtx} {s : TSub X Y} {γ : RSub} (ms : PIn s γ) {Δ Γ : RCtx}
    (m : CIn X Δ) (n : CIn Y Γ)
    : merely (SubWf Δ γ Γ)
    := sub_rel_at m n ms.1.

  (** Two substitutions with members derivably equal at some members of
      the contexts are equal. *)
  Lemma tsub_path {X Y : TCtx} {s s' : TSub X Y} {γ γ' : RSub} (ms : PIn s γ) (ms' : PIn s' γ')
    {Δ Γ : RCtx} (m : CIn X Δ) (n : CIn Y Γ) (e : SubEq Δ γ γ' Γ)
    : s = s'.
  Proof. exact (pin_unique _ ms ms' (tr (sub_rel_in m n e))). Qed.

  (** * 3. The precategory *)

  Lemma sub_rel_comp {X Y Z : TCtx} (γ γ' δ δ' : RSub)
    : SubRel X Y γ γ' -> SubRel Y Z δ δ' -> SubRel X Z (rs_comp δ γ) (rs_comp δ' γ').
  Proof.
    intros r r'. pose proof r as r0. strip_truncations. destruct r0 as [Δ [Γ [[m n] e]]].
    pose proof r' as r1. destruct r1 as [Γ' [Θ [[n' k] e']]].
    pose proof (sub_rel_at n k (tr (tr r'))) as e''. strip_truncations.
    exact (sub_rel_in m k (se_comp e e'')).
  Qed.

  Definition tsub_comp {X Y Z : TCtx} : TSub X Y -> TSub Y Z -> TSub X Z
    := pq_map2 (SubRel X Y) (SubRel Y Z) (SubRel X Z) (fun γ δ => rs_comp δ γ) sub_rel_comp.

  Lemma pin_tsub_comp {X Y Z : TCtx} {s : TSub X Y} {t : TSub Y Z} {γ δ : RSub} (ms : PIn s γ)
    (mt : PIn t δ)
    : PIn (tsub_comp s t) (rs_comp δ γ).
  Proof. exact (pin_pq_map2 _ _ _ _ _ ms mt). Qed.

  (** The class of [id_Γ], for a member [Γ] of [X]. *)
  Definition IsTSubId (X : TCtx) (s : TSub X X) : Type
    := merely {Γ : RCtx & CIn X Γ * PIn s (rs_id Γ)}.

  Lemma tsub_id_unique (X : TCtx) (s s' : TSub X X) : IsTSubId X s -> IsTSubId X s' -> s = s'.
  Proof.
    unfold IsTSubId. intros i i'. strip_truncations. destruct i as [Γ [m ms]], i' as [Γ' [m' ms']].
    pose proof (cin_rel m m') as c. strip_truncations.
    exact (tsub_path ms ms' m m (se_id c)).
  Qed.

  Lemma tsub_id_exists (X : TCtx) : merely {s : TSub X X & IsTSubId X s}.
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    pose proof m.1 as h. strip_truncations.
    exact (tr (pcl (rs_id Γ) (tr (sub_rel_in m m (se_id h))); tr (Γ; (m, pin_pcl _ _)))).
  Qed.

  Definition tsub_id (X : TCtx) : TSub X X
    := (iota (IsTSubId X) _ (tsub_id_exists X, tsub_id_unique X)).1.

  Lemma pin_tsub_id {X : TCtx} {Γ : RCtx} (m : CIn X Γ) : PIn (tsub_id X) (rs_id Γ).
  Proof.
    pose proof (iota (IsTSubId X) _ (tsub_id_exists X, tsub_id_unique X)).2 as i.
    unfold IsTSubId in i. strip_truncations. destruct i as [Γ' [m' ms]].
    apply (pin_pres _ (@sub_rel_sym X X) (@sub_rel_trans X X) ms).
    pose proof (cin_rel m' m) as c. strip_truncations.
    exact (tr (sub_rel_in m' m' (se_id c))).
  Qed.

  Example pin_tsub_id_one : PIn (tsub_id tctx_one) (rs_id rc_one) := pin_tsub_id cin_one.

  #[local] Instance hom_tctx : Hom TCtx := TSub.
  #[local] Instance catid_tctx : CatId TCtx := tsub_id.
  #[local] Instance catcomp_tctx : CatComp TCtx := @tsub_comp.

  (** Every substitution has a member, at some members of its contexts. *)
  Lemma tsub_rep {X Y : TCtx} (s : TSub X Y)
    : merely {Δ : RCtx & {Γ : RCtx & {γ : RSub & CIn X Δ * CIn Y Γ * PIn s γ * SubWf Δ γ Γ}}}.
  Proof.
    pose proof (pin_exists _ s) as w. strip_truncations. destruct w as [γ ms].
    pose proof ms.1 as r. strip_truncations. destruct r as [Δ [Γ [[m n] e]]].
    exact (tr (Δ; (Γ; (γ; (((m, n), ms), e))))).
  Qed.

  #[local] Instance isprecategory_tctx : IsPreCategory TCtx.
  Proof.
    snapply Build_IsPreCategory.
    - intros X Y. exact _.
    - intros X Y s. pose proof (tsub_rep s) as w. strip_truncations.
      destruct w as [Δ [Γ [γ [[[m n] ms] e]]]].
      exact (tsub_path (pin_tsub_comp (pin_tsub_id m) ms) ms m n (se_sym (se_idr e))).
    - intros X Y s. pose proof (tsub_rep s) as w. strip_truncations.
      destruct w as [Δ [Γ [γ [[[m n] ms] e]]]].
      exact (tsub_path (pin_tsub_comp ms (pin_tsub_id n)) ms m n (se_sym (se_idl e))).
    - intros W X Y Z s t u.
      pose proof (tsub_rep s) as ws. pose proof (tsub_rep t) as wt. pose proof (tsub_rep u) as wu.
      strip_truncations.
      destruct ws as [Δ [Γ [γ [[[m n] ms] e]]]], wt as [Γ' [Θ [δ [[[n' k] mt] e']]]],
        wu as [Θ' [Ξ [θ [[[k' l] mu] e'']]]].
      pose proof (sub_wf_at mt n k) as f. pose proof (sub_wf_at mu k l) as g. strip_truncations.
      exact (tsub_path (pin_tsub_comp ms (pin_tsub_comp mt mu))
               (pin_tsub_comp (pin_tsub_comp ms mt) mu) m l (se_assoc g f e)).
  Qed.

  Definition tctx_precategory : PreCategory := Build_PreCategory TCtx _ _ _ _.

  Example tctx_comp_mem {X Y Z : tctx_precategory} (s : hom X Y) (t : hom Y Z) {γ δ : RSub}
    (ms : PIn s γ) (mt : PIn t δ)
    : PIn (cat_comp s t) (rs_comp δ γ)
    := pin_tsub_comp ms mt.

  (** * 4. The terminal object *)

  (** The class of [⟨⟩_Δ], for a member [Δ] of [X]. *)
  Definition IsTSubBang (X : TCtx) (s : TSub X tctx_one) : Type
    := merely {Δ : RCtx & CIn X Δ * PIn s (rs_bang Δ)}.

  Lemma tsub_bang_unique (X : TCtx) (s s' : TSub X tctx_one)
    : IsTSubBang X s -> IsTSubBang X s' -> s = s'.
  Proof.
    unfold IsTSubBang. intros i i'. strip_truncations. destruct i as [Δ [m ms]], i' as [Δ' [m' ms']].
    pose proof (cin_rel m m') as c. strip_truncations.
    exact (tsub_path ms ms' m cin_one (se_bang c)).
  Qed.

  Lemma tsub_bang_exists (X : TCtx) : merely {s : TSub X tctx_one & IsTSubBang X s}.
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Δ m].
    pose proof m.1 as h. strip_truncations.
    exact (tr (pcl (rs_bang Δ) (tr (sub_rel_in m cin_one (se_bang h)));
               tr (Δ; (m, pin_pcl _ _)))).
  Qed.

  Definition tsub_bang (X : TCtx) : TSub X tctx_one
    := (iota (IsTSubBang X) _ (tsub_bang_exists X, tsub_bang_unique X)).1.

  Lemma tsub_bang_eta {X : TCtx} (s : TSub X tctx_one) : s = tsub_bang X.
  Proof.
    pose proof (iota (IsTSubBang X) _ (tsub_bang_exists X, tsub_bang_unique X)).2 as i.
    unfold IsTSubBang in i. pose proof (tsub_rep s) as w. strip_truncations.
    destruct i as [Δ' [m' mb]], w as [Δ [Γ [γ [[[m n] ms] e]]]].
    pose proof (cin_rel m m') as c. strip_truncations.
    pose proof (cin_rel n cin_one) as c'. strip_truncations.
    exact (tsub_path ms mb m cin_one (se_trans (se_bang_eta (se_pres (ctx_eq_wf_l c) c' e))
                                        (se_bang c))).
  Qed.

  Lemma isterminal_tctx_one : IsTerminal (C := tctx_precategory) tctx_one.
  Proof.
    intro X. exact (Build_Contr _ (tsub_bang X) (fun s => (tsub_bang_eta s)^)).
  Qed.

  Example tsub_bang_one : PIn (tsub_bang tctx_one) (rs_bang rc_one).
  Proof.
    pose proof (iota (IsTSubBang tctx_one) _ (tsub_bang_exists tctx_one, tsub_bang_unique tctx_one)).2 as i.
    unfold IsTSubBang in i. strip_truncations. destruct i as [Δ [m mb]].
    apply (pin_pres _ (@sub_rel_sym tctx_one tctx_one) (@sub_rel_trans tctx_one tctx_one) mb).
    pose proof (cin_rel m cin_one) as c. strip_truncations.
    exact (tr (sub_rel_in m cin_one (se_bang c))).
  Qed.

End Term.
