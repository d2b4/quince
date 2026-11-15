(** The term model is democratic. For a member [Γ] of a class [X] of
    contexts, recursion on the raw context [Γ] gives a closed type
    representing [X]: at [1] the unit type, by [unit_ctx_rep], and at
    [Γ · A] the Σ-type of the representing type of [Γ] and [A], by
    [ctx_rep_ext], which uses the term model's Σ-structure. Two members
    of one class give the same representation, since by [ctx_ext_inv]
    derivably equal contexts [Γ · A] and [Γ' · A'] have derivably equal
    parts, whose classes are then equal. The representation is therefore
    the one with a member giving it, and [UniqueChoice.iota] chooses it:
    democracy is a structure on the term model, not only the property
    that each class is merely represented.

    Everything holds at either value of the flag [u] of [CwFCalculus].

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43), its statement that the cwf
    [T^{Iext,N₁,Σ,Π,o}] is democratic (Definition 3, page 9). The paper
    refers to the authors' earlier work for the proof. The proof here is
    the induction on the length of a context of the remark after
    Definition 26 (page 36), that a contextual cwf with an [N₁]-structure
    and a Σ-structure is democratic, applied to the term model through
    its raw contexts rather than through contextuality, which the
    library does not yet define.
    The calculus here is [CwFCalculus], whose classes are those of the
    paper's [T^{Iext,N₁,Σ,Π,o}], with more contexts, types and terms at
    [u = true].

    Contents:
    1. A representation from each member
    2. It does not depend on the member
    3. Democracy

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import UniqueChoice.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF CwFCalculus CwFCalculusBoundary CwFTermClasses
  CwFTermCategory CwFTermTypes CwFTermModel CwFUnit CwFSigma CwFTermUnitId CwFTermProj
  CwFDemocratic CwFSigmaExt.

Section TermDemocratic.

  Context {u : Bool} `{Univalence}.

  Local Notation T := (term_cwf_u u).

  (** * 1. A representation from each member *)

  (** The class of [Γ], for [Γ · A] merely derivable. *)
  Definition ext_ctx_cl {Γ : RCtx} {A : RTy} (h : merely (CtxWfU u (rc_ext Γ A))) : TCtxU u
    := pcl Γ (Trunc_functor (-1) (fun d => fst (ctx_ext_inv d)) h).

  Definition cin_ext_ctx_cl {Γ : RCtx} {A : RTy} (h : merely (CtxWfU u (rc_ext Γ A)))
    : CIn (ext_ctx_cl h) Γ
    := pin_pcl Γ _.

  (** For [1 · o], the class of [1]. *)
  Example ext_ctx_cl_one_base (h : merely (CtxWfU u rc_one_base)) : ext_ctx_cl h = tctx_one_u u
    := ap (pcl rc_one) (path_ishprop _ _).

  (** The class of [A] over the class of [Γ]. *)
  Definition ext_ty_cl {Γ : RCtx} {A : RTy} (h : merely (CtxWfU u (rc_ext Γ A)))
    : TTy (ext_ctx_cl h)
    := pcl A (tr (Trunc_functor (-1) (fun d => (Γ; (cin_ext_ctx_cl h, snd (ctx_ext_inv d)))) h)).

  Definition pin_ext_ty_cl {Γ : RCtx} {A : RTy} (h : merely (CtxWfU u (rc_ext Γ A)))
    : PIn (ext_ty_cl h) A
    := pin_pcl A _.

  (** A member [Γ · A] of [X] makes [X] the comprehension of the classes. *)
  Definition ext_cl_path {X : TCtxU u} {Γ : RCtx} {A : RTy} (m : CIn X (rc_ext Γ A))
    : text (ext_ctx_cl m.1) (ext_ty_cl m.1) = X
    := pin_path _ (cin_text (cin_ext_ctx_cl m.1) (pin_ext_ty_cl m.1)) m.

  Fixpoint trep (Γ : RCtx) : forall X : TCtxU u, CIn X Γ -> CtxRep T X
    := match Γ with
       | rc_one => fun X m => transport (CtxRep T) (pin_path _ cin_one m) (unit_ctx_rep T (term_unit_str_u u))
       | rc_ext Γ0 A => fun X m =>
           transport (CtxRep T) (ext_cl_path m)
             (ctx_rep_ext T (term_sigma_str_u u) (trep Γ0 _ (cin_ext_ctx_cl m.1)) (ext_ty_cl m.1))
       end.

  Example trep_one : trep rc_one (tctx_one_u u) cin_one
    = transport (CtxRep T) (pin_path _ cin_one cin_one) (unit_ctx_rep T (term_unit_str_u u))
    := idpath.

  (** * 2. It does not depend on the member *)

  Global Instance ishset_term_ctx_rep (X : TCtxU u) : IsHSet (CtxRep T X).
  Proof. unfold CtxRep. exact _. Qed.

  Lemma transport_trep (Γ : RCtx) {X X' : TCtxU u} (q : X = X') (m : CIn X Γ)
    : transport (CtxRep T) q (trep Γ X m) = trep Γ X' (transport (fun Y => CIn Y Γ) q m).
  Proof. destruct q. reflexivity. Qed.

  Lemma pin_transport_ty {X X' : TCtxU u} (q : X = X') {a : TTy X} {A : RTy} (mA : PIn a A)
    : PIn (transport TTy q a) A.
  Proof. destruct q. exact mA. Qed.

  Lemma rep_ext_path {X0 X0' : TCtxU u} (q : X0 = X0') {a : TTy X0} {a' : TTy X0'}
    (ea : transport TTy q a = a') {r : CtxRep T X0} {r' : CtxRep T X0'}
    (er : transport (CtxRep T) q r = r') {X : TCtxU u} (e : text X0 a = X) (e' : text X0' a' = X)
    : transport (CtxRep T) e (ctx_rep_ext T (term_sigma_str_u u) r a)
      = transport (CtxRep T) e' (ctx_rep_ext T (term_sigma_str_u u) r' a').
  Proof. destruct q, ea, er. cbn. destruct (path_ishprop e e'). reflexivity. Qed.

  Lemma trep_const (Γ : RCtx)
    : forall (X : TCtxU u) (m : CIn X Γ) (Γ' : RCtx) (m' : CIn X Γ'), trep Γ X m = trep Γ' X m'.
  Proof.
    induction Γ as [|Γ0 IH A]; intros X m Γ' m'; pose proof (cin_rel m m') as d;
      strip_truncations; pose proof (ctx_eq_head d) as k; destruct Γ' as [|Γ0' A'];
      cbn in k; try contradiction.
    - cbn. apply ap10, ap, path_ishprop.
    - destruct k as [dc dt]. cbn.
      pose (q := pin_unique _ (cin_ext_ctx_cl m.1) (cin_ext_ctx_cl m'.1) (tr dc)).
      apply (rep_ext_path q).
      + apply (pin_unique _ (pin_transport_ty q (pin_ext_ty_cl m.1)) (pin_ext_ty_cl m'.1)).
        exact (tr (tr (Γ0; (transport (fun Y => CIn Y Γ0) q (cin_ext_ctx_cl m.1), dt)))).
      + refine (transport_trep _ q _ @ _). apply IH.
  Qed.

  (** * 3. Democracy *)

  (** The representation some member gives. *)
  Definition IsTRep (X : TCtxU u) (r : CtxRep T X) : Type
    := merely {Γ : RCtx & {m : CIn X Γ & trep Γ X m = r}}.

  Example is_trep_trep {X : TCtxU u} {Γ : RCtx} (m : CIn X Γ) : IsTRep X (trep Γ X m)
    := tr (Γ; (m; idpath)).

  Lemma trep_unique (X : TCtxU u) (r r' : CtxRep T X) : IsTRep X r -> IsTRep X r' -> r = r'.
  Proof.
    intros h h'. strip_truncations. destruct h as [Γ [m e]], h' as [Γ' [m' e']].
    exact (e^ @ trep_const Γ X m Γ' m' @ e').
  Qed.

  Lemma trep_exists (X : TCtxU u) : merely {r : CtxRep T X & IsTRep X r}.
  Proof.
    pose proof (pin_exists _ X) as h. strip_truncations. destruct h as [Γ m].
    exact (tr (trep Γ X m; tr (Γ; (m; idpath)))).
  Qed.

  (** The closed type representing a class, with its isomorphism. *)
  Definition term_ctx_rep (X : TCtxU u) : CtxRep T X
    := (iota (IsTRep X) _ (trep_exists X, trep_unique X)).1.

  Lemma term_ctx_rep_at {X : TCtxU u} {Γ : RCtx} (m : CIn X Γ) : term_ctx_rep X = trep Γ X m.
  Proof.
    apply trep_unique.
    - exact (iota (IsTRep X) _ (trep_exists X, trep_unique X)).2.
    - exact (tr (Γ; (m; idpath))).
  Qed.

  (** Theorem 10: the term model is democratic. *)
  Definition term_democratic : Democratic T := term_ctx_rep.

  Example term_democratic_at (X : TCtxU u) : term_democratic X = term_ctx_rep X := idpath.

  (** At [1], the unit type. *)
  Lemma term_ctx_rep_one : term_ctx_rep (tctx_one_u u) = unit_ctx_rep T (term_unit_str_u u).
  Proof.
    refine (term_ctx_rep_at cin_one @ _). cbn.
    exact (ap (fun e => transport (CtxRep T) e _) (path_ishprop _ idpath)).
  Qed.

  (** At a comprehension [X · a], the Σ-type of [X]'s type and [a]. *)
  Lemma term_ctx_rep_ext (X : TCtxU u) (a : TTy X)
    : term_ctx_rep (text X a) = ctx_rep_ext T (term_sigma_str_u u) (term_ctx_rep X) a.
  Proof.
    pose proof (pin_exists _ X) as h; pose proof (pin_exists _ a) as hA; strip_truncations.
    destruct h as [Γ m], hA as [A mA].
    pose (m' := cin_text m mA).
    refine (term_ctx_rep_at m' @ _
            @ ap (fun r => ctx_rep_ext T (term_sigma_str_u u) r a) (term_ctx_rep_at m)^).
    cbn.
    pose (q := pin_path _ (cin_ext_ctx_cl m'.1) m).
    refine (rep_ext_path q _ _ _ idpath).
    - exact (pin_path _ (pin_transport_ty q (pin_ext_ty_cl m'.1)) mA).
    - refine (transport_trep _ q _ @ _). apply trep_const.
  Qed.

  (** [1 · o] is represented by [Σ(N₁, o[f])], for [f : 1 · N₁ → 1] the
      inverse of [unit_rep_iso]. *)
  Example term_ctx_rep_base
    : term_ctx_rep (text (tctx_one_u u) (tty_base_u u))
      = ctx_rep_ext T (term_sigma_str_u u) (unit_ctx_rep T (term_unit_str_u u)) (tty_base_u u)
    := term_ctx_rep_ext _ _
       @ ap (fun r => ctx_rep_ext T (term_sigma_str_u u) r (tty_base_u u)) term_ctx_rep_one.


End TermDemocratic.
