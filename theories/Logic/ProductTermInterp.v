(** The interpretation of a term in the term model, as Abramsky and
    Tzevelekos state it. In the term model, with each base type read as
    itself, a context [Γ = x₁ : T₁, …, xₙ : Tₙ] is read as the product
    of its types and a term [Γ ⊢ t : T] as the class of [t] with each
    variable [xᵢ] replaced by the [i]-th projection of one variable
    [x] of that product: [⟦Γ ⊢ t : T⟧ = [x, t[πᵢ x/xᵢ]]]. Two terms are
    convertible exactly when their interpretations there are equal.

    Original, following Abramsky and Tzevelekos, "Introduction to
    categories and categorical logic", arXiv 1102.1313v1, p. 72, the
    two displayed statements after Exercise 106. Differences from the
    paper:
    - The term model here ([Logic/ProductTermModel]) has the types as
      objects, with [punit] terminal, not the types with a separate
      object [1]; the empty context is read as [punit], and a closed
      term as a class [[x, t]] with [x : unit] rather than [[_, t]].
    - A context is read as the left-nested product [(… (1 × T₁) × …) × Tₙ]
      of [Logic/ProductInterp], not as [∏ᵢ Tᵢ]; [πᵢ x] is the composite
      of first projections followed by one second projection.
    - A type [T] is read as itself only up to the path [pty_term T] of
      [Logic/ProductComplete], so [ptm_interp_term] transports the
      interpretation along it.
    - Variables are de Bruijn indices, so the paper's [x ∉ Γ] has no
      counterpart.
    The equivalence [term_model_complete] is the paper's [t =λ u ⟺
    ⟦t⟧ = ⟦u⟧], read in the term model; [ccc_complete] in
    [Logic/ProductComplete] quantifies over every cartesian closed
    category instead.

    Contents:
    1. The projections of a context's variables
    2. The tuple of the projections is the variable
    3. The interpretation in the term model

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Colimits.Quotient.
From Quince.Hierarchy Require Import List.
From Quince.Categories Require Import Category.
From Quince.Logic Require Import ProductLambda ProductLambdaSubst ProductConversion
  ProductLambdaQuot ProductInterp ProductSound ProductTermModel ProductComplete.

Section TermInterp.

  Context {B : HSet}.

  Local Notation T := (ptype_hset B).
  Local Notation Tm := (ptm B).
  Local Notation one A := (cons A nil).
  Local Notation M := (@pterm_ccc B).
  Local Notation pty A := (pty_interp M pbase A).
  Local Notation pctx Γ := (pctx_interp M pbase Γ).

  (** * 1. The projections of a context's variables *)

  (** [xᵢ ↦ πᵢ x], for [x] the one variable of [Γ]'s product: the last
      variable of [A :: Γ] goes to [π₂ x], an earlier one to its
      projection from [Γ]'s product with [π₁ x] put for that product's
      variable. *)
  Fixpoint pproj (Γ : list T) : PSub Γ (one (pctx Γ))
    := match Γ with
       | nil => fun A v => match v with end
       | cons A' Γ => fun A v =>
           match v with
           | inl v => psubst (pproj Γ A v) (psub1 (pfst (A' := pty A') pzero))
           | inr e => transport (Tm (one (pprod (pctx Γ) (pty A')))) (pty_term A' @ e)
                        (psnd pzero)
           end
       end.

  Example pproj_one (b : B)
    : pproj (one (pbase b)) (pbase b) (inr idpath) = psnd pzero
    := idpath.

  Example pproj_two (b b' : B)
    : pproj (cons (pbase b') (one (pbase b))) (pbase b) (inl (inr idpath))
      = psubst (psnd pzero) (psub1 (pfst pzero))
    := idpath.

  (** * 2. The tuple of the projections is the variable *)

  Lemma psubst_tr_pzero {Γ Δ : list T} {X A : T} (e : X = A) (σ : PSub (cons A Γ) Δ)
    : psubst (transport (Tm (cons A Γ)) e^ pzero) σ = transport (Tm Δ) e^ (σ A (inr idpath)).
  Proof. destruct e. reflexivity. Qed.

  (** [⟨⟨⋆, π₁ x⟩, …, πₙ x⟩ ∼ x]. *)
  Lemma ptuple_pproj (Γ : list T) : pconv (psubst (ptuple Γ) (pproj Γ)) pzero.
  Proof.
    induction Γ as [| A Γ IH].
    - exact (pc_sym (pc_unit_eta _)).
    - refine (pc_trans _ (pc_pair_eta pzero)). cbn [ptuple psubst]. apply pc_pair.
      + unfold pwk. rewrite psubst_pren.
        refine (pc_trans (pconv_path (psubst_psubst (ptuple Γ) (pproj Γ) _)^) _).
        exact (pconv_subst IH _).
      + rewrite psubst_tr_pzero. cbn [pproj]. rewrite concat_p1.
        exact (pconv_path (transport_Vp _ (pty_term A) _)).
  Qed.

  Lemma pqsubst_pvar {Γ : list T} {A : T} (x : pqtm B Γ A)
    : pqsubst x (fun A v => pvar v) = x.
  Proof. revert x. srapply Quotient_ind_hprop. intro t. exact (ap pqcl (psubst_pvar t)). Qed.

  (** The readback [pread] has the substitution of the projections as
      a left inverse. *)
  Lemma pread_pproj {Γ : list T} {A : T} (m : @hom pterm_cat _ (pctx Γ) (pty A))
    : pqsubst (pread m) (pproj Γ) = transport (pqtm B (one (pctx Γ))) (pty_term A) m.
  Proof.
    unfold pread. rewrite pqsubst_pqsubst.
    refine (pqsubst_conv _ _ (fun A v => pvar v) _ @ pqsubst_pvar _).
    intros A0 [[] | e]. destruct e. exact (ptuple_pproj Γ).
  Qed.

  (** * 3. The interpretation in the term model *)

  (** [⟦Γ ⊢ t : A⟧ = [x, t[πᵢ x/xᵢ]]] (A–T p. 72). *)
  Theorem ptm_interp_term {Γ : list T} {A : T} (t : Tm Γ A)
    : transport (pqtm B (one (pctx Γ))) (pty_term A) (ptm_interp M pbase t)
      = pqcl (psubst t (pproj Γ)).
  Proof.
    exact ((pread_pproj (ptm_interp M pbase t))^ @ ap (fun x => pqsubst x (pproj Γ)) (pread_interp t)).
  Qed.

  (** [t =λ u ⟺ ⟦t⟧ = ⟦u⟧] in the term model (A–T p. 72). *)
  Theorem term_model_complete {Γ : list T} {A : T} (t u : Tm Γ A)
    : pqcl t = pqcl u <-> ptm_interp M pbase t = ptm_interp M pbase u.
  Proof.
    split.
    - intro e. exact (ap (pqtm_interp M pbase) e).
    - intro e. exact ((pread_interp t)^ @ ap pread e @ pread_interp u).
  Qed.

  (** The same, through the projections: convertible terms are those
      whose substitutions by the projections are. *)
  Corollary term_model_complete_pproj {Γ : list T} {A : T} (t u : Tm Γ A)
    : pqcl t = pqcl u <-> pqcl (psubst t (pproj Γ)) = pqcl (psubst u (pproj Γ)).
  Proof.
    refine (iff_compose (term_model_complete t u) _). split.
    - intro e. exact ((ptm_interp_term t)^ @ ap _ e @ ptm_interp_term u).
    - intro e. pose (P := pqtm B (one (pctx Γ))).
      refine ((transport_Vp P (pty_term A) _)^ @ ap (transport P (pty_term A)^) _
              @ transport_Vp P (pty_term A) _).
      exact (ptm_interp_term t @ e @ (ptm_interp_term u)^).
  Qed.

End TermInterp.
