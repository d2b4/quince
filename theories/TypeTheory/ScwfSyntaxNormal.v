(** Normal forms of the free simply typed category with families over a
    set [B]. A variable of [Γ] of type [A] is the term [q[p]⋯[p]], and a
    family of maps [forall A, fvar Γ A -> fvar Δ A], a renaming, is
    quoted as the substitution [⟨⟨⟨⟩, v₁⟩, ..., vₙ⟩] of its images.
    Evaluation inverts quotation, and every raw substitution and term is
    related, by the scwf equations, to the quotation of its evaluation:
    two raw substitutions or terms are related exactly when they
    evaluate to the same tuple or variable.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, toward the proof of Proposition 4 (page 18): the
    initial [B]-scwf built as in Construction 1 against the one whose
    substitutions are tuples of variables, with
    [var(i)[(a₁, ..., aₙ)] = aᵢ].

    Contents:
    1. Variables and quotation
    2. Equations on normal forms
    3. Normalization

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List.
From Quince.TypeTheory Require Import FreeSCwF ScwfSyntax.

Section Normal.

  Context {B : HSet}.

  (** * 1. Variables and quotation *)

  (** The variable [v] of [Γ]: [q] for the last, [w[p]] for the others. *)
  Fixpoint fsyt_var (Γ : list B) (A : B) : fvar Γ A -> fsytm Γ A
    := match Γ return fvar Γ A -> fsytm Γ A with
       | nil => fun v => Empty_rec v
       | cons A' Γ => fun v =>
           match v with
           | inl w => fsyt_sub (fsyt_var Γ A w) (fsys_p Γ A')
           | inr e => transport (fsytm (cons A' Γ)) e (fsyt_q Γ A')
           end
       end.

  Example fsyt_var_last (Γ : list B) (A : B)
    : fsyt_var (cons A Γ) A (inr idpath) = fsyt_q Γ A
    := idpath.

  (** A renaming as the tuple of its variables. *)
  Fixpoint fsys_quote {Δ : list B} (Γ : list B)
    : (forall A, fvar Γ A -> fvar Δ A) -> fsysub Δ Γ
    := match Γ return (forall A, fvar Γ A -> fvar Δ A) -> fsysub Δ Γ with
       | nil => fun _ => fsys_bang Δ
       | cons A Γ => fun r =>
           fsys_pair (fsys_quote Γ (fun A' v => r A' (inl v))) (fsyt_var Δ A (r A (inr idpath)))
       end.

  Example fsys_quote_nil {Δ : list B} (r : forall A, fvar nil A -> fvar Δ A)
    : fsys_quote nil r = fsys_bang Δ
    := idpath.

  Lemma fsyt_ev_var (Γ : list B) (A : B) (v : fvar Γ A) : fsyt_ev (fsyt_var Γ A v) = v.
  Proof.
    induction Γ as [|A' Γ IH]; [destruct v|].
    destruct v as [w|e].
    - cbn. unfold fp. rewrite fproj_ftab. exact (ap inl (IH w)).
    - destruct e. reflexivity.
  Qed.

  Lemma fsys_ev_quote {Δ : list B} (Γ : list B) (r : forall A, fvar Γ A -> fvar Δ A)
    : fsys_ev (fsys_quote Γ r) = ftab r.
  Proof.
    induction Γ as [|A Γ IH]; [reflexivity|].
    exact (path_prod' (IH _) (fsyt_ev_var Δ A _)).
  Qed.

  (** Quotation sees a renaming only through its values. *)
  Lemma fsys_quote_ext {Δ : list B} (Γ : list B) (r r' : forall A, fvar Γ A -> fvar Δ A)
    (h : forall A v, r A v = r' A v)
    : fsys_quote Γ r = fsys_quote Γ r'.
  Proof.
    induction Γ as [|A Γ IH]; [reflexivity|].
    exact (ap011 fsys_pair (IH _ _ (fun A' v => h A' (inl v))) (ap (fsyt_var Δ A) (h A (inr idpath)))).
  Qed.

  (** * 2. Equations on normal forms *)

  (** [v[⟨w₁, ..., wₙ⟩] ≈ w_v]. *)
  Lemma fsyteq_var_quote {Δ : list B} (Γ : list B) (r : forall A, fvar Γ A -> fvar Δ A)
    (A : B) (v : fvar Γ A)
    : fsyteq (fsyt_sub (fsyt_var Γ A v) (fsys_quote Γ r)) (fsyt_var Δ A (r A v)).
  Proof.
    induction Γ as [|A' Γ IH]; [destruct v|]. destruct v as [w|e].
    - exact (fsyteq_trans (fsyteq_sym (fsyteq_comp _ _ _))
               (fsyteq_trans (fsyteq_sub (fsyteq_refl _) (fsyseq_p_pair _ _)) (IH _ w))).
    - destruct e. exact (fsyteq_q_pair _ _).
  Qed.

  Lemma fsyseq_quote_p {Δ : list B} (Γ : list B) (A' : B) (r : forall A, fvar Γ A -> fvar Δ A)
    : fsyseq (fsys_comp (fsys_quote Γ r) (fsys_p Δ A'))
        (fsys_quote (Δ := cons A' Δ) Γ (fun A v => inl (r A v))).
  Proof.
    induction Γ as [|A Γ IH]; [exact (fsyseq_bang _)|].
    exact (fsyseq_trans (fsyseq_pair_comp _ _ _) (fsyseq_pair (IH _) (fsyteq_refl _))).
  Qed.

  Lemma fsyseq_id_quote (Γ : list B) : fsyseq (fsys_id Γ) (fsys_quote Γ (fun A v => v)).
  Proof.
    induction Γ as [|A Γ IH]; [exact (fsyseq_bang _)|].
    refine (fsyseq_trans (fsyseq_eta _) (fsyseq_pair _ (fsyteq_id _))).
    exact (fsyseq_trans (fsyseq_idr _) (fsyseq_trans (fsyseq_sym (fsyseq_idl _))
             (fsyseq_trans (fsyseq_comp IH (fsyseq_refl _)) (fsyseq_quote_p Γ A (fun A v => v))))).
  Qed.

  Lemma fsyseq_quote_comp {Θ Δ : list B} (Γ : list B) (r : forall A, fvar Γ A -> fvar Δ A)
    (s : forall A, fvar Δ A -> fvar Θ A)
    : fsyseq (fsys_comp (fsys_quote Γ r) (fsys_quote Δ s)) (fsys_quote Γ (fun A v => s A (r A v))).
  Proof.
    induction Γ as [|A Γ IH]; [exact (fsyseq_bang _)|].
    exact (fsyseq_trans (fsyseq_pair_comp _ _ _) (fsyseq_pair (IH _) (fsyteq_var_quote Δ s A _))).
  Qed.

  Lemma fsyseq_p_quote (Γ : list B) (A : B)
    : fsyseq (fsys_p Γ A) (fsys_quote (Δ := cons A Γ) Γ (fun A' v => inl v)).
  Proof.
    exact (fsyseq_trans (fsyseq_sym (fsyseq_idl _))
             (fsyseq_trans (fsyseq_comp (fsyseq_id_quote Γ) (fsyseq_refl _))
                (fsyseq_quote_p Γ A (fun A v => v)))).
  Qed.

  Definition fsyseq_of_path {Δ Γ : list B} {g g' : fsysub Δ Γ} (e : g = g') : fsyseq g g'
    := match e with idpath => fsyseq_refl g end.

  Example fsyseq_of_path_idpath {Δ Γ : list B} (g : fsysub Δ Γ)
    : fsyseq_of_path (idpath g) = fsyseq_refl g
    := idpath.

  (** * 3. Normalization *)

  (** Every raw substitution and term is related to the quotation of its
      evaluation. *)
  Fixpoint fsys_norm {Δ Γ : list B} (g : fsysub Δ Γ) {struct g}
    : fsyseq g (fsys_quote Γ (fproj (fsys_ev g)))
    := match g in fsysub Δ Γ return fsyseq g (fsys_quote Γ (fproj (fsys_ev g))) with
       | fsys_id Γ =>
           fsyseq_trans (fsyseq_id_quote Γ)
             (fsyseq_of_path (fsys_quote_ext Γ _ _ (fun A v => (fproj_ftab B _ A v)^)))
       | fsys_comp _ _ Γ g d =>
           fsyseq_trans (fsyseq_comp (fsys_norm g) (fsys_norm d))
             (fsyseq_trans (fsyseq_quote_comp Γ _ _)
                (fsyseq_of_path (fsys_quote_ext Γ _ _ (fun A v => (fproj_ftab B _ A v)^))))
       | fsys_bang _ => fsyseq_refl _
       | fsys_p Γ A =>
           fsyseq_trans (fsyseq_p_quote Γ A)
             (fsyseq_of_path (fsys_quote_ext Γ _ _ (fun A' v => (fproj_ftab B _ A' v)^)))
       | fsys_pair _ _ _ g a => fsyseq_pair (fsys_norm g) (fsyt_norm a)
       end
  with fsyt_norm {Δ : list B} {A : B} (a : fsytm Δ A) {struct a}
    : fsyteq a (fsyt_var Δ A (fsyt_ev a))
    := match a in fsytm Δ A return fsyteq a (fsyt_var Δ A (fsyt_ev a)) with
       | fsyt_q _ _ => fsyteq_refl _
       | fsyt_sub _ Γ A a g =>
           fsyteq_trans (fsyteq_sub (fsyt_norm a) (fsys_norm g))
             (fsyteq_var_quote Γ _ A (fsyt_ev a))
       end.

  Example fsyt_norm_q (Γ : list B) (A : B) : fsyt_norm (fsyt_q Γ A) = fsyteq_refl (fsyt_q Γ A)
    := idpath.

  (** Raw substitutions with the same evaluation are related. *)
  Theorem fsyseq_of_ev {Δ Γ : list B} (g g' : fsysub Δ Γ) (h : fsys_ev g = fsys_ev g')
    : fsyseq g g'.
  Proof.
    refine (fsyseq_trans (fsys_norm g) (fsyseq_trans _ (fsyseq_sym (fsys_norm g')))).
    destruct h. exact (fsyseq_refl _).
  Qed.

  (** Raw terms with the same evaluation are related. *)
  Theorem fsyteq_of_ev {Δ : list B} {A : B} (a a' : fsytm Δ A) (h : fsyt_ev a = fsyt_ev a')
    : fsyteq a a'.
  Proof.
    refine (fsyteq_trans (fsyt_norm a) (fsyteq_trans _ (fsyteq_sym (fsyt_norm a')))).
    destruct h. exact (fsyteq_refl _).
  Qed.

End Normal.
