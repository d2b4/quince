(** Cut is admissible in the intuitionistic sequent calculus G3 of
    [Logic/SequentG3], and every natural deduction gives a sequent
    derivation. Weakening along an inclusion of hypothesis lists,
    contraction, and substitution of terms for the free variables are
    admissible first; cut follows by induction on the cut formula, then
    on the derivation of its left premise, then on the derivation of its
    right premise.

    Pfenning's nested induction lets one derivation shrink while the
    other stays fixed, and applies the induction hypothesis to weakened
    derivations, which his notes call structurally identical. Here no
    derivation height is needed. When the left derivation ends in a left
    rule, its premise is smaller and the right derivation only needs a
    wider context, given by [ctx_incl] in the statement. When it ends in
    a right rule, the inner induction on the right derivation carries
    that rule's premises ([rdata]) instead of the derivation, and the
    premises survive weakening and substitution as they are. The
    quantifier cases cut at an instance [finst φ t], which is not a
    subterm of [∀φ]; the induction is on the formula's shape
    ([form_shape]), which substitution keeps ([shape_fsubst]).

    Original, following Pfenning, "Lecture notes on sequent calculus",
    15-317 Constructive Logic, Lecture 9 (Carnegie Mellon, 3 October
    2017), Theorems 4 and 5 (weakening and contraction, p. L9.7), and
    "Lecture notes on cut elimination", Lecture 10 (5 October 2017),
    Theorem 1 (cut, p. L10.2) and Theorem 2 (natural deduction into the
    sequent calculus, p. L10.6). Those notes are propositional; the
    quantifier cases are this file's.

    Contents:
    1. Weakening and contraction
    2. Substitution
    3. The premises of a right rule
    4. Cut
    5. From natural deduction to G3

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, SequentG3; TypeTheory
    Binding, Substitution; Hierarchy FinSets, List, ListLength; HoTT
    Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction SequentG3.

Local Open Scope list_scope.

(** * 1. Weakening and contraction *)

Section Weakening.

  Context {Sg : FolSig}.

  Theorem g3i_weaken {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : g3i Γ χ)
    : forall Δ, ctx_incl Γ Δ -> g3i Δ χ.
  Proof.
    induction d as [n Γ P ts i | n Γ χ i | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ χ i d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2
                   | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ χ t i d IH | n Γ φ t d IH | n Γ φ χ i d IH]; intros Δ h.
    - exact (g3_ax P ts (h _ i)).
    - exact (g3_botL (h _ i)).
    - exact (g3_andR (IH1 Δ h) (IH2 Δ h)).
    - exact (g3_andL (h _ i) (IH _ (ctx_incl_cons φ (ctx_incl_cons ψ h)))).
    - exact (g3_orR1 (IH Δ h)).
    - exact (g3_orR2 (IH Δ h)).
    - exact (g3_orL (h _ i) (IH1 _ (ctx_incl_cons φ h)) (IH2 _ (ctx_incl_cons ψ h))).
    - exact (g3_impR (IH _ (ctx_incl_cons φ h))).
    - exact (g3_impL (h _ i) (IH1 Δ h) (IH2 _ (ctx_incl_cons ψ h))).
    - exact (g3_allR (IH _ (ctx_incl_shift h))).
    - exact (g3_allL t (h _ i) (IH _ (ctx_incl_cons _ h))).
    - exact (g3_exR t (IH Δ h)).
    - exact (g3_exL (h _ i) (IH _ (ctx_incl_cons φ (ctx_incl_shift h)))).
  Defined. (* data: a derivation is data, and the weakened one is the result *)

  Lemma ctx_incl_trans {n : nat} {Γ Δ Θ : list (form Sg n)}
    (h : ctx_incl Γ Δ) (k : ctx_incl Δ Θ) : ctx_incl Γ Θ.
  Proof.
    intros ψ i. exact (k ψ (h ψ i)).
  Defined. (* data: membership is proof-relevant *)

  (** A hypothesis already in the list may be dropped from its head. *)
  Lemma ctx_incl_absorb {n : nat} {φ : form Sg n} {Γ : list (form Sg n)} (i : InList φ Γ)
    : ctx_incl (φ :: Γ) Γ.
  Proof.
    intros ψ [p | j].
    - exact (transport (fun x => InList x Γ) p i).
    - exact j.
  Defined. (* data: membership is proof-relevant *)

  (** A hypothesis added under the head. *)
  Lemma ctx_incl_under {n : nat} (φ : form Sg n) {A : form Sg n} {Δ Γ : list (form Sg n)}
    (h : ctx_incl Δ (A :: Γ)) : ctx_incl (φ :: Δ) (A :: φ :: Γ).
  Proof.
    intros ψ [p | i].
    - exact (inr (inl p)).
    - destruct (h ψ i) as [q | j].
      + exact (inl q).
      + exact (inr (inr j)).
  Defined. (* data: membership is proof-relevant *)

  Lemma ctx_incl_swap {n : nat} (φ ψ : form Sg n) (Γ : list (form Sg n))
    : ctx_incl (φ :: ψ :: Γ) (ψ :: φ :: Γ).
  Proof.
    intros χ [p | [p | i]].
    - exact (inr (inl p)).
    - exact (inl p).
    - exact (inr (inr i)).
  Defined. (* data: membership is proof-relevant *)

  Corollary g3i_contract {n : nat} {Γ : list (form Sg n)} {φ χ : form Sg n}
    (d : g3i (φ :: φ :: Γ) χ) : g3i (φ :: Γ) χ.
  Proof.
    exact (g3i_weaken d _ (ctx_incl_absorb (inlist_here φ Γ))).
  Defined. (* data: the contracted derivation is the result *)

End Weakening.

(** [R x y, R x y ⇒ R x y] contracts to [R x y ⇒ R x y], still by the
    atomic identity. *)
Example g3i_contract_ax
  : g3i (rel_atom (n := 2) var0 var1 :: nil) (rel_atom var0 var1)
  := g3i_contract (g3_ax _ _ (inlist_here _ _)).

(** * 2. Substitution *)

Section G3Subst.

  Context `{Funext} {Sg : FolSig}.

  Theorem g3i_subst {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : g3i Γ χ)
    : forall {n'} (σ : Fin n -> term Sg n'), g3i (ctx_subst Γ σ) (fsubst χ σ).
  Proof.
    induction d as [n Γ P ts i | n Γ χ i | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ χ i d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2
                   | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ χ t i d IH | n Γ φ t d IH | n Γ φ χ i d IH]; intros n' σ; cbn.
    - apply g3_ax. exact (inlist_map _ Γ _ i).
    - exact (g3_botL (inlist_map _ Γ _ i)).
    - exact (g3_andR (IH1 _ σ) (IH2 _ σ)).
    - exact (g3_andL (inlist_map _ Γ _ i) (IH _ σ)).
    - exact (g3_orR1 (IH _ σ)).
    - exact (g3_orR2 (IH _ σ)).
    - exact (g3_orL (inlist_map _ Γ _ i) (IH1 _ σ) (IH2 _ σ)).
    - exact (g3_impR (IH _ σ)).
    - exact (g3_impL (inlist_map _ Γ _ i) (IH1 _ σ) (IH2 _ σ)).
    - apply g3_allR. exact (transport (fun Δ => g3i Δ _) (ctx_shift_fsubst Γ σ) (IH _ _)).
    - refine (g3_allL (subst t σ) (inlist_map _ Γ _ i) _).
      exact (transport (fun ψ => g3i (ψ :: _) _) (fsubst_finst φ t σ) (IH _ σ)).
    - apply (g3_exR (subst t σ)).
      exact (transport (g3i _) (fsubst_finst φ t σ) (IH _ σ)).
    - apply (g3_exL (inlist_map _ Γ _ i)).
      refine (transport (fun Δ => g3i (_ :: Δ) _) (ctx_shift_fsubst Γ σ) _).
      exact (transport (g3i _) (fsubst_fshift χ σ) (IH _ (lift_sub 1 σ))).
  Defined. (* data: a derivation is data, and the substituted one is the result *)

  Corollary g3i_shift {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : g3i Γ χ)
    : g3i (ctx_shift Γ) (fshift χ).
  Proof.
    exact (g3i_subst d (fun x => tvar (fin_incl x))).
  Defined. (* data: the shifted derivation is the result *)

  (** Shifting and then instantiating the new variable gives the list
      back. *)
  Lemma ctx_subst_shift_inst {n : nat} (Γ : list (form Sg n)) (t : term Sg n)
    : ctx_subst (ctx_shift Γ) (inst_sub t) = Γ.
  Proof.
    induction Γ as [|ψ Γ IH].
    - reflexivity.
    - exact (ap011 cons (finst_fshift ψ t) IH).
  Qed.

  (** A derivation over the shifted hypotheses, with the new variable
      instantiated at [t]. *)
  Corollary g3i_inst {n : nat} {Γ : list (form Sg n)} {φ : form Sg (S n)} {χ : form Sg n}
    (t : term Sg n) (d : g3i (φ :: ctx_shift Γ) (fshift χ))
    : g3i (finst φ t :: Γ) χ.
  Proof.
    refine (transport (fun Δ => g3i (_ :: Δ) _) (ctx_subst_shift_inst Γ t) _).
    exact (transport (g3i _) (finst_fshift χ t) (g3i_subst d (inst_sub t))).
  Defined. (* data: the instantiated derivation is the result *)

  (** Substitution changes no connective or quantifier. *)
  Lemma shape_fsubst {m : nat} (φ : form Sg m) {n : nat} (σ : Fin m -> term Sg n)
    : form_shape (fsubst φ σ) = form_shape φ.
  Proof.
    revert n σ.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intros n σ; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 sh_imp (IHφ _ _) (IHψ _ _)).
    - exact (ap011 sh_and (IHφ _ _) (IHψ _ _)).
    - exact (ap011 sh_or (IHφ _ _) (IHψ _ _)).
    - exact (ap sh_all (IH _ _)).
    - exact (ap sh_ex (IH _ _)).
  Qed.

End G3Subst.

(** * 3. The premises of a right rule *)

Section RightData.

  Context {Sg : FolSig}.

  (** What a derivation of [Γ ⇒ A] ending in a right rule has above
      it, or for [⊥] and atoms, the hypothesis that closes it. *)
  Definition rdata {n : nat} (Γ : list (form Sg n)) (A : form Sg n) : Type
    := match A in form _ k return list (form Sg k) -> Type with
       | @fbot _ _ => fun Γ => InList fbot Γ
       | @fatom _ _ P ts => fun Γ => InList (fatom P ts) Γ
       | @fimp _ _ φ ψ => fun Γ => g3i (φ :: Γ) ψ
       | @fand _ _ φ ψ => fun Γ => g3i Γ φ * g3i Γ ψ
       | @forr _ _ φ ψ => fun Γ => g3i Γ φ + g3i Γ ψ
       | @fall _ _ φ => fun Γ => g3i (ctx_shift Γ) φ
       | @fex _ k φ => fun Γ => {t : term Sg k & g3i Γ (finst φ t)}
       end Γ.

  Lemma rdata_weaken {n : nat} (A : form Sg n) {Γ Δ : list (form Sg n)}
    (h : ctx_incl Γ Δ) (r : rdata Γ A) : rdata Δ A.
  Proof.
    revert Γ Δ h r.
    destruct A as [n | n P ts | n φ ψ | n φ ψ | n φ ψ | n φ | n φ]; cbn; intros Γ Δ h r.
    - exact (h _ r).
    - exact (h _ r).
    - exact (g3i_weaken r _ (ctx_incl_cons φ h)).
    - exact (g3i_weaken (fst r) _ h, g3i_weaken (snd r) _ h).
    - destruct r as [r | r].
      + exact (inl (g3i_weaken r _ h)).
      + exact (inr (g3i_weaken r _ h)).
    - exact (g3i_weaken r _ (ctx_incl_shift h)).
    - exact (r.1; g3i_weaken r.2 _ h).
  Defined. (* data: the weakened premises are the result *)

  Context `{Funext}.

  Lemma rdata_subst {n : nat} (A : form Sg n) {Γ : list (form Sg n)} {n' : nat}
    (σ : Fin n -> term Sg n') (r : rdata Γ A) : rdata (ctx_subst Γ σ) (fsubst A σ).
  Proof.
    revert Γ n' σ r.
    destruct A as [n | n P ts | n φ ψ | n φ ψ | n φ ψ | n φ | n φ]; cbn; intros Γ n' σ r.
    - exact (inlist_map _ Γ _ r).
    - exact (inlist_map _ Γ _ r).
    - exact (g3i_subst r σ).
    - exact (g3i_subst (fst r) σ, g3i_subst (snd r) σ).
    - destruct r as [r | r].
      + exact (inl (g3i_subst r σ)).
      + exact (inr (g3i_subst r σ)).
    - exact (transport (fun Δ => g3i Δ _) (ctx_shift_fsubst Γ σ) (g3i_subst r _)).
    - exact (subst r.1 σ; transport (g3i _) (fsubst_finst φ r.1 σ) (g3i_subst r.2 σ)).
  Defined. (* data: the substituted premises are the result *)

End RightData.

Example rdata_fand {Sg : FolSig} {n : nat} (Γ : list (form Sg n)) (φ ψ : form Sg n)
  : rdata Γ (fand φ ψ) = (g3i Γ φ * g3i Γ ψ)%type
  := idpath.

(** * 4. Cut *)

Section Cut.

  Context `{Funext} {Sg : FolSig}.

  (** Cut at [A]: [Γ ⇒ A] and [A, Γ ⇒ C] give [Γ ⇒ C]. *)
  Definition CutAt {n : nat} (A : form Sg n) : Type
    := forall Γ C, g3i Γ A -> g3i (A :: Γ) C -> g3i Γ C.

  (** [t] is the shape of an immediate subformula of a formula of shape
      [s]. *)
  Definition shape_sub (t s : FormShape) : Type
    := match s with
       | sh_bot | sh_atom => Empty
       | sh_imp a b | sh_and a b | sh_or a b => (a = t) + (b = t)
       | sh_all a | sh_ex a => a = t
       end.

  (** The induction hypothesis on the cut formula: cut at every formula
      whose shape is that of an immediate subformula. *)
  Let CutBelow (s : FormShape) : Type
    := forall t, shape_sub t s -> forall n (φ : form Sg n), form_shape φ = t -> CutAt φ.

  (** The inner induction, on the right premise, where the left one
      ended in a right rule with premises [r]. *)
  Lemma cut_right (s : FormShape) (IHs : CutBelow s)
    {n : nat} {Δ : list (form Sg n)} {C : form Sg n} (e : g3i Δ C)
    : forall Γ A, form_shape A = s -> ctx_incl Δ (A :: Γ) -> rdata Γ A -> g3i Γ C.
  Proof.
    induction e as [n Δ P ts i | n Δ χ i | n Δ φ ψ e1 IH1 e2 IH2 | n Δ φ ψ χ i e IH
                   | n Δ φ ψ e IH | n Δ φ ψ e IH | n Δ φ ψ χ i e1 IH1 e2 IH2
                   | n Δ φ ψ e IH | n Δ φ ψ χ i e1 IH1 e2 IH2 | n Δ φ e IH
                   | n Δ φ χ t i e IH | n Δ φ t e IH | n Δ φ χ i e IH];
      intros Γ A hs h r.
    - destruct (h _ i) as [p | j].
      + destruct p^. exact (g3_ax P ts r).
      + exact (g3_ax P ts j).
    - destruct (h _ i) as [p | j].
      + destruct p^. exact (g3_botL r).
      + exact (g3_botL j).
    - exact (g3_andR (IH1 Γ A hs h r) (IH2 Γ A hs h r)).
    - pose (e' := IH (φ :: ψ :: Γ) A hs (ctx_incl_under φ (ctx_incl_under ψ h))
                    (rdata_weaken A (ctx_incl_trans (ctx_incl_tl ψ Γ) (ctx_incl_tl φ _)) r)).
      destruct (h _ i) as [p | j].
      + destruct p^. destruct hs.
        refine (IHs _ (inl idpath) _ φ idpath _ _ (fst r) _).
        refine (IHs _ (inr idpath) _ ψ idpath _ _ (g3i_weaken (snd r) _ (ctx_incl_tl φ Γ)) _).
        exact (g3i_weaken e' _ (ctx_incl_swap φ ψ Γ)).
      + exact (g3_andL j e').
    - exact (g3_orR1 (IH Γ A hs h r)).
    - exact (g3_orR2 (IH Γ A hs h r)).
    - pose (e1' := IH1 (φ :: Γ) A hs (ctx_incl_under φ h) (rdata_weaken A (ctx_incl_tl φ Γ) r)).
      pose (e2' := IH2 (ψ :: Γ) A hs (ctx_incl_under ψ h) (rdata_weaken A (ctx_incl_tl ψ Γ) r)).
      destruct (h _ i) as [p | j].
      + destruct p^. destruct hs. destruct r as [r | r].
        * exact (IHs _ (inl idpath) _ φ idpath _ _ r e1').
        * exact (IHs _ (inr idpath) _ ψ idpath _ _ r e2').
      + exact (g3_orL j e1' e2').
    - exact (g3_impR (IH (φ :: Γ) A hs (ctx_incl_under φ h) (rdata_weaken A (ctx_incl_tl φ Γ) r))).
    - pose (e1' := IH1 Γ A hs h r).
      pose (e2' := IH2 (ψ :: Γ) A hs (ctx_incl_under ψ h) (rdata_weaken A (ctx_incl_tl ψ Γ) r)).
      destruct (h _ i) as [p | j].
      + destruct p^. destruct hs.
        refine (IHs _ (inr idpath) _ ψ idpath _ _ _ e2').
        exact (IHs _ (inl idpath) _ φ idpath _ _ e1' r).
      + exact (g3_impL j e1' e2').
    - apply g3_allR.
      exact (IH (ctx_shift Γ) (fshift A) (shape_fsubst A _ @ hs) (ctx_incl_shift h)
               (rdata_subst A _ r)).
    - pose (e' := IH (finst φ t :: Γ) A hs (ctx_incl_under _ h)
                    (rdata_weaken A (ctx_incl_tl _ Γ) r)).
      destruct (h _ i) as [p | j].
      + destruct p^. destruct hs.
        refine (IHs _ idpath _ (finst φ t) (shape_fsubst φ _) _ _ _ e').
        exact (transport (fun Θ => g3i Θ _) (ctx_subst_shift_inst Γ t) (g3i_subst r (inst_sub t))).
      + exact (g3_allL t j e').
    - exact (g3_exR t (IH Γ A hs h r)).
    - pose (e' := IH (φ :: ctx_shift Γ) (fshift A) (shape_fsubst A _ @ hs)
                    (ctx_incl_under φ (ctx_incl_shift h))
                    (rdata_weaken (fshift A) (ctx_incl_tl φ _) (rdata_subst A _ r))).
      destruct (h _ i) as [p | j].
      + destruct p^. destruct hs. destruct r as [t r].
        exact (IHs _ idpath _ (finst φ t) (shape_fsubst φ _) _ _ r (g3i_inst t e')).
      + exact (g3_exL j e').
  Defined. (* data: the derivation of [Γ ⇒ C] is the result *)

  (** The middle induction, on the left premise. *)
  Lemma cut_left (s : FormShape) (IHs : CutBelow s)
    {n : nat} {Γ : list (form Sg n)} {A : form Sg n} (d : g3i Γ A)
    : form_shape A = s -> forall Δ C, g3i Δ C -> ctx_incl Δ (A :: Γ) -> g3i Γ C.
  Proof.
    induction d as [n Γ P ts i | n Γ χ i | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ χ i d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2
                   | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ χ t i d IH | n Γ φ t d IH | n Γ φ χ i d IH];
      intros hs Δ C e h.
    - exact (g3i_weaken e Γ (ctx_incl_trans h (ctx_incl_absorb i))).
    - exact (g3_botL i).
    - exact (cut_right s IHs e Γ _ hs h (d1, d2)).
    - refine (g3_andL i (IH hs Δ C e (ctx_incl_trans h _))).
      exact (ctx_incl_cons _ (ctx_incl_trans (ctx_incl_tl ψ Γ) (ctx_incl_tl φ _))).
    - exact (cut_right s IHs e Γ _ hs h (inl d)).
    - exact (cut_right s IHs e Γ _ hs h (inr d)).
    - exact (g3_orL i (IH1 hs Δ C e (ctx_incl_trans h (ctx_incl_cons _ (ctx_incl_tl φ Γ))))
               (IH2 hs Δ C e (ctx_incl_trans h (ctx_incl_cons _ (ctx_incl_tl ψ Γ))))).
    - exact (cut_right s IHs e Γ _ hs h d).
    - exact (g3_impL i d1 (IH2 hs Δ C e (ctx_incl_trans h (ctx_incl_cons _ (ctx_incl_tl ψ Γ))))).
    - exact (cut_right s IHs e Γ _ hs h d).
    - exact (g3_allL t i (IH hs Δ C e (ctx_incl_trans h (ctx_incl_cons _ (ctx_incl_tl _ Γ))))).
    - exact (cut_right s IHs e Γ (fex φ) hs h (t; d)).
    - refine (g3_exL i (IH (shape_fsubst χ _ @ hs) _ _ (g3i_shift e) _)).
      exact (ctx_incl_trans (ctx_incl_shift h) (ctx_incl_cons _ (ctx_incl_tl φ _))).
  Defined. (* data: the derivation of [Γ ⇒ C] is the result *)

  Theorem g3i_cut_shape (s : FormShape)
    : forall n (A : form Sg n), form_shape A = s -> CutAt A.
  Proof.
    induction s as [| | a IHa b IHb | a IHa b IHb | a IHa b IHb | a IHa | a IHa];
      intros n A hs Γ C d e; refine (cut_left _ _ d hs _ _ e (fun x k => k));
      intros t ht; cbn in ht.
    1, 2: destruct ht.
    1, 2, 3: destruct ht as [p | p]; destruct p; assumption.
    1, 2: destruct ht; assumption.
  Defined. (* data: the derivation of [Γ ⇒ C] is the result *)

  (** Cut is admissible (Pfenning, Lecture 10, Theorem 1). *)
  Theorem g3i_cut {n : nat} {Γ : list (form Sg n)} {φ χ : form Sg n}
    (d : g3i Γ φ) (e : g3i (φ :: Γ) χ) : g3i Γ χ.
  Proof.
    exact (g3i_cut_shape _ n φ idpath Γ χ d e).
  Defined. (* data: the derivation of [Γ ⇒ χ] is the result *)

End Cut.

Example shape_sub_imp (a b : FormShape) : shape_sub b (sh_imp a b) := inr idpath.

(** * 5. From natural deduction to G3 *)

Section NdG3.

  Context `{Funext} {Sg : FolSig}.

  (** Introductions are right rules; an elimination is a cut against a
      left rule (Pfenning, Lecture 10, Theorem 2). *)
  Theorem nd_g3i {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (d : nd intu Γ φ)
    : g3i Γ φ.
  Proof.
    induction d as [n Γ φ i | n Γ φ ψ d IH | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ d IH | n Γ φ ψ d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ d1 IH1 d2 IH2 d3 IH3
                   | n Γ φ d IH | n Γ φ t d IH | n Γ φ t d IH | n Γ φ ψ d1 IH1 d2 IH2
                   | n Γ φ ψ p].
    - exact (g3i_id φ Γ i).
    - exact (g3_impR IH).
    - refine (g3i_cut IH1 (g3_impL (inlist_here _ _) (g3i_weaken IH2 _ (ctx_incl_tl _ Γ)) _)).
      exact (g3i_id ψ _ (inlist_here _ _)).
    - exact (g3i_cut IH (g3_botL (inlist_here _ _))).
    - exact (g3_andR IH1 IH2).
    - exact (g3i_cut IH (g3_andL (inlist_here _ _) (g3i_id φ _ (inlist_here _ _)))).
    - refine (g3i_cut IH (g3_andL (inlist_here _ _) (g3i_id ψ _ _))).
      exact (inlist_there φ (inlist_here _ _)).
    - exact (g3_orR1 IH).
    - exact (g3_orR2 IH).
    - refine (g3i_cut IH1 (g3_orL (inlist_here _ _) _ _)).
      + exact (g3i_weaken IH2 _ (ctx_incl_cons φ (ctx_incl_tl _ Γ))).
      + exact (g3i_weaken IH3 _ (ctx_incl_cons ψ (ctx_incl_tl _ Γ))).
    - exact (g3_allR IH).
    - exact (g3i_cut IH (g3_allL t (inlist_here _ _) (g3i_id _ _ (inlist_here _ _)))).
    - exact (g3_exR t IH).
    - refine (g3i_cut IH1 (g3_exL (inlist_here _ _) _)).
      exact (g3i_weaken IH2 _ (ctx_incl_cons φ (ctx_incl_tl _ _))).
    - contradiction (transport (fun m => match m with intu => Unit | clas => Empty end) p tt).
  Defined. (* data: the sequent derivation is the result *)

  (** Intuitionistic natural deduction and G3 derive the same sequents. *)
  Corollary nd_iff_g3i {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
    : iff (nd intu Γ φ) (g3i Γ φ).
  Proof.
    exact (nd_g3i, g3i_nd).
  Defined. (* data: both translations are results *)

End NdG3.

(** [∀x. ∃y. R x y → ∀x. ∃y. R x y], from natural deduction to G3. *)
Example g3i_rel_total_self `{Funext} : g3i nil (fimp rel_total rel_total)
  := nd_g3i (nd_rel_total_self intu).
