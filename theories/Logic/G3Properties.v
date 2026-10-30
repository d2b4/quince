(** What cut-free sequent derivations show about provability: from no
    hypotheses, or only atomic ones, a derivation ends in a right rule,
    since every left rule and [⊥L] needs a compound hypothesis or [⊥].
    So nothing derives [⊥] (consistency), a derivation of [φ ∨ ψ]
    derives [φ] or [ψ] (the disjunction property), one of [∃x. φ]
    derives an instance [φ[t]] (the existence property), and excluded
    middle at an atom has no derivation. Derivations are data, so these
    give a sum or a Σ-type, with no truncation. Through [nd_g3i] the
    same holds for intuitionistic natural deduction, where classical
    natural deduction derives excluded middle.

    Every sequent of a derivation is made of subformulas, instances and
    shifts of the end sequent's formulas (the subformula property): a
    predicate closed under those holds of every sequent above one where
    it holds ([g3i_subformula]). Quantifier-free formulas are the worked
    case.

    Original, following Pfenning, "Lecture notes on sequent calculus",
    15-317 Constructive Logic, Lecture 9 (Carnegie Mellon, 3 October
    2017), p. L9.6: section 3 (the subformula property), Theorem 1
    (consistency), Theorem 2 (the disjunction property) and Theorem 3
    (failure of excluded middle). Those notes are propositional; the
    existence property and the quantifier cases are this file's.

    Contents:
    1. Derivations from atomic hypotheses end in a right rule
    2. Consistency, disjunction and existence
    3. The subformula property

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, SequentG3,
    CutAdmissible, HeytingSemantics; TypeTheory Binding, Substitution;
    Hierarchy FinSets, List, ListLength; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction SequentG3 CutAdmissible
  HeytingSemantics.

Local Open Scope list_scope.

(** * 1. Derivations from atomic hypotheses end in a right rule *)

Section AtomicHyps.

  Context {Sg : FolSig}.

  Definition is_atom {n : nat} (φ : form Sg n) : Type
    := match φ with
       | @fatom _ _ _ _ => Unit
       | _ => Empty
       end.

  (** Every hypothesis is atomic, so no left rule applies. *)
  Definition ctx_atoms {n : nat} (Γ : list (form Sg n)) : Type
    := forall φ, InList φ Γ -> is_atom φ.

  Definition ctx_atoms_nil {n : nat} : ctx_atoms (n := n) nil := fun _ i => Empty_rec i.

  Theorem g3i_atoms_rdata {n : nat} {Γ : list (form Sg n)} {χ : form Sg n}
    (d : g3i Γ χ) (hΓ : ctx_atoms Γ) : rdata Γ χ.
  Proof.
    destruct d as [n Γ P ts i | n Γ χ i | n Γ φ ψ d1 d2 | n Γ φ ψ χ i d
                  | n Γ φ ψ d | n Γ φ ψ d | n Γ φ ψ χ i d1 d2
                  | n Γ φ ψ d | n Γ φ ψ χ i d1 d2 | n Γ φ d
                  | n Γ φ χ t i d | n Γ φ t d | n Γ φ χ i d];
      try exact (Empty_rec (hΓ _ i)).
    - exact i.
    - exact (d1, d2).
    - exact (inl d).
    - exact (inr d).
    - exact d.
    - exact d.
    - exact (t; d).
  Defined. (* data: the right rule's premises are the result *)

End AtomicHyps.

Example is_atom_rel {n : nat} (x y : Fin n) : is_atom (rel_atom x y) = Unit := idpath.

(** * 2. Consistency, disjunction and existence *)

Section Properties.

  Context {Sg : FolSig}.

  (** Nothing derives [⊥] (Pfenning, Lecture 9, Theorem 1). *)
  Theorem g3i_consistent {n : nat} : g3i (Sg := Sg) (n := n) nil fbot -> Empty.
  Proof.
    intro d. exact (g3i_atoms_rdata d ctx_atoms_nil).
  Defined. (* data: a function into [Empty] *)

  (** The disjunction property (Pfenning, Lecture 9, Theorem 2). *)
  Theorem g3i_disjunction {n : nat} {φ ψ : form Sg n}
    : g3i nil (forr φ ψ) -> g3i nil φ + g3i nil ψ.
  Proof.
    intro d. exact (g3i_atoms_rdata d ctx_atoms_nil).
  Defined. (* data: the chosen disjunct and its derivation are the result *)

  (** The existence property: a witness term and a derivation of the
      instance. *)
  Theorem g3i_existence {n : nat} {φ : form Sg (S n)}
    : g3i nil (fex φ) -> {t : term Sg n & g3i nil (finst φ t)}.
  Proof.
    intro d. exact (g3i_atoms_rdata d ctx_atoms_nil).
  Defined. (* data: the witness and its derivation are the result *)

  (** Excluded middle at an atom has no derivation (Pfenning, Lecture 9,
      Theorem 3). From [P] alone only [P] follows, and not [⊥]. *)
  Theorem g3i_no_lem {n : nat} (P : fol_pred Sg) (ts : Fin (fol_pred_arity P) -> term Sg n)
    : g3i nil (forr (fatom P ts) (fneg (fatom P ts))) -> Empty.
  Proof.
    intro d. destruct (g3i_disjunction d) as [d1 | d2].
    - exact (g3i_atoms_rdata d1 ctx_atoms_nil).
    - refine (_ (g3i_atoms_rdata (g3i_atoms_rdata d2 ctx_atoms_nil) _)); cbn.
      + intros [p | e].
        * exact (transport is_atom p tt).
        * exact e.
      + intros φ [p | e].
        * exact (transport is_atom p tt).
        * destruct e.
  Defined. (* data: a function into [Empty] *)

  Context `{Funext}.

  Corollary nd_consistent {n : nat} : nd (Sg := Sg) (n := n) intu nil fbot -> Empty.
  Proof.
    intro d. exact (g3i_consistent (nd_g3i d)).
  Defined. (* data: a function into [Empty] *)

  Corollary nd_disjunction {n : nat} {φ ψ : form Sg n}
    : nd intu nil (forr φ ψ) -> nd intu nil φ + nd intu nil ψ.
  Proof.
    intro d. destruct (g3i_disjunction (nd_g3i d)) as [d1 | d2].
    - exact (inl (g3i_nd d1)).
    - exact (inr (g3i_nd d2)).
  Defined. (* data: the chosen disjunct and its deduction are the result *)

  Corollary nd_existence {n : nat} {φ : form Sg (S n)}
    : nd intu nil (fex φ) -> {t : term Sg n & nd intu nil (finst φ t)}.
  Proof.
    intro d. destruct (g3i_existence (nd_g3i d)) as [t e].
    exact (t; g3i_nd e).
  Defined. (* data: the witness and its deduction are the result *)

  Corollary nd_no_lem {n : nat} (P : fol_pred Sg) (ts : Fin (fol_pred_arity P) -> term Sg n)
    : nd intu nil (forr (fatom P ts) (fneg (fatom P ts))) -> Empty.
  Proof.
    intro d. exact (g3i_no_lem P ts (nd_g3i d)).
  Defined. (* data: a function into [Empty] *)

End Properties.

(** The disjunction property computes: from a derivation by [∨R1] of
    [(R x y → R x y) ∨ ⊥] it returns the left disjunct's derivation. *)
Example g3i_disjunction_left
  : g3i_disjunction (g3_orR1 (ψ := fbot) (g3_impR (g3_ax _ _ (inlist_here _ nil))))
    = inl (g3_impR (g3_ax _ _ (inlist_here (rel_atom (n := 2) var0 var1) nil)))
  := idpath.

(** * 3. The subformula property *)

Section Subformula.

  Context {Sg : FolSig}.

  (** A predicate on formulas closed under immediate subformulas, the
      instances and bodies of quantified formulas, and shifting. *)
  Record SubformulaClosed (P : forall n, form Sg n -> Type) := {
    sfc_imp : forall n (φ ψ : form Sg n), P n (fimp φ ψ) -> P n φ * P n ψ;
    sfc_and : forall n (φ ψ : form Sg n), P n (fand φ ψ) -> P n φ * P n ψ;
    sfc_or : forall n (φ ψ : form Sg n), P n (forr φ ψ) -> P n φ * P n ψ;
    sfc_all : forall n (φ : form Sg (S n)) (t : term Sg n), P n (fall φ) -> P n (finst φ t);
    sfc_ex : forall n (φ : form Sg (S n)) (t : term Sg n), P n (fex φ) -> P n (finst φ t);
    sfc_all_body : forall n (φ : form Sg (S n)), P n (fall φ) -> P (S n) φ;
    sfc_ex_body : forall n (φ : form Sg (S n)), P n (fex φ) -> P (S n) φ;
    sfc_shift : forall n (φ : form Sg n), P n φ -> P (S n) (fshift φ)
  }.

  Arguments sfc_imp {P} _ {n φ ψ} _.
  Arguments sfc_and {P} _ {n φ ψ} _.
  Arguments sfc_or {P} _ {n φ ψ} _.
  Arguments sfc_all {P} _ {n φ} t _.
  Arguments sfc_ex {P} _ {n φ} t _.
  Arguments sfc_all_body {P} _ {n φ} _.
  Arguments sfc_ex_body {P} _ {n φ} _.
  Arguments sfc_shift {P} _ {n φ} _.

  (** [P] holds of every formula of the sequent [Γ ⇒ χ]. *)
  Definition seq_all (P : forall n, form Sg n -> Type) {n : nat} (Γ : list (form Sg n))
    (χ : form Sg n) : Type
    := (forall φ, InList φ Γ -> P n φ) * P n χ.

  (** [P] holds of every formula of every sequent of the derivation. *)
  Fixpoint g3i_all (P : forall n, form Sg n -> Type) {n : nat} {Γ : list (form Sg n)}
    {χ : form Sg n} (d : g3i Γ χ) : Type
    := seq_all P Γ χ
       * match d with
         | g3_ax _ _ _ _ _ | g3_botL _ _ _ _ => Unit
         | g3_andR _ _ _ _ d1 d2 | g3_orL _ _ _ _ _ _ d1 d2
         | g3_impL _ _ _ _ _ _ d1 d2 => g3i_all P d1 * g3i_all P d2
         | g3_andL _ _ _ _ _ _ d | g3_orR1 _ _ _ _ d | g3_orR2 _ _ _ _ d
         | g3_impR _ _ _ _ d | g3_allR _ _ _ d | g3_allL _ _ _ _ _ _ d
         | g3_exR _ _ _ _ d | g3_exL _ _ _ _ _ d => g3i_all P d
         end.

  Lemma ctx_all_cons {P : forall n, form Sg n -> Type} {n : nat} {φ : form Sg n}
    {Γ : list (form Sg n)} (hφ : P n φ) (hΓ : forall ψ, InList ψ Γ -> P n ψ)
    : forall ψ, InList ψ (φ :: Γ) -> P n ψ.
  Proof.
    intros ψ [p | i].
    - exact (transport (P n) p hφ).
    - exact (hΓ ψ i).
  Defined. (* data: the predicate's witnesses are the result *)

  Lemma ctx_all_shift {P : forall n, form Sg n -> Type} (hP : SubformulaClosed P) {n : nat}
    {Γ : list (form Sg n)} (hΓ : forall ψ, InList ψ Γ -> P n ψ)
    : forall ψ, InList ψ (ctx_shift Γ) -> P (S n) ψ.
  Proof.
    intros ψ i. destruct (inlist_map' fshift Γ ψ i) as [φ [p j]].
    exact (transport (P (S n)) p (sfc_shift hP (hΓ φ j))).
  Defined. (* data: the predicate's witnesses are the result *)

  (** The subformula property: a closed predicate holding of the end
      sequent holds of every sequent of the derivation. *)
  Theorem g3i_subformula {P : forall n, form Sg n -> Type} (hP : SubformulaClosed P)
    {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : g3i Γ χ)
    : seq_all P Γ χ -> g3i_all P d.
  Proof.
    induction d as [n Γ P' ts i | n Γ χ i | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ χ i d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2
                   | n Γ φ ψ d IH | n Γ φ ψ χ i d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ χ t i d IH | n Γ φ t d IH | n Γ φ χ i d IH];
      intros [hΓ hχ]; refine ((hΓ, hχ), _); cbn.
    - exact tt.
    - exact tt.
    - exact (IH1 (hΓ, fst (sfc_and hP hχ)), IH2 (hΓ, snd (sfc_and hP hχ))).
    - pose (h := sfc_and hP (hΓ _ i)).
      exact (IH (ctx_all_cons (fst h) (ctx_all_cons (snd h) hΓ), hχ)).
    - exact (IH (hΓ, fst (sfc_or hP hχ))).
    - exact (IH (hΓ, snd (sfc_or hP hχ))).
    - pose (h := sfc_or hP (hΓ _ i)).
      exact (IH1 (ctx_all_cons (fst h) hΓ, hχ), IH2 (ctx_all_cons (snd h) hΓ, hχ)).
    - exact (IH (ctx_all_cons (fst (sfc_imp hP hχ)) hΓ, snd (sfc_imp hP hχ))).
    - pose (h := sfc_imp hP (hΓ _ i)).
      exact (IH1 (hΓ, fst h), IH2 (ctx_all_cons (snd h) hΓ, hχ)).
    - exact (IH (ctx_all_shift hP hΓ, sfc_all_body hP hχ)).
    - exact (IH (ctx_all_cons (sfc_all hP t (hΓ _ i)) hΓ, hχ)).
    - exact (IH (hΓ, sfc_ex hP t hχ)).
    - exact (IH (ctx_all_cons (sfc_ex_body hP (hΓ _ i)) (ctx_all_shift hP hΓ),
                 sfc_shift hP hχ)).
  Defined. (* data: the predicate's witnesses on every sequent are the result *)

  (** The worked case: quantifier-free formulas. *)
  Lemma qfree_fsubst {m : nat} (φ : form Sg m) {n : nat} (σ : Fin m -> term Sg n)
    : qfree φ -> qfree (fsubst φ σ).
  Proof.
    revert n σ.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intros n σ; cbn.
    1, 2: exact idmap.
    1, 2, 3: intros [h k]; exact (IHφ _ σ h, IHψ _ σ k).
    1, 2: exact idmap.
  Defined. (* data: the witness is the result *)

  Definition qfree_closed : SubformulaClosed (fun n φ => qfree (Sg := Sg) (n := n) φ).
  Proof.
    srapply Build_SubformulaClosed; cbn.
    1, 2, 3: exact (fun _ _ _ h => h).
    1, 2: intros n φ t h; destruct h.
    1, 2: intros n φ h; destruct h.
    intros n φ. exact (qfree_fsubst φ _).
  Defined. (* data: a record of functions *)

  (** A derivation of a quantifier-free sequent has only quantifier-free
      sequents, so it uses no quantifier rule. *)
  Corollary g3i_qfree {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : g3i Γ χ)
    (hΓ : forall φ, InList φ Γ -> qfree φ) (hχ : qfree χ)
    : g3i_all (fun n φ => qfree φ) d.
  Proof.
    exact (g3i_subformula qfree_closed d (hΓ, hχ)).
  Defined. (* data: the witnesses are the result *)

End Subformula.

Example g3i_all_botL {Sg : FolSig} (P : forall n, form Sg n -> Type) {n : nat} (χ : form Sg n)
  : g3i_all P (g3_botL (χ := χ) (inlist_here fbot nil)) = (seq_all P (fbot :: nil) χ * Unit)%type
  := idpath.
