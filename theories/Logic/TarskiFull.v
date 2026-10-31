(** Completeness of classical natural deduction for Tarski semantics
    over the whole language, under excluded middle. In a standard
    structure, excluded middle makes every formula satisfied exactly
    when its translation [ggn] into the [→, ∧, ∀, ⊥] fragment is
    (Lemma 22); so a valid sequent has a valid translation, which the
    completeness of [TarskiOpen] derives, and [ggn_clas_back] returns
    the derivation to the sequent (Lemma 21). Excluded middle also
    makes every structure classical and classical derivability stable,
    so validity is the library's [TValid] (Theorem 24).

    The paper translates with the de Morgan translation; [ggn], the
    fragment's Gödel-Gentzen translation, serves the same end, its
    atoms doubly negated, which excluded middle removes.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory
    (extended version)", arXiv 2006.04399v2, section 3.2, Lemma 21
    (p. 11), Lemma 22, Corollary 23 and Theorem 24 (p. 12), for finite
    contexts at any scope.

    Contents:
    1. The translation and substitution
    2. Satisfaction of the translation
    3. Completeness for the whole language

    Layer: Logic.
    Dependencies: Logic Syntax, Fragments, NaturalDeduction,
    KripkeComplete, KripkeStability, NegativeFragment, TarskiModel,
    TarskiSound, HenkinSig, FormEnum, SyntacticModel, TarskiComplete,
    TarskiOpen; Combinatorics Maybe; TypeTheory Binding; Hierarchy
    FinSets, FinSnoc, List, ListLength; HoTT Basics, Types, Truncations.Core,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets FinSnoc List ListLength.
From Quince.Combinatorics Require Import Maybe.
From Quince.TypeTheory Require Import Binding.
From Quince.Logic Require Import Syntax Fragments NaturalDeduction KripkeModel KripkeComplete
  KripkeStability NegativeFragment TarskiModel TarskiSound HenkinSig FormEnum SyntacticModel
  TarskiComplete TarskiOpen.

Local Open Scope list_scope.

Section TarskiFull.

  Context `{Funext} {Sg : FolSig}.

  (** * 1. The translation and substitution *)

  Lemma ggn_fsubst {m : nat} (φ : form Sg m) {n : nat} (σ : Fin m -> term Sg n)
    : ggn (fsubst φ σ) = fsubst (ggn φ) σ.
  Proof.
    revert n σ.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intros n σ; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 fimp (IHφ _ _) (IHψ _ _)).
    - exact (ap011 fand (IHφ _ _) (IHψ _ _)).
    - exact (ap (fun χ => fneg χ) (ap011 fand (ap fneg (IHφ _ _)) (ap fneg (IHψ _ _)))).
    - exact (ap fall (IH _ _)).
    - exact (ap (fun χ => fneg (fall (fneg χ))) (IH _ _)).
  Qed.

  Lemma ggn_ctx_shift {n : nat} (Γ : list (form Sg n))
    : list_map ggn (ctx_shift Γ) = ctx_shift (list_map ggn Γ).
  Proof.
    induction Γ as [|ψ Γ IH].
    - reflexivity.
    - exact (ap011 cons (ggn_fsubst ψ _) IH).
  Qed.

  (** * 2. Satisfaction of the translation *)

  Lemma ishprop_tsat {D : Type} (M : TarskiStructure Sg D) (A : HProp) {n : nat}
    (φ : form Sg n) (ρ : Fin n -> D) : IsHProp (tsat M A φ ρ).
  Proof.
    revert ρ. induction φ; intro ρ; cbn; exact _.
  Qed.

  Context `{ExcludedMiddle}.

  (** Lemma 22, for [ggn] and standard structures. *)
  Lemma tsat_ggn {D : Type} (M : TarskiStructure Sg D) (A : HProp) (hS : A -> Empty)
    {n : nat} (φ : form Sg n) (ρ : Fin n -> D)
    : (tsat M A (ggn φ) ρ -> tsat M A φ ρ) * (tsat M A φ ρ -> tsat M A (ggn φ) ρ).
  Proof.
    revert ρ.
    induction φ as [n | n P ts | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ
                   | n φ IH | n φ IH]; intro ρ; cbn.
    - exact (idmap, idmap).
    - split.
      + intro k. destruct (LEM (spred M P (fun i => teval M A (ts i) ρ)) _) as [p | np].
        * exact p.
        * exact (Empty_rec (hS (k (fun p => Empty_rec (np p))))).
      + exact (fun p k => k p).
    - exact (fun f a => fst (IHψ ρ) (f (snd (IHφ ρ) a)),
             fun f a => snd (IHψ ρ) (f (fst (IHφ ρ) a))).
    - exact (fun c => (fst (IHφ ρ) (fst c), fst (IHψ ρ) (snd c)),
             fun c => (snd (IHφ ρ) (fst c), snd (IHψ ρ) (snd c))).
    - split.
      + intro k. destruct (LEM (hor (tsat M A φ ρ) (tsat M A ψ ρ)) _) as [ab | on].
        * exact ab.
        * apply Empty_rec, hS, k. split.
          -- intro a. exact (Empty_rec (on (tr (inl (fst (IHφ ρ) a))))).
          -- intro b. exact (Empty_rec (on (tr (inr (fst (IHψ ρ) b))))).
      + intros ab [na nb]. strip_truncations. destruct ab as [a | b].
        * exact (na (snd (IHφ ρ) a)).
        * exact (nb (snd (IHψ ρ) b)).
    - exact (fun f d => fst (IH _) (f d), fun f d => snd (IH _) (f d)).
    - split.
      + intro k. destruct (LEM (hexists (fun d => tsat M A φ (fin_snoc ρ d))) _) as [e | ne].
        * exact e.
        * apply Empty_rec, hS, k. intros d a. exact (Empty_rec (ne (tr (d; fst (IH _) a)))).
      + intros e k. strip_truncations. destruct e as [d a]. exact (k d (snd (IH _) a)).
  Qed.

  (** Every structure is classical. *)
  Lemma isclassical_lem {D : Type} (M : TarskiStructure Sg D) (A : HProp)
    : IsClassicalStructure M A.
  Proof.
    intros n φ ψ ρ f. pose proof (ishprop_tsat M A φ ρ).
    destruct (LEM (tsat M A φ ρ) _) as [a | na].
    - exact a.
    - apply f. intro a. exact (Empty_rec (na a)).
  Qed.

  (** Classical derivability is stable. *)
  Lemma stable_clas_lem : StableClas (Sg := Sg).
  Proof.
    intros n Γ φ nn. destruct (LEM (merely (nd clas Γ φ)) _) as [d | nd0].
    - exact d.
    - exact (Empty_rec (nn nd0)).
  Qed.

  Lemma tvalid_tvalidsf {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (v : TValid Γ φ)
    : TValidSF Γ φ.
  Proof.
    intros D M A _ hS _. exact (v D M A hS (isclassical_lem M A)).
  Qed.

  (** Corollary 23. *)
  Lemma tvalidsf_ggn {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (v : TValidSF Γ φ)
    : TValidSF (list_map ggn Γ) (ggn φ).
  Proof.
    intros D M A d hS hC ρ c. apply (snd (tsat_ggn M A hS φ ρ)).
    apply (v D M A d hS hC ρ). intros ψ i.
    apply (fst (tsat_ggn M A hS ψ ρ)). exact (c _ (inlist_map ggn Γ ψ i)).
  Qed.

  (** * 3. Completeness for the whole language *)

  Context (fe : nat -> maybe (fol_func Sg)) (pe : nat -> maybe (fol_pred Sg))
    (hfe : forall f, Hits fe f) (hpe : forall P, Hits pe P).

  Theorem tarski_complete_full_sf {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
    (v : TValidSF Γ φ) : merely (nd clas (ctx_shift Γ) (fshift φ)).
  Proof.
    pose proof (tarski_complete_std_stable_open fe pe hfe hpe stable_clas_lem
                  (ggn_ctx_neg_fragment Γ) (ggn_neg_fragment φ) (tvalidsf_ggn v)) as d.
    strip_truncations. apply tr, ggn_clas_back.
    refine (transport (fun Θ => nd clas Θ _) (ggn_ctx_shift Γ)^ _).
    exact (transport (nd clas _) (ggn_fsubst φ _)^ d).
  Qed.

  (** Theorem 24, for finite contexts at any scope. *)
  Theorem tarski_complete_full {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
    (v : TValid Γ φ) : merely (nd clas (ctx_shift Γ) (fshift φ)).
  Proof.
    exact (tarski_complete_full_sf (tvalid_tvalidsf v)).
  Qed.

  Theorem tarski_complete_full_succ {n : nat} {Γ : list (form Sg (S n))} {φ : form Sg (S n)}
    (v : TValid Γ φ) : merely (nd clas Γ φ).
  Proof.
    pose proof (tarski_complete_full v) as d.
    strip_truncations. exact (tr (nd_unshift clas (tvar var0) d)).
  Qed.

End TarskiFull.
