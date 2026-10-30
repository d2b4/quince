(** Soundness of classical natural deduction for Tarski structures,
    and what completeness for standard structures costs. A derivation
    is satisfied by every exploding structure that satisfies Peirce's
    law (a classical structure), by soundness for the one-world Kripke
    model of [Logic/TarskiModel] with Peirce's law forced. Completeness
    for standard structures in the [→, ∧, ∀, ⊥] fragment makes classical
    natural deduction stable for every formula: [Γ, ¬φ] translated by
    [ggn] has no standard model once [¬¬Γ ⊢c φ], and the translation is
    classically equivalent to its source. For theories, completeness for
    every theory proves excluded middle, and for every enumerable theory
    Markov's principle, through the theory holding [⊥] when a
    proposition does, as in [Logic/KripkeStability].

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Fact 10 (p. 7), Fact 14 (p. 9; the
    half from completeness to stability) and Theorem 15 (2)-(3) (p. 10;
    the halves from completeness to [MP] and [EM]). There the language
    is the [→, ∀, ⊥] fragment and [⊥] is read as the empty proposition;
    here soundness covers the whole language, for every exploding
    reading of [⊥]. The converse halves need model existence (Theorem
    12, Fact 13), which is not here.

    Contents:
    1. Soundness
    2. Completeness gives stability
    3. Theories

    Layer: Logic.
    Dependencies: Logic Syntax, Fragments, NaturalDeduction, NdNegation,
    NegativeTranslation, Glivenko, G3Properties, KripkeModel,
    KripkeSound, KripkeComplete, NegativeFragment, KripkeStability,
    TarskiModel; Hierarchy FinSets, List, ListLength; HoTT Basics,
    Types, Truncations.Core, Spaces.Nat.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.Logic Require Import Syntax Fragments NaturalDeduction NdNegation NegativeTranslation
  Glivenko G3Properties KripkeModel KripkeSound KripkeComplete NegativeFragment KripkeStability
  TarskiModel.

Local Open Scope list_scope.

Section TarskiSound.

  Context `{Funext} {Sg : FolSig}.

  (** * 1. Soundness *)

  Definition IsClassicalStructure {D : Type} (M : TarskiStructure Sg D) (A : HProp) : Type
    := forall (n : nat) (φ ψ : form Sg n) (ρ : Fin n -> D),
         tsat M A (fimp (fimp (fimp φ ψ) φ) φ) ρ.

  Example isclassical_unfold {D : Type} (M : TarskiStructure Sg D) (A : HProp)
    : IsClassicalStructure M A
      = forall n (φ ψ : form Sg n) ρ, ((tsat M A φ ρ -> tsat M A ψ ρ) -> tsat M A φ ρ) -> tsat M A φ ρ
    := idpath.

  Lemma standard_texploding {D : Type} (M : TarskiStructure Sg D) (A : HProp) (hS : A -> Empty)
    : TExploding M A.
  Proof.
    intros m φ ρ a. exact (Empty_rec (hS a)).
  Qed.

  (** Fact 10, for every exploding reading of [⊥]. *)
  Theorem tarski_sound {D : Type} (M : TarskiStructure Sg D) (A : HProp) (hE : TExploding M A)
    (hC : IsClassicalStructure M A) {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
    (d : nd clas Γ φ) (ρ : Fin n -> D) (c : forall ψ, InList ψ Γ -> tsat M A ψ ρ)
    : tsat M A φ ρ.
  Proof.
    apply (snd (tsat_kforce M A hE φ ρ)).
    refine (kripke_sound_mode (tarski_kripke M A) _ _ d tt ρ
              (fun ψ i => fst (tsat_kforce M A hE ψ ρ) (c ψ i))).
    - intros m ψ [] σ b. exact (fst (tsat_kforce M A hE ψ σ) (hE m ψ σ b)).
    - intros _ m ψ χ [] σ. exact (fst (tsat_kforce M A hE _ σ) (hC m ψ χ σ)).
  Qed.

  (** Intuitionistic derivations need no Peirce's law. *)
  Theorem tarski_sound_intu {D : Type} (M : TarskiStructure Sg D) (A : HProp)
    (hE : TExploding M A) {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
    (d : nd intu Γ φ) (ρ : Fin n -> D) (c : forall ψ, InList ψ Γ -> tsat M A ψ ρ)
    : tsat M A φ ρ.
  Proof.
    apply (snd (tsat_kforce M A hE φ ρ)).
    refine (kripke_sound (tarski_kripke M A) _ d tt ρ
              (fun ψ i => fst (tsat_kforce M A hE ψ ρ) (c ψ i))).
    intros m ψ [] σ b. exact (fst (tsat_kforce M A hE ψ σ) (hE m ψ σ b)).
  Qed.

  (** * 2. Completeness gives stability *)

  (** Satisfied by every standard classical structure wherever the
      context is. *)
  Definition TValid {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) : Type
    := forall (D : Type) (M : TarskiStructure Sg D) (A : HProp),
         (A -> Empty) -> IsClassicalStructure M A ->
         forall ρ : Fin n -> D, (forall ψ, InList ψ Γ -> tsat M A ψ ρ) -> tsat M A φ ρ.

  Example tvalid_ax {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) : TValid (φ :: Γ) φ
    := fun D M A hS hC ρ c => c φ (inlist_here _ _).

  Lemma nd_tvalid {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (d : nd clas Γ φ)
    : TValid Γ φ.
  Proof.
    intros D M A hS hC. exact (tarski_sound M A (standard_texploding M A hS) hC d).
  Qed.

  (** Classical natural deduction does not derive [⊥]. *)
  Lemma nd_clas_consistent {n : nat} (d : nd clas (@nil (form Sg n)) fbot) : Empty.
  Proof.
    exact (nd_consistent (fst (gg_correct nil fbot) d)).
  Qed.

  Theorem ggn_equiv_clas {n : nat} (φ : form Sg n) (Γ : list (form Sg n))
    : nd clas Γ (fimp φ (ggn φ)) * nd clas Γ (fimp (ggn φ) φ).
  Proof.
    exact (nd_comp _ (fst (gg_equiv_clas φ Γ)) (nd_intu_clas (fst (ggn_gg φ Γ))),
           nd_comp _ (nd_intu_clas (snd (ggn_gg φ Γ))) (snd (gg_equiv_clas φ Γ))).
  Defined. (* data: two derivations *)

  Lemma ggn_clas_back {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
    (d : nd clas (list_map ggn Γ) (ggn φ)) : nd clas Γ φ.
  Proof.
    refine (nd_impE (snd (ggn_equiv_clas φ Γ)) (nd_ctx_cut clas Γ _ _ d)).
    exact (nd_ctx_map clas Γ ggn (fun χ => fst (ggn_equiv_clas χ Γ))).
  Defined. (* data: a derivation *)

  (** Completeness for standard structures, in the fragment. *)
  Definition TarskiCompleteStd : Type
    := forall (n : nat) (Γ : list (form Sg n)) (φ : form Sg n),
         (forall ψ, InList ψ Γ -> neg_fragment ψ) -> neg_fragment φ ->
         TValid Γ φ -> merely (nd clas Γ φ).

  (** Fact 14, from completeness to stability. *)
  Theorem tarski_complete_stable_clas (hc : TarskiCompleteStd) : StableClas (Sg := Sg).
  Proof.
    intros n Γ φ nn.
    assert (v : TValid (list_map ggn (fneg φ :: Γ)) fbot).
    { intros D M A hS hC ρ c. apply Empty_rec, nn. intro d. strip_truncations.
      apply hS. refine (c _ (inlist_here _ _) _).
      exact (tarski_sound M A (standard_texploding M A hS) hC
               (nd_intu_clas (fst (ggn_correct Γ φ) d)) ρ (fun ψ i => c ψ (inr i))). }
    pose proof (hc n _ fbot (ggn_ctx_neg_fragment _) tt v) as d. strip_truncations.
    apply tr, nd_dne, nd_impI. exact (ggn_clas_back (fneg φ :: Γ) fbot d).
  Qed.

  (** * 3. Theories *)

  (** Satisfied by every standard classical structure wherever the
      whole closed theory is. *)
  Definition TValidT (T : form Sg 0 -> Type) (φ : form Sg 0) : Type
    := forall (D : Type) (M : TarskiStructure Sg D) (A : HProp),
         (A -> Empty) -> IsClassicalStructure M A ->
         forall ρ : Fin 0 -> D, (forall ψ, T ψ -> tsat M A ψ ρ) -> tsat M A φ ρ.

  Example tvalidt_mem (T : form Sg 0 -> Type) (φ : form Sg 0) (t : T φ) : TValidT T φ
    := fun D M A hS hC ρ c => c φ t.

  (** Classically derivable from finitely many members. *)
  Definition NdcTheory {n : nat} (T : form Sg n -> Type) (φ : form Sg n) : Type
    := {Γ : list (form Sg n) & (forall ψ, InList ψ Γ -> T ψ) * nd clas Γ φ}.

  Example ndctheory_nil {n : nat} (T : form Sg n -> Type) (φ : form Sg n) (d : nd clas nil φ)
    : NdcTheory T φ
    := (nil; (fun ψ i => Empty_rec i, d)).

  Definition TarskiTheoryComplete (T : form Sg 0 -> Type) : Type
    := forall φ : form Sg 0, neg_fragment φ -> TValidT T φ -> merely (NdcTheory T φ).

  Theorem bot_theory_stable_tarski (P : Type) `{IsHProp P}
    (hc : TarskiTheoryComplete (bot_theory P)) : ~ ~ P -> P.
  Proof.
    intro nn.
    assert (v : TValidT (bot_theory P) fbot).
    { intros D M A hS hC ρ c. apply Empty_rec, nn. intro p. exact (hS (c fbot (tr (idpath, p)))). }
    pose proof (hc fbot tt v) as d. strip_truncations. destruct d as [[|ψ Γ] [s d]].
    - exact (Empty_rec (nd_clas_consistent d)).
    - pose proof (s ψ (inlist_here ψ Γ)) as t. strip_truncations. exact (snd t).
  Qed.

  (** Theorem 15 (3), from completeness to excluded middle. *)
  Theorem tarski_theory_complete_lem
    (hc : forall T : form Sg 0 -> Type, (forall ψ, T ψ -> neg_fragment ψ) ->
            TarskiTheoryComplete T)
    : ExcludedMiddle_type.
  Proof.
    apply DNE_to_LEM. intros P hP.
    exact (bot_theory_stable_tarski P (hc _ (bot_theory_neg_fragment P))).
  Qed.

  (** Theorem 15 (2), from completeness to Markov's principle. *)
  Theorem tarski_enum_theory_complete_mp
    (hc : forall (T : form Sg 0 -> Type) (e : nat -> option (form Sg 0)), Enumerates T e ->
            (forall ψ, T ψ -> neg_fragment ψ) -> TarskiTheoryComplete T)
    (f : nat -> Bool) : ~ ~ hexists (fun k => f k = true) -> hexists (fun k => f k = true).
  Proof.
    exact (bot_theory_stable_tarski _ (hc _ (bot_enum f) (bot_enum_enumerates f)
                                          (bot_theory_neg_fragment _))).
  Qed.

End TarskiSound.
