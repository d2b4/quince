(** What completeness for standard Kripke models costs. Completeness
    of cut-free G3 for standard models in the [→, ∧, ∀, ⊥] fragment
    makes classical natural deduction stable ([¬¬Γ ⊢c φ] gives
    [Γ ⊢c φ]) for every formula: translate [Γ, ¬φ] into the fragment
    with [ggn], where a standard model forcing the translation meets a
    derivation of [ggn φ] from [¬¬Γ ⊢c φ] and soundness. Stability of
    intuitionistic natural deduction in the fragment gives the same
    through the translation alone. For theories, sets of formulas of
    which a derivation uses finitely many, completeness for standard
    models of every theory proves excluded middle, and of every
    enumerable theory Markov's principle: the theory holding [⊥]
    exactly when a proposition [P] holds derives [⊥] exactly when [P]
    holds, and is valid in standard models when [¬¬P].

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Fact 55 and Theorem 56 (2) and (3)
    (p. 20), Lemma 60 (p. 21), and for the theories the proof of
    Theorem 15 (2) and (3) (p. 10), which Theorem 56 refers back to.
    There the language is the [→, ∀, ⊥] fragment; here [Γ] and [φ]
    range over the whole language, through [ggn]. The equivalence of
    completeness with [MP_L] in Theorem 56 (1) needs the undecidability
    of [⊢c] (Lemma 61) and the [L]-enumerability of [⊢] (Lemma 63), which
    are not here.

    Contents:
    1. Stability of classical natural deduction
    2. Theories

    Layer: Logic.
    Dependencies: Logic Syntax, Fragments, NaturalDeduction, SequentG3,
    CutAdmissible, G3Properties, KripkeModel, KripkeSound,
    KripkeComplete, StandardComplete, NegativeFragment; Hierarchy
    Operations, Orders, FinSets, List, ListLength; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Orders FinSets List ListLength.
From Quince.Logic Require Import Syntax Fragments NaturalDeduction SequentG3 CutAdmissible
  G3Properties KripkeModel KripkeSound KripkeComplete StandardComplete NegativeFragment.

Local Open Scope list_scope.

Section KripkeStability.

  Context `{Funext} {Sg : FolSig}.

  (** * 1. Stability of classical natural deduction *)

  (** Completeness of G3 for standard models, in the fragment. *)
  Definition StandardCompleteG3 : Type
    := forall (n : nat) (Γ : list (form Sg n)) (φ : form Sg n),
         (forall ψ, InList ψ Γ -> neg_fragment ψ) -> neg_fragment φ ->
         SValid Γ φ -> merely (g3i Γ φ).

  (** The same for intuitionistic natural deduction. *)
  Definition StandardCompleteNd : Type
    := forall (n : nat) (Γ : list (form Sg n)) (φ : form Sg n),
         (forall ψ, InList ψ Γ -> neg_fragment ψ) -> neg_fragment φ ->
         SValid Γ φ -> merely (nd intu Γ φ).

  Definition StableClas : Type
    := forall (n : nat) (Γ : list (form Sg n)) (φ : form Sg n),
         ~ ~ merely (nd clas Γ φ) -> merely (nd clas Γ φ).

  Lemma ggn_ctx_neg_fragment {n : nat} (Γ : list (form Sg n)) (ψ : form Sg n)
    (i : InList ψ (list_map ggn Γ)) : neg_fragment ψ.
  Proof.
    destruct (inlist_map' ggn Γ ψ i) as [χ [e _]]. destruct e. exact (ggn_neg_fragment χ).
  Qed.

  (** Fact 55. *)
  Theorem standard_complete_stable_clas (hc : StandardCompleteG3) : StableClas.
  Proof.
    intros n Γ φ nn.
    assert (v : SValid (list_map ggn (fneg φ :: Γ)) fbot).
    { intros W leW K hK hS w ρ c. apply Empty_rec, nn. intro d. strip_truncations.
      pose proof (kripke_sound K (standard_exploding K hS) (fst (ggn_correct Γ φ) d) w ρ
                    (fun ψ i => c ψ (inr i))) as f.
      apply (hS w).
      exact (c _ (inlist_here _ _) w (reflexivity w) (kforce_mono K _ w w (reflexivity w) ρ f)). }
    pose proof (hc n _ fbot (ggn_ctx_neg_fragment _) tt v) as d. strip_truncations.
    apply tr, nd_dne, nd_impI. exact (snd (ggn_correct (fneg φ :: Γ) fbot) (g3i_nd d)).
  Qed.

  (** Theorem 56 (1), the half without [MP_L]. *)
  Corollary standard_complete_nd_stable_clas (hc : StandardCompleteNd) : StableClas.
  Proof.
    apply standard_complete_stable_clas. intros n Γ φ hΓ hφ v.
    exact (Trunc_functor (-1) nd_g3i (hc n Γ φ hΓ hφ v)).
  Qed.

  (** Lemma 60, from stability in the fragment only. *)
  Theorem stable_intu_stable_clas
    (hs : forall (n : nat) (Γ : list (form Sg n)) (φ : form Sg n),
            (forall ψ, InList ψ Γ -> neg_fragment ψ) -> neg_fragment φ ->
            ~ ~ merely (nd intu Γ φ) -> merely (nd intu Γ φ))
    : StableClas.
  Proof.
    intros n Γ φ nn.
    refine (Trunc_functor (-1) (snd (ggn_correct Γ φ)) _).
    apply (hs n _ _ (ggn_ctx_neg_fragment Γ) (ggn_neg_fragment φ)).
    intro k. apply nn. intro d. strip_truncations. exact (k (tr (fst (ggn_correct Γ φ) d))).
  Qed.

  (** * 2. Theories *)

  (** Forced in every standard model wherever the whole theory is. *)
  Definition SValidT {n : nat} (T : form Sg n -> Type) (φ : form Sg n) : Type
    := forall (W : Type) (leW : Le W) (K : KripkeInterp Sg W),
         IsKripkeModel Sg W K -> IsStandard K ->
         forall (w : W) (ρ : Fin n -> kdom K w),
           (forall ψ, T ψ -> kforce K ψ w ρ) -> kforce K φ w ρ.

  (** Derivable from finitely many members of the theory. *)
  Definition NdTheory {n : nat} (T : form Sg n -> Type) (φ : form Sg n) : Type
    := {Γ : list (form Sg n) & (forall ψ, InList ψ Γ -> T ψ) * nd intu Γ φ}.

  Example ndtheory_nil {n : nat} (T : form Sg n -> Type) (φ : form Sg n) (d : nd intu nil φ)
    : NdTheory T φ
    := (nil; (fun ψ i => Empty_rec i, d)).

  (** Completeness of one closed theory in the fragment. *)
  Definition TheoryComplete (T : form Sg 0 -> Type) : Type
    := forall φ : form Sg 0, neg_fragment φ -> SValidT T φ -> merely (NdTheory T φ).

  (** The theory holding [⊥] exactly when [P] does. *)
  Definition bot_theory (P : Type) (ψ : form Sg 0) : Type := merely ((ψ = fbot) * P).

  Lemma bot_theory_neg_fragment (P : Type) (ψ : form Sg 0) (t : bot_theory P ψ)
    : neg_fragment ψ.
  Proof.
    strip_truncations. exact (transport neg_fragment (fst t)^ tt).
  Qed.

  Theorem bot_theory_stable (P : Type) `{IsHProp P} (hc : TheoryComplete (bot_theory P))
    : ~ ~ P -> P.
  Proof.
    intro nn.
    assert (v : SValidT (bot_theory P) fbot).
    { intros W leW K hK hS w ρ c. apply Empty_rec, nn. intro p. exact (hS w (c fbot (tr (idpath, p)))). }
    pose proof (hc fbot tt v) as d. strip_truncations. destruct d as [[|ψ Γ] [s d]].
    - exact (Empty_rec (nd_consistent d)).
    - pose proof (s ψ (inlist_here ψ Γ)) as t. strip_truncations. exact (snd t).
  Qed.

  (** Theorem 56 (3). *)
  Theorem theory_complete_lem
    (hc : forall T : form Sg 0 -> Type, (forall ψ, T ψ -> neg_fragment ψ) -> TheoryComplete T)
    : ExcludedMiddle_type.
  Proof.
    apply DNE_to_LEM. intros P hP.
    exact (bot_theory_stable P (hc _ (bot_theory_neg_fragment P))).
  Qed.

  (** An enumeration of a theory: [ψ] is a member exactly when some
      index lists it. *)
  Definition Enumerates {n : nat} (T : form Sg n -> Type) (e : nat -> option (form Sg n)) : Type
    := forall ψ, T ψ <-> hexists (fun k => e k = Some ψ).

  Definition bot_enum (f : nat -> Bool) (k : nat) : option (form Sg 0)
    := if f k then Some fbot else None.

  Example bot_enum_true (f : nat -> Bool) (k : nat) (e : f k = true)
    : bot_enum f k = Some fbot
    := ap (fun b : Bool => if b then Some fbot else None) e.

  Lemma bot_enum_enumerates (f : nat -> Bool)
    : Enumerates (bot_theory (hexists (fun k => f k = true))) (bot_enum f).
  Proof.
    intro ψ. split.
    - intro t. strip_truncations. destruct t as [e p]. destruct e^. strip_truncations.
      destruct p as [k q]. exact (tr (k; bot_enum_true f k q)).
    - intro p. strip_truncations. destruct p as [k q]. unfold bot_enum in q. revert q.
      refine (match f k as b return f k = b -> (if b then Some fbot else None) = Some ψ -> _
              with true => _ | false => _ end idpath).
      + intros E q. refine (tr (_, tr (k; E))).
        exact (ap (fun x => match x with Some χ => χ | None => fbot end) q)^.
      + intros _ q.
        exact (Empty_rec (transport (fun x => match x with Some _ => Empty | None => Unit end) q tt)).
  Qed.

  (** Theorem 56 (2), Markov's principle. *)
  Theorem enum_theory_complete_mp
    (hc : forall (T : form Sg 0 -> Type) (e : nat -> option (form Sg 0)), Enumerates T e ->
            (forall ψ, T ψ -> neg_fragment ψ) -> TheoryComplete T)
    (f : nat -> Bool) : ~ ~ hexists (fun k => f k = true) -> hexists (fun k => f k = true).
  Proof.
    exact (bot_theory_stable _ (hc _ (bot_enum f) (bot_enum_enumerates f)
                                   (bot_theory_neg_fragment _))).
  Qed.

End KripkeStability.
