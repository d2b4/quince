(** Model existence and completeness of classical natural deduction for
    Tarski semantics, in the [→, ∧, ∀, ⊥] fragment, over a signature
    whose symbols are coded by naturals. A closed theory in the fragment
    is satisfied by an exploding structure with an inhabited domain,
    classical in the fragment, which satisfies [⊥] only if finitely many
    members derive [⊥] (Lemma 18). Hence a closed formula valid in every
    such structure over a closed context is derivable from it
    (Fact 19), constructively; and one valid in every standard such
    structure is derivable up to double negation (Fact 13), so outright
    when classical derivability is stable.

    Derivations are one scope up: from [ctx_shift Γ] to [fshift φ].
    Scoped derivations at scope 0 are sound for structures with an
    empty domain, where [∀x. ⊥] holds; the paper's derivations always
    have variables to instantiate, as its assignments [ρ : ℕ → D] have
    values, and one free variable plays that part here.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory
    (extended version)", arXiv 2006.04399v2, Lemma 18 and Fact 19
    (pp. 10-11), and Theorem 12 and Fact 13 (p. 9) for standard
    structures, for closed contexts; the paper's [Γ ⊨e φ] quantifies
    over [A]-exploding classical models, here [TValidE].

    Contents:
    1. Validity
    2. Model existence
    3. Completeness

    Layer: Logic.
    Dependencies: Logic Syntax, ContextIncl, Fragments,
    NaturalDeduction, NdNegation, KripkeComplete, KripkeStability,
    TarskiModel, TarskiSound, HenkinSig, FormEnum, SyntacticModel;
    Combinatorics Maybe; Hierarchy FinSets, List; HoTT Basics, Types,
    Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets List.
From Quince.Combinatorics Require Import Maybe.
From Quince.Logic Require Import Syntax ContextIncl Fragments NaturalDeduction NdNegation
  KripkeComplete KripkeStability TarskiModel TarskiSound HenkinSig FormEnum SyntacticModel.

Local Open Scope list_scope.

Section TarskiComplete.

  Context `{Funext} {Sg : FolSig}.

  (** * 1. Validity *)

  (** Satisfied wherever the context is, in every exploding structure
      with an inhabited domain that is classical in the fragment. *)
  Definition TValidE {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) : Type
    := forall (D : Type) (M : TarskiStructure Sg D) (A : HProp),
         D -> TExploding M A -> IsClassicalFrag M A ->
         forall ρ : Fin n -> D, (forall ψ, InList ψ Γ -> tsat M A ψ ρ) -> tsat M A φ ρ.

  Example tvalide_ax {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) : TValidE (φ :: Γ) φ
    := fun D M A d hE hC ρ c => c φ (inlist_here φ Γ).

  (** The same over standard structures, where [⊥] is never satisfied. *)
  Definition TValidSF {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) : Type
    := forall (D : Type) (M : TarskiStructure Sg D) (A : HProp),
         D -> (A -> Empty) -> IsClassicalFrag M A ->
         forall ρ : Fin n -> D, (forall ψ, InList ψ Γ -> tsat M A ψ ρ) -> tsat M A φ ρ.

  Example tvalidsf_ax {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) : TValidSF (φ :: Γ) φ
    := fun D M A d hS hC ρ c => c φ (inlist_here φ Γ).

  Context (fe : nat -> maybe (fol_func Sg)) (pe : nat -> maybe (fol_pred Sg))
    (hfe : forall f, Hits fe f) (hpe : forall P, Hits pe P).

  (** * 2. Model existence *)

  (** Lemma 18: a closed theory in the fragment has an exploding model,
      classical in the fragment, on an inhabited domain, that satisfies
      [⊥] only if the theory derives [⊥] one scope up. *)
  Theorem tarski_model_existence (T : form Sg 0 -> Type) (hT : forall ψ, T ψ -> neg_fragment ψ)
    : {D : Type & {M : TarskiStructure Sg D & {A : HProp &
        D * TExploding M A * IsClassicalFrag M A *
        (forall (ψ : form Sg 0) (ρ : Fin 0 -> D), T ψ -> tsat M A ψ ρ) *
        (A -> merely {Γ : list (form Sg 0) &
                       (forall ψ, InList ψ Γ -> T ψ) * nd clas (ctx_shift Γ) fbot})}}}.
  Proof.
    exists (term (hsig Sg) 0), (syn_struct fe pe T), (syn_bot fe pe T).
    refine (hconst 0, syn_exploding fe pe T hfe hpe, syn_classical fe pe T hfe hpe, _,
            syn_bot_derive fe pe T).
    intros ψ ρ t. exact (syn_theory fe pe T hfe hpe t (hT ψ t) ρ).
  Defined. (* data: a structure *)

  (** * 3. Completeness *)

  (** In the syntactic model of [¬φ :: Γ], [φ] gives [⊥], and [⊥] gives
      a derivation of [φ] from [Γ] one scope up. *)
  Lemma syn_refute {Γ : list (form Sg 0)} {φ : form Sg 0}
    (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ)
    : let T := fun ψ => InList ψ (fneg φ :: Γ) in
      (forall ψ ρ, InList ψ Γ -> tsat (syn_struct fe pe T) (syn_bot fe pe T) ψ ρ) *
      (forall ρ, tsat (syn_struct fe pe T) (syn_bot fe pe T) φ ρ -> syn_bot fe pe T) *
      (syn_bot fe pe T -> merely (nd clas (ctx_shift Γ) (fshift φ))).
  Proof.
    intro T. refine (_, _, _).
    - intros ψ ρ i. exact (syn_theory fe pe T hfe hpe (inlist_there _ i) (hΓ ψ i) ρ).
    - intros ρ a. exact (syn_theory fe pe T hfe hpe (inlist_here _ _) (hφ, tt) ρ a).
    - intro a. pose proof (syn_bot_derive fe pe T a) as d. strip_truncations.
      destruct d as [Γ0 [h d]]. apply tr, nd_dne, nd_impI.
      exact (nd_weaken clas d _ (ctx_incl_shift (Γ := Γ0) (Δ := fneg φ :: Γ) h)).
  Qed.

  (** Fact 19: completeness for exploding structures, constructively. *)
  Theorem tarski_complete_exploding {Γ : list (form Sg 0)} {φ : form Sg 0}
    (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ) (v : TValidE Γ φ)
    : merely (nd clas (ctx_shift Γ) (fshift φ)).
  Proof.
    destruct (syn_refute hΓ hφ) as [[sΓ nφ] back].
    set (T := fun ψ => InList ψ (fneg φ :: Γ)) in *.
    pose (ρ := fun x : Fin 0 => Empty_rec x : term (hsig Sg) 0).
    apply back, (nφ ρ).
    exact (v _ _ _ (hconst 0) (syn_exploding fe pe T hfe hpe) (syn_classical fe pe T hfe hpe)
             ρ (fun ψ i => sΓ ψ ρ i)).
  Qed.

  (** Fact 13: completeness for standard structures up to double
      negation. *)
  Theorem tarski_complete_std_nn {Γ : list (form Sg 0)} {φ : form Sg 0}
    (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ) (v : TValidSF Γ φ)
    : ~ ~ merely (nd clas (ctx_shift Γ) (fshift φ)).
  Proof.
    intro nd0.
    destruct (syn_refute hΓ hφ) as [[sΓ nφ] back].
    set (T := fun ψ => InList ψ (fneg φ :: Γ)) in *.
    pose (ρ := fun x : Fin 0 => Empty_rec x : term (hsig Sg) 0).
    apply nd0, back, (nφ ρ).
    exact (v _ _ _ (hconst 0) (fun a => nd0 (back a)) (syn_classical fe pe T hfe hpe)
             ρ (fun ψ i => sΓ ψ ρ i)).
  Qed.

  (** Completeness for standard structures when classical derivability
      is stable (Fact 14, from stability to completeness). *)
  Theorem tarski_complete_std_stable (hs : StableClas (Sg := Sg)) {Γ : list (form Sg 0)}
    {φ : form Sg 0} (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ)
    (v : TValidSF Γ φ) : merely (nd clas (ctx_shift Γ) (fshift φ)).
  Proof.
    exact (hs _ _ _ (tarski_complete_std_nn hΓ hφ v)).
  Qed.

End TarskiComplete.
