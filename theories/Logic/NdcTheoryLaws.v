(** Classical derivability from a theory, [NdcTheory] of
    [Logic/TarskiSound]: a derivation from finitely many members. It
    grows with the theory, takes any rule of natural deduction with one
    or two premises, and has the deduction theorem: a derivation from
    the theory with [φ] added is one of [φ → ψ] from the theory. These
    are the steps the extension lemma of [Logic/HenkinExtension] takes
    between theories, with the classical [¬(φ → ψ) ⊢ φ] that its clause
    for [→] needs.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory
    (extended version)", arXiv 2006.04399v2, section 2 (p. 6), where
    [T ⊢c φ] means [Γ ⊢c φ] for some [Γ ⊆ T].

    Contents:
    1. A theory with one formula added
    2. Rules lifted to theories
    3. The deduction theorem

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, NdNegation,
    TarskiSound; Hierarchy List, ListLength; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List ListLength.
From Quince.Logic Require Import Syntax NaturalDeduction NdNegation TarskiSound.

Local Open Scope list_scope.

(** From [¬(φ → ψ)], classically [φ]. *)
Definition nd_neg_imp_l {Sg : FolSig} {n : nat} {Γ : list (form Sg n)} {φ ψ : form Sg n}
  (d : nd clas Γ (fneg (fimp φ ψ))) : nd clas Γ φ.
Proof.
  apply nd_dne, nd_impI.
  refine (nd_impE (nd_wk clas _ d) (nd_impI (nd_botE _))).
  exact (nd_impE nd_h1 (nd_ax (inlist_here _ _))).
Defined. (* data: a derivation *)

Section NdcTheoryLaws.

  Context `{Funext} {Sg : FolSig}.

  (** * 1. A theory with one formula added *)

  Definition thy_add {n : nat} (A : form Sg n -> Type) (φ : form Sg n) : form Sg n -> Type
    := fun χ => A χ + (χ = φ).

  Example thy_add_new {n : nat} (A : form Sg n -> Type) (φ : form Sg n) : thy_add A φ φ
    := inr idpath.

  (** * 2. Rules lifted to theories *)

  Definition ndc_ax {n : nat} {A : form Sg n -> Type} {φ : form Sg n} (a : A φ)
    : NdcTheory A φ
    := (φ :: nil; (fun ψ i => match i with
                              | inl p => transport A p a
                              | inr e => Empty_rec e
                              end,
                   nd_ax (inlist_here φ nil))).

  Example ndc_ax_ctx {n : nat} {A : form Sg n -> Type} {φ : form Sg n} (a : A φ)
    : (ndc_ax a).1 = φ :: nil
    := idpath.

  Definition ndc_mono {n : nat} {A B : form Sg n -> Type} (h : forall χ, A χ -> B χ)
    {φ : form Sg n} (d : NdcTheory A φ) : NdcTheory B φ
    := (d.1; (fun ψ i => h ψ (fst d.2 ψ i), snd d.2)).

  Definition ndc_rule1 {n : nat} {A : form Sg n -> Type} {φ ψ : form Sg n}
    (r : forall Γ, nd clas Γ φ -> nd clas Γ ψ) (d : NdcTheory A φ) : NdcTheory A ψ
    := (d.1; (fst d.2, r _ (snd d.2))).

  (** Two derivations from the theory meet in the concatenation of
      their contexts. *)
  Definition ndc_rule2 {n : nat} {A : form Sg n -> Type} {φ ψ χ : form Sg n}
    (r : forall Γ, nd clas Γ φ -> nd clas Γ ψ -> nd clas Γ χ)
    (d1 : NdcTheory A φ) (d2 : NdcTheory A ψ) : NdcTheory A χ.
  Proof.
    exists (d1.1 ++ d2.1). split.
    - intros ψ' i. destruct ((equiv_inlist_app d1.1 d2.1 ψ')^-1 i) as [j | j].
      + exact (fst d1.2 ψ' j).
      + exact (fst d2.2 ψ' j).
    - apply r.
      + exact (nd_weaken clas (snd d1.2) _ (fun ψ' j => equiv_inlist_app _ _ _ (inl j))).
      + exact (nd_weaken clas (snd d2.2) _ (fun ψ' j => equiv_inlist_app _ _ _ (inr j))).
  Defined. (* data: a derivation *)

  Example ndc_rule2_ctx {n : nat} {A : form Sg n -> Type} {φ ψ χ : form Sg n}
    (r : forall Γ, nd clas Γ φ -> nd clas Γ ψ -> nd clas Γ χ)
    (d1 : NdcTheory A φ) (d2 : NdcTheory A ψ)
    : (ndc_rule2 r d1 d2).1 = d1.1 ++ d2.1
    := idpath.

  Definition ndc_mp {n : nat} {A : form Sg n -> Type} {φ ψ : form Sg n}
    (d1 : NdcTheory A (fimp φ ψ)) (d2 : NdcTheory A φ) : NdcTheory A ψ
    := ndc_rule2 (fun Γ => nd_impE) d1 d2.

  (** * 3. The deduction theorem *)

  (** A context inside [A] with [φ] added is inside [φ] consed onto a
      context inside [A]. *)
  Lemma ctx_split {n : nat} {A : form Sg n -> Type} {φ : form Sg n} (Γ : list (form Sg n))
    (h : forall ψ, InList ψ Γ -> thy_add A φ ψ)
    : {Δ : list (form Sg n) & (forall ψ, InList ψ Δ -> A ψ) * ctx_incl Γ (φ :: Δ)}.
  Proof.
    induction Γ as [|χ Γ IH].
    - exact (nil; (fun ψ i => Empty_rec i, fun ψ i => Empty_rec i)).
    - destruct (IH (fun ψ i => h ψ (inlist_there χ i))) as [Δ [hΔ inc]].
      destruct (h χ (inlist_here χ Γ)) as [a | p].
      + exists (χ :: Δ). split.
        * intros ψ [p | i].
          -- exact (transport A p a).
          -- exact (hΔ ψ i).
        * intros ψ [p | i].
          -- exact (inr (inl p)).
          -- destruct (inc ψ i) as [q | j].
             ++ exact (inl q).
             ++ exact (inr (inr j)).
      + exists Δ. split.
        * exact hΔ.
        * intros ψ [q | i].
          -- exact (inl (p^ @ q)).
          -- exact (inc ψ i).
  Defined. (* data: a context *)

  Theorem ndc_deduct {n : nat} {A : form Sg n -> Type} {φ ψ : form Sg n}
    (d : NdcTheory (thy_add A φ) ψ) : NdcTheory A (fimp φ ψ).
  Proof.
    destruct (ctx_split d.1 (fst d.2)) as [Δ [hΔ inc]].
    exact (Δ; (hΔ, nd_impI (nd_weaken clas (snd d.2) _ inc))).
  Defined. (* data: a derivation *)

  Definition ndc_undeduct {n : nat} {A : form Sg n -> Type} {φ ψ : form Sg n}
    (d : NdcTheory A (fimp φ ψ)) : NdcTheory (thy_add A φ) ψ
    := ndc_mp (ndc_mono (fun χ a => inl a) d) (ndc_ax (thy_add_new A φ)).

End NdcTheoryLaws.
