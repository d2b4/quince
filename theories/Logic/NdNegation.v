(** Derived rules of natural deduction for double negation, in either
    mode: composition of implications, monotonicity of the connectives,
    quantifiers and [¬¬], and the intuitionistic laws that move [¬¬]
    through [→], [∧], [∨] and [∃]. [¬¬¬A] implies [¬A], so a negation
    is stable. These are the steps the negative translation and
    Glivenko's theorem ([Logic/NegativeTranslation], [Logic/Glivenko])
    are built from.

    Original, following Ferreira and Oliva, "On various negative
    translations", Classical Logic and Computation 2010, EPTCS 47
    (2011), pp. 21-33 (arXiv 1101.5442v1), Lemma 1 (p. 23), which
    states its items in intuitionistic logic and omits the proofs; the
    derivations are this file's. Items 1 and 3 appear composed with
    items 9 and 11, as [¬¬(A ∧ B) ↔ ¬¬A ∧ ¬¬B] and
    [¬¬(A → B) ↔ (¬¬A → ¬¬B)]; of items 2 and 4 only the
    left-to-right halves are stated, their converses following from
    [A → ¬¬A] and monotonicity.

    Contents:
    1. Structural rules
    2. Monotonicity
    3. Double negation

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax ContextIncl NaturalDeduction.

Local Open Scope list_scope.

(** A hypothesis of the context, found by its position. *)
Ltac nd_hyp := apply nd_ax; repeat first [exact (inl idpath) | apply inr].

Section NdNegation.

  Context {Sg : FolSig} (m : ndmode).

  (** * 1. Structural rules *)

  Definition nd_wk {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (ψ : form Sg n)
    (d : nd m Γ φ) : nd m (ψ :: Γ) φ
    := nd_weaken m d _ (ctx_incl_tl ψ Γ).

  (** The hypotheses at positions 1 to 3. *)
  Definition nd_h1 {n : nat} {a b : form Sg n} {Γ : list (form Sg n)} : nd m (a :: b :: Γ) b
    := @nd_ax Sg m n (a :: b :: Γ) b (inr (inl idpath)).

  Definition nd_h2 {n : nat} {a b c : form Sg n} {Γ : list (form Sg n)}
    : nd m (a :: b :: c :: Γ) c
    := @nd_ax Sg m n (a :: b :: c :: Γ) c (inr (inr (inl idpath))).

  Definition nd_h3 {n : nat} {a b c d : form Sg n} {Γ : list (form Sg n)}
    : nd m (a :: b :: c :: d :: Γ) d
    := @nd_ax Sg m n (a :: b :: c :: d :: Γ) d (inr (inr (inr (inl idpath)))).

  Example nd_h1_ax {n : nat} (a b : form Sg n) (Γ : list (form Sg n))
    : nd_h1 (a := a) (b := b) (Γ := Γ) = nd_wk a (nd_ax (inlist_here b Γ))
    := idpath.

  Theorem nd_imp_refl {n : nat} (Γ : list (form Sg n)) (A : form Sg n) : nd m Γ (fimp A A).
  Proof.
    apply nd_impI. nd_hyp.
  Defined. (* data: a derivation *)

  Theorem nd_comp {n : nat} {Γ : list (form Sg n)} {A B C : form Sg n}
    (f : nd m Γ (fimp A B)) (g : nd m Γ (fimp B C)) : nd m Γ (fimp A C).
  Proof.
    apply nd_impI. refine (nd_impE (nd_wk _ g) (nd_impE (nd_wk _ f) _)). nd_hyp.
  Defined. (* data: a derivation *)

  (** * 2. Monotonicity *)

  Theorem nd_imp_mono {n : nat} {Γ : list (form Sg n)} {A A' B B' : form Sg n}
    (f : nd m Γ (fimp A' A)) (g : nd m Γ (fimp B B'))
    : nd m Γ (fimp (fimp A B) (fimp A' B')).
  Proof.
    apply nd_impI, nd_impI. refine (nd_impE (nd_wk _ (nd_wk _ g)) (nd_impE _ _)).
    - nd_hyp.
    - refine (nd_impE (nd_wk _ (nd_wk _ f)) _). nd_hyp.
  Defined. (* data: a derivation *)

  Theorem nd_and_mono {n : nat} {Γ : list (form Sg n)} {A A' B B' : form Sg n}
    (f : nd m Γ (fimp A A')) (g : nd m Γ (fimp B B'))
    : nd m Γ (fimp (fand A B) (fand A' B')).
  Proof.
    apply nd_impI. apply nd_andI.
    - refine (nd_impE (nd_wk _ f) (nd_andE1 _)). nd_hyp.
    - refine (nd_impE (nd_wk _ g) (nd_andE2 _)). nd_hyp.
  Defined. (* data: a derivation *)

  Theorem nd_or_mono {n : nat} {Γ : list (form Sg n)} {A A' B B' : form Sg n}
    (f : nd m Γ (fimp A A')) (g : nd m Γ (fimp B B'))
    : nd m Γ (fimp (forr A B) (forr A' B')).
  Proof.
    apply nd_impI. refine (nd_orE _ _ _); [nd_hyp | apply nd_orI1 | apply nd_orI2].
    - refine (nd_impE (nd_wk _ (nd_wk _ f)) _). nd_hyp.
    - refine (nd_impE (nd_wk _ (nd_wk _ g)) _). nd_hyp.
  Defined. (* data: a derivation *)

  Theorem nd_dn_mono {n : nat} {Γ : list (form Sg n)} {A B : form Sg n}
    (f : nd m Γ (fimp A B)) : nd m Γ (fimp (fneg (fneg A)) (fneg (fneg B))).
  Proof.
    apply nd_impI, nd_impI. refine (nd_impE nd_h1 (nd_impI _)).
    refine (nd_impE nd_h1 (nd_impE (nd_wk _ (nd_wk _ (nd_wk _ f))) _)).
    nd_hyp.
  Defined. (* data: a derivation *)

  Context `{Funext}.

  Theorem nd_all_mono {n : nat} {Γ : list (form Sg n)} {A B : form Sg (S n)}
    (f : forall Δ, nd m Δ (fimp A B)) : nd m Γ (fimp (fall A) (fall B)).
  Proof.
    apply nd_impI, nd_allI. refine (nd_impE (f _) _).
    refine (transport (nd m _) (finst_lift_fshift A) (nd_allE (tvar var0) _)). nd_hyp.
  Defined. (* data: a derivation *)

  Theorem nd_ex_mono {n : nat} {Γ : list (form Sg n)} {A B : form Sg (S n)}
    (f : forall Δ, nd m Δ (fimp A B)) : nd m Γ (fimp (fex A) (fex B)).
  Proof.
    apply nd_impI. refine (nd_exE (φ := A) _ _); [nd_hyp |].
    refine (nd_exI (tvar var0) (transport (nd m _) (finst_lift_fshift B)^ _)).
    refine (nd_impE (f _) _). nd_hyp.
  Defined. (* data: a derivation *)

  (** * 3. Double negation *)

  Theorem nd_dn_intro {n : nat} (Γ : list (form Sg n)) (A : form Sg n)
    : nd m Γ (fimp A (fneg (fneg A))).
  Proof.
    apply nd_impI, nd_impI. refine (nd_impE _ _); nd_hyp.
  Defined. (* data: a derivation *)

  (** A negation is stable: [¬¬¬A → ¬A]. *)
  Theorem nd_neg_stable {n : nat} (Γ : list (form Sg n)) (A : form Sg n)
    : nd m Γ (fimp (fneg (fneg (fneg A))) (fneg A)).
  Proof.
    apply nd_impI, nd_impI. refine (nd_impE nd_h1 (nd_impI _)).
    refine (nd_impE _ _); nd_hyp.
  Defined. (* data: a derivation *)

  (** Lemma 1 (3) and (11): [¬¬(A → B)] and [¬¬A → ¬¬B] are equivalent. *)
  Theorem nd_dn_imp_out {n : nat} (Γ : list (form Sg n)) (A B : form Sg n)
    : nd m Γ (fimp (fneg (fneg (fimp A B))) (fimp (fneg (fneg A)) (fneg (fneg B)))).
  Proof.
    apply nd_impI, nd_impI, nd_impI.
    refine (nd_impE nd_h1 (nd_impI _)).
    refine (nd_impE (nd_h3) (nd_impI _)).
    refine (nd_impE (nd_h2) (nd_impE _ _)); nd_hyp.
  Defined. (* data: a derivation *)

  Theorem nd_dn_imp_in {n : nat} (Γ : list (form Sg n)) (A B : form Sg n)
    : nd m Γ (fimp (fimp (fneg (fneg A)) (fneg (fneg B))) (fneg (fneg (fimp A B)))).
  Proof.
    apply nd_impI, nd_impI.
    (* [¬B], since [B] gives [A → B] *)
    assert (nb : nd m (fneg (fimp A B) :: fimp (fneg (fneg A)) (fneg (fneg B)) :: Γ) (fneg B)).
    { apply nd_impI. refine (nd_impE nd_h1 (nd_impI _)). nd_hyp. }
    (* [¬¬A], since [¬A] gives [A → B] *)
    assert (nna : nd m (fneg (fimp A B) :: fimp (fneg (fneg A)) (fneg (fneg B)) :: Γ)
                    (fneg (fneg A))).
    { apply nd_impI. refine (nd_impE nd_h1 (nd_impI _)).
      apply nd_botE. refine (nd_impE _ _); nd_hyp. }
    refine (nd_impE (nd_impE _ nna) nb). nd_hyp.
  Defined. (* data: a derivation *)

  (** Lemma 1 (1) and (9): [¬¬(A ∧ B)] and [¬¬A ∧ ¬¬B] are equivalent. *)
  Theorem nd_dn_and_out {n : nat} (Γ : list (form Sg n)) (A B : form Sg n)
    : nd m Γ (fimp (fneg (fneg (fand A B))) (fand (fneg (fneg A)) (fneg (fneg B)))).
  Proof.
    apply nd_impI, nd_andI.
    - refine (nd_impE (nd_dn_mono _) _); [| nd_hyp].
      apply nd_impI. apply (nd_andE1 (ψ := B)). nd_hyp.
    - refine (nd_impE (nd_dn_mono _) _); [| nd_hyp].
      apply nd_impI. apply (nd_andE2 (φ := A)). nd_hyp.
  Defined. (* data: a derivation *)

  Theorem nd_dn_and_in {n : nat} (Γ : list (form Sg n)) (A B : form Sg n)
    : nd m Γ (fimp (fand (fneg (fneg A)) (fneg (fneg B))) (fneg (fneg (fand A B)))).
  Proof.
    apply nd_impI, nd_impI.
    refine (nd_impE (nd_andE1 nd_h1) (nd_impI _)).
    refine (nd_impE (nd_andE2 (nd_h2)) (nd_impI _)).
    refine (nd_impE (nd_h2) (nd_andI _ _)); nd_hyp.
  Defined. (* data: a derivation *)

  (** Lemma 1 (2): [¬¬(¬¬A ∨ ¬¬B)] gives [¬¬(A ∨ B)]. *)
  Theorem nd_dn_or {n : nat} (Γ : list (form Sg n)) (A B : form Sg n)
    : nd m Γ (fimp (fneg (fneg (forr (fneg (fneg A)) (fneg (fneg B))))) (fneg (fneg (forr A B)))).
  Proof.
    refine (nd_comp (nd_dn_mono _) (nd_neg_stable _ _)).
    apply nd_impI. refine (nd_orE _ _ _); [nd_hyp | |].
    - refine (nd_impE (nd_dn_mono (nd_impI (nd_orI1 _))) _); nd_hyp.
    - refine (nd_impE (nd_dn_mono (nd_impI (nd_orI2 _))) _); nd_hyp.
  Defined. (* data: a derivation *)

  (** Lemma 1 (4): [¬¬∃x¬¬A] gives [¬¬∃xA]. *)
  Theorem nd_dn_ex {n : nat} (Γ : list (form Sg n)) (A : form Sg (S n))
    : nd m Γ (fimp (fneg (fneg (fex (fneg (fneg A))))) (fneg (fneg (fex A)))).
  Proof.
    refine (nd_comp (nd_dn_mono _) (nd_neg_stable _ _)).
    apply nd_impI. refine (nd_exE (φ := fneg (fneg A)) _ _); [nd_hyp |].
    refine (nd_impE (nd_dn_mono (nd_impI _)) _); [| nd_hyp].
    refine (nd_exI (tvar var0) (transport (nd m _) (finst_lift_fshift A)^ _)). nd_hyp.
  Defined. (* data: a derivation *)

End NdNegation.

Arguments nd_h1 {Sg m n a b Γ}.
Arguments nd_h2 {Sg m n a b c Γ}.
Arguments nd_h3 {Sg m n a b c d Γ}.
