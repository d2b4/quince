(** The Gödel-Gentzen translation into the negative fragment. [ggn φ]
    double-negates atoms, sends [A ∨ B] to [¬(¬A ∧ ¬B)] and [∃x. A]
    to [¬∀x. ¬A], and commutes with [⊥], [→], [∧] and [∀], so every
    translated formula lies in the [→, ∧, ∀, ⊥] fragment
    ([neg_fragment]) where the universal models of [Logic/KripkeComplete]
    and [Logic/StandardComplete] are complete. It is intuitionistically
    equivalent to the variant [gg] of [Logic/NegativeTranslation], which
    keeps [∨] and [∃] under [¬¬], and so inherits its stability and
    correctness: a classical derivation of [φ] from [Γ] is the same as
    an intuitionistic derivation of [ggn φ] from the translated context.

    Original, following Ferreira and Oliva, "On various negative
    translations", Classical Logic and Computation 2010, EPTCS 47
    (2011), pp. 21-33 (arXiv 1101.5442v1), p. 24: writing [∃x A] as
    [¬∀x¬A] gives a translation intuitionistically equivalent to their
    Gödel-Gentzen translation, since [¬∀x¬A] and [¬¬∃x A] are
    equivalent. The [∨] clause [¬(¬A ∧ ¬B)] is the same move for
    disjunction; both equivalences are proved here.

    Contents:
    1. The translation
    2. Two intuitionistic equivalences
    3. Equivalence with [gg]
    4. Stability and correctness

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, NdNegation,
    NegativeTranslation, Glivenko, KripkeComplete; TypeTheory Binding,
    Substitution; Hierarchy FinSets, List, ListLength; HoTT Basics,
    Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction NdNegation NegativeTranslation Glivenko
  KripkeComplete.

Local Open Scope list_scope.

(** * 1. The translation *)

Fixpoint ggn {Sg : FolSig} {n : nat} (φ : form Sg n) : form Sg n
  := match φ with
     | @fbot _ _ => fbot
     | @fatom _ _ P ts => fneg (fneg (fatom P ts))
     | @fimp _ _ φ ψ => fimp (ggn φ) (ggn ψ)
     | @fand _ _ φ ψ => fand (ggn φ) (ggn ψ)
     | @forr _ _ φ ψ => fneg (fand (fneg (ggn φ)) (fneg (ggn ψ)))
     | @fall _ _ φ => fall (ggn φ)
     | @fex _ _ φ => fneg (fall (fneg (ggn φ)))
     end.

(** [∀x. ∃y. R x y] becomes [∀x. ¬∀y. ¬¬¬R x y]. *)
Example ggn_rel_total
  : ggn rel_total = fall (fneg (fall (fneg (fneg (fneg (rel_atom (n := 2) var1 var0))))))
  := idpath.

Theorem ggn_neg_fragment {Sg : FolSig} {n : nat} (φ : form Sg n) : neg_fragment (ggn φ).
Proof.
  induction φ; cbn; repeat split; assumption.
Qed.

Global Instance ishprop_neg_fragment {Sg : FolSig} {n : nat} (φ : form Sg n)
  : IsHProp (neg_fragment φ).
Proof.
  induction φ; cbn; exact _.
Qed.

Section NegativeFragment.

  Context `{Funext} {Sg : FolSig}.

  (** * 2. Two intuitionistic equivalences *)

  Theorem nd_dn_or_neg {n : nat} (Γ : list (form Sg n)) (A B : form Sg n)
    : nd intu Γ (fimp (fneg (fneg (forr A B))) (fneg (fand (fneg A) (fneg B)))).
  Proof.
    apply nd_impI, nd_impI. refine (nd_impE nd_h1 (nd_impI _)).
    refine (nd_orE _ _ _); [nd_hyp | |].
    - refine (nd_impE (nd_andE1 _) _); nd_hyp.
    - refine (nd_impE (nd_andE2 _) _); nd_hyp.
  Defined. (* data: a derivation *)

  Theorem nd_neg_or_dn {n : nat} (Γ : list (form Sg n)) (A B : form Sg n)
    : nd intu Γ (fimp (fneg (fand (fneg A) (fneg B))) (fneg (fneg (forr A B)))).
  Proof.
    apply nd_impI, nd_impI. refine (nd_impE nd_h1 (nd_andI _ _)); apply nd_impI.
    - refine (nd_impE nd_h1 (nd_orI1 _)). nd_hyp.
    - refine (nd_impE nd_h1 (nd_orI2 _)). nd_hyp.
  Defined. (* data: a derivation *)

  Theorem nd_dn_ex_neg {n : nat} (Γ : list (form Sg n)) (A : form Sg (S n))
    : nd intu Γ (fimp (fneg (fneg (fex A))) (fneg (fall (fneg A)))).
  Proof.
    apply nd_impI, nd_impI. refine (nd_impE nd_h1 (nd_impI _)).
    refine (nd_exE (φ := A) _ _); [nd_hyp |].
    refine (nd_impE (transport (nd intu _) (finst_lift_fshift (fneg A))
                       (nd_allE (tvar var0) _)) _); nd_hyp.
  Defined. (* data: a derivation *)

  Theorem nd_neg_all_dn {n : nat} (Γ : list (form Sg n)) (A : form Sg (S n))
    : nd intu Γ (fimp (fneg (fall (fneg A))) (fneg (fneg (fex A)))).
  Proof.
    apply nd_impI, nd_impI. refine (nd_impE nd_h1 (nd_allI (nd_impI _))).
    refine (nd_impE _ (nd_exI (tvar var0) (transport (nd intu _) (finst_lift_fshift A)^ _)));
      nd_hyp.
  Defined. (* data: a derivation *)

  (** * 3. Equivalence with [gg] *)

  Theorem ggn_gg {n : nat} (φ : form Sg n) (Γ : list (form Sg n))
    : nd intu Γ (fimp (gg φ) (ggn φ)) * nd intu Γ (fimp (ggn φ) (gg φ)).
  Proof.
    revert Γ.
    induction φ as [n | n P ts | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ
                   | n φ IH | n φ IH]; intro Γ; cbn.
    - exact (nd_imp_refl _ Γ fbot, nd_imp_refl _ Γ fbot).
    - exact (nd_imp_refl _ Γ _, nd_imp_refl _ Γ _).
    - exact (nd_imp_mono _ (snd (IHφ Γ)) (fst (IHψ Γ)),
             nd_imp_mono _ (fst (IHφ Γ)) (snd (IHψ Γ))).
    - exact (nd_and_mono _ (fst (IHφ Γ)) (fst (IHψ Γ)),
             nd_and_mono _ (snd (IHφ Γ)) (snd (IHψ Γ))).
    - exact (nd_comp _ (nd_dn_mono _ (nd_or_mono _ (fst (IHφ Γ)) (fst (IHψ Γ))))
               (nd_dn_or_neg Γ _ _),
             nd_comp _ (nd_neg_or_dn Γ _ _)
               (nd_dn_mono _ (nd_or_mono _ (snd (IHφ Γ)) (snd (IHψ Γ))))).
    - exact (nd_all_mono _ (fun Δ => fst (IH Δ)), nd_all_mono _ (fun Δ => snd (IH Δ))).
    - exact (nd_comp _ (nd_dn_mono _ (nd_ex_mono _ (fun Δ => fst (IH Δ)))) (nd_dn_ex_neg Γ _),
             nd_comp _ (nd_neg_all_dn Γ _) (nd_dn_mono _ (nd_ex_mono _ (fun Δ => snd (IH Δ))))).
  Defined. (* data: two derivations *)

  (** A derivation from one translated context, from the other. *)
  Lemma nd_ctx_translate {n : nat} (Γ : list (form Sg n)) (f g : form Sg n -> form Sg n)
    (h : forall χ Δ, nd intu Δ (fimp (f χ) (g χ))) {φ : form Sg n}
    (d : nd intu (list_map g Γ) φ) : nd intu (list_map f Γ) φ.
  Proof.
    refine (nd_ctx_cut intu _ _ _ d). intros ψ i.
    destruct (inlist_map' g Γ ψ i) as [χ [e j]]. destruct e.
    exact (nd_impE (h χ _) (nd_ax (inlist_map f Γ χ j))).
  Defined. (* data: a derivation *)

  (** * 4. Stability and correctness *)

  Theorem ggn_stable {n : nat} (φ : form Sg n) : NdStable (ggn φ).
  Proof.
    intro Γ. refine (nd_comp _ (nd_dn_mono _ (snd (ggn_gg φ Γ))) _).
    exact (nd_comp _ (gg_stable φ Γ) (fst (ggn_gg φ Γ))).
  Qed.

  Theorem ggn_correct {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
    : nd clas Γ φ <-> nd intu (list_map ggn Γ) (ggn φ).
  Proof.
    split.
    - intro d. refine (nd_impE (fst (ggn_gg φ _)) _).
      exact (nd_ctx_translate Γ ggn gg (fun χ Δ => snd (ggn_gg χ Δ)) (fst (gg_correct Γ φ) d)).
    - intro d. apply (snd (gg_correct Γ φ)). refine (nd_impE (snd (ggn_gg φ _)) _).
      exact (nd_ctx_translate Γ gg ggn (fun χ Δ => fst (ggn_gg χ Δ)) d).
  Qed.

End NegativeFragment.
