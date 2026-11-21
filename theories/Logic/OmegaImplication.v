(** Implication on a subobject classifier [Ω]. UniMath takes
    [⇒ : Ω × Ω -> Ω] to be the characteristic map of the equalizer of
    [∧] and [π₁], the pairs [(p, q)] with [p ∧ q = p]; here it is
    [⟨∧, π₁⟩ · δ_Ω], with the Kronecker delta of [Logic/SingletonMap]
    ([omega_impl]), which classifies the same subobject and needs no
    chosen equalizer. For [φ, ψ : c -> Ω], [φ ⇒ ψ = ⟨φ, ψ⟩ · ⇒]
    ([sc_imp]) holds at [x] exactly when [x · φ ∧ x · ψ = x · φ]
    ([sc_holds_imp_eq]), and so, in Kripke-Joyal form, exactly when
    [ψ] holds at every [y · x] where [φ] does ([sc_holds_imp_iff]).

    Maps [c -> Ω] are ordered by where they hold ([sc_le]); the
    order is the internal one, [φ ≤ ψ] exactly when [φ ∧ ψ = φ]
    ([sc_le_and_iff]), and that of the subobjects they classify
    ([sub_le_sc_le_iff]). Implication is right adjoint to
    conjunction: [χ ≤ φ ⇒ ψ] exactly when [χ ∧ φ ≤ ψ]
    ([sc_imp_adj]). So the subobject [S ⇒ T] that [χ(S) ⇒ χ(T)]
    classifies is a Heyting implication of subobjects:
    [U ≤ S ⇒ T] exactly when [U ∧ S ≤ T] ([sc_sub_imp_adj]). With
    [Logic/OmegaConjunction], [Ω] is an internal implicative
    semilattice; falsity and disjunction are map row (c2).

    The implication is adapted from UniMath
    CategoryTheory.SubobjectClassifier.Operations, section 4
    ([subobject_classifier_impl_ob], [subobject_classifier_impl]; the
    file names no author), into the Coq-HoTT foundation; UniMath proves
    no law of it. The laws are original.

    Contents:
    1. Implication
    2. The order on maps into [Ω], and the adjunction
    3. Implication of subobjects
    4. Examples

    Layer: Logic.

    Provenance: UniMath; module
    UniMath.CategoryTheory.SubobjectClassifier.Operations (section 4:
    `subobject_classifier_impl_ob`, `subobject_classifier_impl`); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 166 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Notations.
From Quince.Categories Require Import Category Terminal BinProduct Exponential.
From Quince.Logic Require Import Subobject SubobjectClassifier SingletonMap
  OmegaConjunction.

Local Open Scope hierarchy_scope.

Section Implication.

  Context {C : PreCategory} {z : C} {tz : IsTerminal z} (O : SubobjectClassifier tz)
    (P : BinProducts C) (PB : Pullbacks C).

  Local Notation bang a := (@center _ (tz a)).
  Local Notation Ω := (sc_ob O).
  Local Notation tru := (sc_true O).
  Local Notation holds := (sc_holds O).
  Local Notation and := (sc_and O P).

  (** * 1. Implication *)

  Definition omega_impl : hom (prod_ob P Ω Ω) Ω
    := cat_comp (bp_pair (P Ω Ω) (omega_conj O P) (bp_pr1 (P Ω Ω))) (kronecker_delta (P := P) Ω).

  Definition sc_imp {c : C} (φ ψ : hom c Ω) : hom c Ω
    := cat_comp (bp_pair (P Ω Ω) φ ψ) omega_impl.

  Lemma sc_imp_comp {c d : C} (φ ψ : hom c Ω) (x : hom d c)
    : cat_comp x (sc_imp φ ψ) = sc_imp (cat_comp x φ) (cat_comp x ψ).
  Proof.
    exact (assoc _ _ _ @ ap (fun w => cat_comp w omega_impl) (bp_pair_precomp _ _ _ _)).
  Qed.

  Lemma sc_imp_delta {c : C} (φ ψ : hom c Ω)
    : sc_imp φ ψ = cat_comp (bp_pair (P Ω Ω) (and φ ψ) φ) (kronecker_delta (P := P) Ω).
  Proof.
    unfold sc_imp, omega_impl.
    refine (assoc _ _ _ @ _). apply (ap (fun w => cat_comp w _)).
    refine (bp_pair_precomp _ _ _ _ @ _).
    exact (ap (bp_pair (P Ω Ω) (and φ ψ)) (bp_pair_pr1 (P Ω Ω) φ ψ)).
  Qed.

  Lemma sc_holds_imp_eq {c d : C} (φ ψ : hom c Ω) (x : hom d c)
    : holds (sc_imp φ ψ) x <-> and (cat_comp x φ) (cat_comp x ψ) = cat_comp x φ.
  Proof.
    unfold sc_holds. rewrite sc_imp_comp, sc_imp_delta.
    exact (kronecker_delta_iff (P := P) (O := O) (and (cat_comp x φ) (cat_comp x ψ))
             (cat_comp x φ)).
  Qed.

  (** Kripke-Joyal: [φ ⇒ ψ] holds at [x] when [ψ] holds wherever [φ]
      does, at the morphisms through [x]. *)
  Theorem sc_holds_imp_iff {c d : C} (φ ψ : hom c Ω) (x : hom d c)
    : holds (sc_imp φ ψ) x
      <-> forall (e : C) (y : hom e d), holds φ (cat_comp y x) -> holds ψ (cat_comp y x).
  Proof.
    refine (iff_compose (sc_holds_imp_eq φ ψ x) _). split.
    - intros p e y h. apply (snd (sc_holds_pre O _ _ _)).
      apply (fst (sc_holds_pre O _ _ _)) in h.
      exact (snd (fst (sc_holds_and_iff O P _ _ y) (transport (fun w => holds w y) p^ h))).
    - intro H. apply (sc_holds_ext O PB). intros e y. split.
      + intro h. exact (fst (fst (sc_holds_and_iff O P _ _ y) h)).
      + intro h. apply (snd (sc_holds_and_iff O P _ _ y)). refine (h, _).
        exact (fst (sc_holds_pre O _ _ _) (H e y (snd (sc_holds_pre O _ _ _) h))).
  Qed.

  (** * 2. The order on maps into [Ω], and the adjunction *)

  Definition sc_le {c : C} (φ ψ : hom c Ω) : Type
    := forall (d : C) (x : hom d c), holds φ x -> holds ψ x.

  Lemma sc_le_and_iff {c : C} (φ ψ : hom c Ω) : sc_le φ ψ <-> and φ ψ = φ.
  Proof.
    split.
    - intro l. apply (sc_holds_ext O PB). intros d x. split.
      + intro h. exact (fst (fst (sc_holds_and_iff O P _ _ x) h)).
      + intro h. exact (snd (sc_holds_and_iff O P _ _ x) (h, l d x h)).
    - intros p d x h. apply (transport (fun w => holds w x) p^) in h.
      exact (snd (fst (sc_holds_and_iff O P _ _ x) h)).
  Qed.

  Theorem sc_imp_adj {c : C} (χ φ ψ : hom c Ω)
    : sc_le χ (sc_imp φ ψ) <-> sc_le (and χ φ) ψ.
  Proof.
    split.
    - intros l d x h. destruct (fst (sc_holds_and_iff O P _ _ x) h) as [hχ hφ].
      pose (k := fst (sc_holds_imp_iff φ ψ x) (l d x hχ) d (cat_id d)).
      exact (transport (holds ψ) (id_left x) (k ((id_left x)^ # hφ))).
    - intros l d x h. apply (snd (sc_holds_imp_iff φ ψ x)). intros e y hφ.
      exact (l e _ (snd (sc_holds_and_iff O P _ _ _) (sc_holds_comp O χ x y h, hφ))).
  Qed.

  (** * 3. Implication of subobjects *)

  Lemma sub_le_sc_le_iff {c : C} (S T : Subobject c)
    : S ≤ T <-> sc_le (sc_char O S) (sc_char O T).
  Proof.
    split.
    - intros [k p] d x h. destruct (fst (sc_holds_char_iff O S x) h) as [u q].
      apply (snd (sc_holds_char_iff O T x)).
      exact (cat_comp u k; (assoc _ _ _)^ @ ap (cat_comp u) p @ q).
    - intro l. apply (fst (sc_holds_char_iff O T _)). apply l.
      exact (snd (sc_holds_char_iff O S _) (cat_id _; id_left _)).
  Qed.

  (** The subobject classified by [χ(S) ⇒ χ(T)]. *)
  Definition sc_sub_imp {c : C} (S T : Subobject c) : Subobject c
    := sc_sub O PB (sc_imp (sc_char O S) (sc_char O T)).

  Theorem sc_sub_imp_adj {c : C} (S T U : Subobject c)
    : U ≤ sc_sub_imp S T <-> sub_meet PB U S ≤ T.
  Proof.
    refine (iff_compose (sub_le_sc_le_iff _ _) _).
    refine (iff_compose _ (iff_inverse (sub_le_sc_le_iff _ _))).
    rewrite (sc_char_meet O P PB U S). unfold sc_sub_imp. rewrite (sc_char_sub O PB).
    exact (sc_imp_adj _ _ _).
  Qed.

End Implication.

(** * 4. Examples *)

Example omega_impl_unfold {C : PreCategory} {z : C} {tz : IsTerminal z}
  (O : SubobjectClassifier tz) (P : BinProducts C)
  : omega_impl O P
    = cat_comp (bp_pair (P (sc_ob O) (sc_ob O)) (omega_conj O P) (bp_pr1 (P (sc_ob O) (sc_ob O))))
        (kronecker_delta (P := P) (sc_ob O))
  := idpath.

Example sc_imp_unfold {C : PreCategory} {z : C} {tz : IsTerminal z}
  (O : SubobjectClassifier tz) (P : BinProducts C) {c : C} (φ ψ : hom c (sc_ob O))
  : sc_imp O P φ ψ = cat_comp (bp_pair (P (sc_ob O) (sc_ob O)) φ ψ) (omega_impl O P)
  := idpath.

Example sc_le_unfold {C : PreCategory} {z : C} {tz : IsTerminal z}
  (O : SubobjectClassifier tz) {c : C} (φ ψ : hom c (sc_ob O))
  : sc_le O φ ψ = forall (d : C) (x : hom d c), sc_holds O φ x -> sc_holds O ψ x
  := idpath.

Example sc_sub_imp_unfold {C : PreCategory} {z : C} {tz : IsTerminal z}
  (O : SubobjectClassifier tz) (P : BinProducts C) (PB : Pullbacks C) {c : C}
  (S T : Subobject c)
  : sc_sub_imp O P PB S T = sc_sub O PB (sc_imp O P (sc_char O S) (sc_char O T)) := idpath.
