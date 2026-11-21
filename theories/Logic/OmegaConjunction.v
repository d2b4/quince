(** Conjunction on a subobject classifier [Ω]. A map [φ : c -> Ω]
    holds at [x : d -> c] when [x · φ = ! · true] ([sc_holds]); this
    is stable under precomposition ([sc_holds_comp]), and a
    characteristic map holds exactly at the morphisms that factor
    through its subobject ([sc_holds_char_iff]). Conversely a map
    holding exactly there is the characteristic map
    ([sc_char_of_holds]), so, given pullbacks, two maps into [Ω] that
    hold at the same morphisms are equal ([sc_holds_ext]).

    Conjunction [∧ : Ω × Ω -> Ω] is the characteristic map of the
    monic [⟨true, true⟩ : 1 -> Ω × Ω] ([omega_conj]); for
    [φ, ψ : c -> Ω], [φ ∧ ψ = ⟨φ, ψ⟩ · ∧] ([sc_and]) holds at [x]
    exactly when both do ([sc_holds_and_iff]). It classifies meets of
    subobjects, [χ(S ∧ T) = χ(S) ∧ χ(T)] ([sc_char_meet]), and is an
    internal semilattice with unit [true]: commutative, associative,
    idempotent, at every [c] ([sc_and_comm], [sc_and_assoc],
    [sc_and_idem], [sc_and_true_l]); commutativity is also stated as
    an equation of maps [Ω × Ω -> Ω] ([omega_conj_comm]).

    The conjunction is adapted from UniMath
    CategoryTheory.SubobjectClassifier.Operations, section 2
    ([isMonic_subobject_classifier_conj_mor],
    [subobject_classifier_conj]; the file names no author), into the
    Coq-HoTT foundation; UniMath takes the monic [1 × 1 -> Ω × Ω] and
    proves no law of it. Here the monic is out of [1] itself; the
    reading at generalised elements and the laws are original.

    Contents:
    1. Where a map into [Ω] holds
    2. Conjunction
    3. Meets and the semilattice laws
    4. Examples

    Layer: Logic.

    Provenance: UniMath; module
    UniMath.CategoryTheory.SubobjectClassifier.Operations (section 2:
    `isMonic_subobject_classifier_conj_mor`, `subobject_classifier_conj`);
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 166 upstream lines;
    adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Terminal MonicEpi BinProduct Exponential.
From Quince.Logic Require Import Subobject SubobjectClassifier.

Local Open Scope hierarchy_scope.

(** * 1. Where a map into [Ω] holds *)

Section Holds.

  Context {C : PreCategory} {z : C} {tz : IsTerminal z} (O : SubobjectClassifier tz).

  Local Notation bang a := (@center _ (tz a)).
  Local Notation Ω := (sc_ob O).
  Local Notation tru := (sc_true O).

  (** [φ] holds at the generalised element [x]. *)
  Definition sc_holds {c d : C} (φ : hom c Ω) (x : hom d c) : Type
    := cat_comp x φ = cat_comp (bang d) tru.

  Lemma sc_holds_comp {c d e : C} (φ : hom c Ω) (x : hom d c) (y : hom e d)
    : sc_holds φ x -> sc_holds φ (cat_comp y x).
  Proof.
    unfold sc_holds. intro h.
    refine ((assoc _ _ _)^ @ ap (cat_comp y) h @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w tru) (bang_unique (tz := tz) _ _)).
  Qed.

  (** [φ] at [y · x] is [x · φ] at [y]. *)
  Lemma sc_holds_pre {c d e : C} (φ : hom c Ω) (x : hom d c) (y : hom e d)
    : sc_holds φ (cat_comp y x) <-> sc_holds (cat_comp x φ) y.
  Proof.
    unfold sc_holds. split; intro h.
    - exact (assoc _ _ _ @ h).
    - exact ((assoc _ _ _)^ @ h).
  Qed.

  Lemma sc_holds_top {c d : C} (x : hom d c) : sc_holds (cat_comp (bang c) tru) x.
  Proof.
    unfold sc_holds. refine (assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w tru) (bang_unique (tz := tz) _ _)).
  Qed.

  Lemma sc_holds_char_iff {c d : C} (S : Subobject c) (x : hom d c)
    : sc_holds (sc_char O S) x <-> {u : hom d (sub_dom S) & cat_comp u (sub_mor S) = x}.
  Proof.
    split.
    - exact (sc_char_factor O S x).
    - intros [u p]. destruct p. exact (sc_holds_comp _ _ u (sc_char_square O S)).
  Qed.

  (** A map holding exactly at the morphisms through [S] is [S]'s
      characteristic map. *)
  Lemma sc_char_of_holds {c : C} (S : Subobject c) (φ : hom c Ω)
    (h : forall (d : C) (x : hom d c),
         sc_holds φ x <-> {u : hom d (sub_dom S) & cat_comp u (sub_mor S) = x})
    : φ = sc_char O S.
  Proof.
    apply sc_char_unique. apply (ispullback_true tz tru _ (sub_monic S)).
    - exact (snd (h _ (sub_mor S)) (cat_id _; id_left _)).
    - intros d x e. exact (fst (h d x) e).
  Qed.

  Context (PB : Pullbacks C).

  Lemma sc_holds_sub_iff {c d : C} (φ : hom c Ω) (x : hom d c)
    : sc_holds φ x <-> {u : hom d (sub_dom (sc_sub O PB φ)) & cat_comp u (sub_mor (sc_sub O PB φ)) = x}.
  Proof.
    exact (transport (fun ψ => sc_holds ψ x <-> _) (sc_char_sub O PB φ)
             (sc_holds_char_iff (sc_sub O PB φ) x)).
  Qed.

  (** Maps into [Ω] are determined by where they hold. *)
  Theorem sc_holds_ext {c : C} (φ ψ : hom c Ω)
    (h : forall (d : C) (x : hom d c), sc_holds φ x <-> sc_holds ψ x)
    : φ = ψ.
  Proof.
    refine (sc_char_of_holds (sc_sub O PB ψ) φ _ @ sc_char_sub O PB ψ).
    intros d x. exact (iff_compose (h d x) (sc_holds_sub_iff ψ x)).
  Qed.

End Holds.

(** * 2. Conjunction *)

Section Conjunction.

  Context {C : PreCategory} {z : C} {tz : IsTerminal z} (O : SubobjectClassifier tz)
    (P : BinProducts C).

  Local Notation bang a := (@center _ (tz a)).
  Local Notation Ω := (sc_ob O).
  Local Notation tru := (sc_true O).

  Definition omega_tt : hom z (prod_ob P Ω Ω) := bp_pair (P Ω Ω) tru tru.

  Lemma omega_tt_monic : IsMonic omega_tt.
  Proof. intros d g h _. exact (bang_unique (tz := tz) g h). Qed.

  Definition omega_tt_sub : Subobject (prod_ob P Ω Ω)
    := Build_Subobject z omega_tt omega_tt_monic.

  (** UniMath's [subobject_classifier_conj]. *)
  Definition omega_conj : hom (prod_ob P Ω Ω) Ω := sc_char O omega_tt_sub.

  Definition sc_and {c : C} (φ ψ : hom c Ω) : hom c Ω
    := cat_comp (bp_pair (P Ω Ω) φ ψ) omega_conj.

  Lemma sc_and_comp {c d : C} (φ ψ : hom c Ω) (x : hom d c)
    : cat_comp x (sc_and φ ψ) = sc_and (cat_comp x φ) (cat_comp x ψ).
  Proof.
    exact (assoc _ _ _ @ ap (fun w => cat_comp w omega_conj) (bp_pair_precomp _ _ _ _)).
  Qed.

  Theorem sc_holds_and_iff {c d : C} (φ ψ : hom c Ω) (x : hom d c)
    : sc_holds O (sc_and φ ψ) x <-> sc_holds O φ x * sc_holds O ψ x.
  Proof.
    unfold sc_holds. rewrite sc_and_comp. split.
    - intro e. destruct (sc_char_factor O omega_tt_sub _ e) as [u p]. cbn in u, p.
      split.
      + refine ((bp_pair_pr1 (P Ω Ω) _ _)^ @ ap (fun w => cat_comp w _) p^ @ (assoc _ _ _)^
                @ ap (cat_comp u) (bp_pair_pr1 _ _ _) @ _).
        exact (ap (fun w => cat_comp w tru) (bang_unique (tz := tz) _ _)).
      + refine ((bp_pair_pr2 (P Ω Ω) _ _)^ @ ap (fun w => cat_comp w _) p^ @ (assoc _ _ _)^
                @ ap (cat_comp u) (bp_pair_pr2 _ _ _) @ _).
        exact (ap (fun w => cat_comp w tru) (bang_unique (tz := tz) _ _)).
    - intros [e1 e2].
      refine (ap (fun w => cat_comp w omega_conj)
                (ap011 (bp_pair (P Ω Ω)) e1 e2 @ (bp_pair_precomp _ _ _ _)^) @ _).
      exact (sc_holds_comp O _ _ (bang d) (sc_char_square O omega_tt_sub)).
  Qed.

  (** * 3. Meets and the semilattice laws *)

  Theorem sc_char_meet (PB : Pullbacks C) {c : C} (S T : Subobject c)
    : sc_char O (sub_meet PB S T) = sc_and (sc_char O S) (sc_char O T).
  Proof.
    symmetry. apply sc_char_of_holds. intros d x.
    refine (iff_compose (sc_holds_and_iff _ _ x) _). split.
    - intros [hS hT].
      destruct (fst (sc_holds_char_iff O S x) hS) as [uS pS].
      destruct (fst (sc_holds_char_iff O T x) hT) as [uT pT].
      exists (pb_lift (PB _ _ _ (sub_mor S) (sub_mor T)) uS uT (pS @ pT^)).
      exact (assoc _ _ _ @ ap (fun w => cat_comp w (sub_mor S)) (pb_lift_pr1 _ _ _ _) @ pS).
    - intros [u p]. destruct p. split; apply sc_holds_comp; apply (snd (sc_holds_char_iff _ _ _)).
      + exact (sub_meet_l PB S T).
      + exact (sub_meet_r PB S T).
  Qed.

  Context (PB : Pullbacks C).

  Lemma sc_and_comm {c : C} (φ ψ : hom c Ω) : sc_and φ ψ = sc_and ψ φ.
  Proof.
    apply (sc_holds_ext O PB). intros d x.
    refine (iff_compose (sc_holds_and_iff _ _ x) _).
    refine (iff_compose _ (iff_inverse (sc_holds_and_iff _ _ x))).
    split; intros [a b]; exact (b, a).
  Qed.

  Lemma sc_and_assoc {c : C} (φ ψ χ : hom c Ω)
    : sc_and (sc_and φ ψ) χ = sc_and φ (sc_and ψ χ).
  Proof.
    apply (sc_holds_ext O PB). intros d x. split.
    - intro h. destruct (fst (sc_holds_and_iff _ _ x) h) as [h1 h2].
      destruct (fst (sc_holds_and_iff _ _ x) h1) as [a b].
      exact (snd (sc_holds_and_iff _ _ x) (a, snd (sc_holds_and_iff _ _ x) (b, h2))).
    - intro h. destruct (fst (sc_holds_and_iff _ _ x) h) as [h1 h2].
      destruct (fst (sc_holds_and_iff _ _ x) h2) as [b c'].
      exact (snd (sc_holds_and_iff _ _ x) (snd (sc_holds_and_iff _ _ x) (h1, b), c')).
  Qed.

  Lemma sc_and_idem {c : C} (φ : hom c Ω) : sc_and φ φ = φ.
  Proof.
    apply (sc_holds_ext O PB). intros d x. split.
    - intro h. exact (fst (fst (sc_holds_and_iff _ _ x) h)).
    - intro h. exact (snd (sc_holds_and_iff _ _ x) (h, h)).
  Qed.

  Lemma sc_and_true_l {c : C} (φ : hom c Ω) : sc_and (cat_comp (bang c) tru) φ = φ.
  Proof.
    apply (sc_holds_ext O PB). intros d x. split.
    - intro h. exact (snd (fst (sc_holds_and_iff _ _ x) h)).
    - intro h. exact (snd (sc_holds_and_iff _ _ x) (sc_holds_top O x, h)).
  Qed.

  (** Commutativity as an equation of maps [Ω × Ω -> Ω]. *)
  Corollary omega_conj_comm
    : cat_comp (bp_pair (P Ω Ω) (bp_pr2 (P Ω Ω)) (bp_pr1 (P Ω Ω))) omega_conj = omega_conj.
  Proof.
    refine (sc_and_comm _ _ @ _). unfold sc_and.
    refine (ap (fun w => cat_comp w omega_conj) _ @ id_left _).
    apply bp_unique.
    - exact (bp_pair_pr1 _ _ _ @ (id_left _)^).
    - exact (bp_pair_pr2 _ _ _ @ (id_left _)^).
  Qed.

End Conjunction.

(** * 4. Examples *)

Example sc_holds_unfold {C : PreCategory} {z : C} {tz : IsTerminal z}
  (O : SubobjectClassifier tz) {c d : C} (φ : hom c (sc_ob O)) (x : hom d c)
  : sc_holds O φ x = (cat_comp x φ = cat_comp (@center _ (tz d)) (sc_true O)) := idpath.

Example omega_conj_unfold {C : PreCategory} {z : C} {tz : IsTerminal z}
  (O : SubobjectClassifier tz) (P : BinProducts C)
  : omega_conj O P = sc_char O (omega_tt_sub O P) := idpath.

Example omega_tt_sub_mor {C : PreCategory} {z : C} {tz : IsTerminal z}
  (O : SubobjectClassifier tz) (P : BinProducts C)
  : sub_mor (omega_tt_sub O P) = bp_pair (P (sc_ob O) (sc_ob O)) (sc_true O) (sc_true O)
  := idpath.

Example sc_and_unfold {C : PreCategory} {z : C} {tz : IsTerminal z}
  (O : SubobjectClassifier tz) (P : BinProducts C) {c : C} (φ ψ : hom c (sc_ob O))
  : sc_and O P φ ψ = cat_comp (bp_pair (P (sc_ob O) (sc_ob O)) φ ψ) (omega_conj O P)
  := idpath.
