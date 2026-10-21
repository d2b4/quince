(** The split type-category of a natural model. The types, extensions
    and projections of a natural model [p : Tm -> Ty] form an object
    extension structure, and [q(f, A) := (π_{f*A} · f, q_{f*A})], the
    pairing into [Γ.A], is a q-morphism structure over it: its square is
    a pullback, the map of [(h, k)] being [(k, q_A[h])], and it is split.
    It is compatible with the terms, [q_A[q(f, A)] = q_{f*A}], and is the
    only q-morphism structure that is.

    Original, following Ahrens, Lumsdaine and Voevodsky, "Categorical
    structures for type theory in univalent foundations", arXiv
    1705.04310v2, Definition 3.11 and Construction 3.13 (pages 8-9),
    whose verification is left there as "routine calculation"; the
    uniqueness is the half of Construction 3.17 that needs no
    univalence. A natural model is the term-structure of Definition 3.5
    together with its object extension.

    Contents:
    1. The object extension of a natural model
    2. The q-morphisms
    3. The split laws
    4. Uniqueness of compatible q-morphisms
    5. The universe model

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, NaturalTransformation,
    Equalizer; TypeTheory CwF, NaturalModel, NaturalModelUniverse,
    TypeCategory; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Equalizer.
From Quince.TypeTheory Require Import CwF NaturalModel NaturalModelUniverse TypeCategory.

Section OfModel.

  Context `{Funext} {C : PreCategory} (M : NaturalModel C).

  Local Notation Ty := (nm_ty M).
  Local Notation Tm := (nm_tm M).
  Local Notation q := (nm_q M).

  (** * 1. The object extension of a natural model *)

  Definition nm_objext : ObjExt C := Build_ObjExt _ C Ty (nm_ext M) (nm_p M).

  Example nm_objext_proj (Γ : C) (A : Ty Γ) : ox_proj nm_objext Γ A = nm_p M Γ A := idpath.

  (** [q_A[Δ_e] = q_B]. *)
  Lemma nm_q_delta {Γ : C} {A B : Ty Γ} (e : B = A)
    : ty_subst Tm (ext_delta nm_objext e) (q Γ A) = q Γ B.
  Proof. destruct e. exact (ty_subst_id Tm _). Qed.

  (** * 2. The q-morphisms *)

  (** [q_{f*A}] has type [A[π_{f*A} · f]]. *)
  Definition nm_qq_type {Γ Γ' : C} (f : hom Γ' Γ) (A : Ty Γ)
    : nm_typing M _ (q Γ' (ty_subst Ty f A)) = ty_subst Ty (cat_comp (nm_p M Γ' (ty_subst Ty f A)) f) A
    := nm_q_type M Γ' (ty_subst Ty f A) @ (ty_subst_comp Ty _ f A)^.

  (** [q(f, A) := (π_{f*A} · f, q_{f*A})]. *)
  Definition nm_qq {Γ Γ' : C} (f : hom Γ' Γ) (A : Ty Γ)
    : hom (nm_ext M Γ' (ty_subst Ty f A)) (nm_ext M Γ A)
    := nm_pair M (cat_comp (nm_p M Γ' (ty_subst Ty f A)) f) (q Γ' (ty_subst Ty f A)) (nm_qq_type f A).

  Lemma nm_qq_comm {Γ Γ' : C} (f : hom Γ' Γ) (A : Ty Γ)
    : cat_comp (nm_qq f A) (nm_p M Γ A) = cat_comp (nm_p M Γ' (ty_subst Ty f A)) f.
  Proof. exact (nm_p_pair M _ _ _). Qed.

  (** Compatibility with the terms: [q_A[q(f, A)] = q_{f*A}]. *)
  Lemma nm_qq_q {Γ Γ' : C} (f : hom Γ' Γ) (A : Ty Γ)
    : ty_subst Tm (nm_qq f A) (q Γ A) = q Γ' (ty_subst Ty f A).
  Proof. exact (nm_q_pair M _ _ _). Qed.

  Section Universal.

    Context {Γ Γ' d : C} (f : hom Γ' Γ) (A : Ty Γ) (h : hom d (nm_ext M Γ A)) (k : hom d Γ')
      (hk : cat_comp h (nm_p M Γ A) = cat_comp k f).

    Definition nm_qq_over : nm_typing M d (ty_subst Tm h (q Γ A)) = ty_subst Ty k (ty_subst Ty f A)
      := repn_over (nm_typing M) (nm_p M Γ A) (q Γ A) (nm_q_type M Γ A) h
         @ ap (fun s => ty_subst Ty s A) hk @ ty_subst_comp Ty k f A.

    (** The map of [(h, k)] into [Γ'.f*A]: [(k, q_A[h])]. *)
    Definition nm_qq_lift : hom d (nm_ext M Γ' (ty_subst Ty f A))
      := nm_pair M k (ty_subst Tm h (q Γ A)) nm_qq_over.

    Lemma nm_qq_lift_q : cat_comp nm_qq_lift (nm_qq f A) = h.
    Proof.
      apply nm_hom_ext.
      - refine (assoc' _ _ _ @ ap (cat_comp nm_qq_lift) (nm_qq_comm f A) @ _).
        refine (assoc _ _ _ @ ap (fun s => cat_comp s f) (nm_p_pair M _ _ _) @ hk^).
      - refine (ty_subst_comp Tm _ _ _ @ ap (ty_subst Tm nm_qq_lift) (nm_qq_q f A) @ _).
        exact (nm_q_pair M _ _ _).
    Qed.

    Lemma nm_qq_lift_unique (u : hom d (nm_ext M Γ' (ty_subst Ty f A)))
      (h1 : cat_comp u (nm_qq f A) = h) (h2 : cat_comp u (nm_p M Γ' (ty_subst Ty f A)) = k)
      : u = nm_qq_lift.
    Proof.
      apply nm_pair_unique.
      - exact h2.
      - refine (ap (ty_subst Tm u) (nm_qq_q f A)^ @ (ty_subst_comp Tm _ _ _)^ @ _).
        exact (ap (fun s => ty_subst Tm s (q Γ A)) h1).
    Qed.

  End Universal.

  Lemma nm_qq_pullback {Γ Γ' : C} (f : hom Γ' Γ) (A : Ty Γ)
    : IsPullback (nm_p M Γ A) f (nm_qq f A) (nm_p M Γ' (ty_subst Ty f A)).
  Proof.
    split.
    - exact (nm_qq_comm f A).
    - intros d h k hk. snapply Build_Contr.
      + exact (nm_qq_lift f A h k hk; (nm_qq_lift_q f A h k hk, nm_p_pair M _ _ _)).
      + intros [u [h1 h2]]. apply path_sigma_hprop. exact (nm_qq_lift_unique f A h k hk u h1 h2)^.
  Qed.

  (** * 3. The split laws *)

  Lemma nm_qq_id (Γ : C) (A : Ty Γ) : nm_qq (cat_id Γ) A = ext_delta nm_objext (ty_subst_id Ty A).
  Proof.
    apply nm_hom_ext.
    - exact (nm_qq_comm _ A @ id_right _ @ (ext_delta_proj nm_objext _)^).
    - exact (nm_qq_q _ A @ (nm_q_delta _)^).
  Qed.

  Lemma nm_qq_comp_proj {Γ Γ' Γ'' : C} (f : hom Γ' Γ) (f' : hom Γ'' Γ') (A : Ty Γ)
    : cat_comp (cat_comp (nm_qq f' (ty_subst Ty f A)) (nm_qq f A)) (nm_p M Γ A)
      = cat_comp (nm_p M Γ'' (ty_subst Ty f' (ty_subst Ty f A))) (cat_comp f' f).
  Proof.
    refine (assoc' _ _ _ @ ap (cat_comp _) (nm_qq_comm f A) @ assoc _ _ _ @ _).
    exact (ap (fun s => cat_comp s f) (nm_qq_comm f' _) @ assoc' _ _ _).
  Qed.

  Lemma nm_qq_comp {Γ Γ' Γ'' : C} (f : hom Γ' Γ) (f' : hom Γ'' Γ') (A : Ty Γ)
    : nm_qq (cat_comp f' f) A
      = cat_comp (ext_delta nm_objext (ty_subst_comp Ty f' f A))
          (cat_comp (nm_qq f' (ty_subst Ty f A)) (nm_qq f A)).
  Proof.
    apply nm_hom_ext.
    - refine (nm_qq_comm _ A @ _).
      refine (ap (fun s => cat_comp s (cat_comp f' f)) (ext_delta_proj nm_objext _)^ @ assoc' _ _ _ @ _).
      exact (ap (cat_comp _) (nm_qq_comp_proj f f' A)^ @ assoc _ _ _).
    - refine (nm_qq_q _ A @ (nm_q_delta _)^ @ _ @ (ty_subst_comp Tm _ _ _)^).
      apply (ap (ty_subst Tm _)).
      exact ((nm_qq_q f' _)^ @ ap (ty_subst Tm _) (nm_qq_q f A)^ @ (ty_subst_comp Tm _ _ _)^).
  Qed.

  Definition nm_qmor : QMor nm_objext
    := @Build_QMor _ C nm_objext (@nm_qq) (@nm_qq_pullback) nm_qq_id (@nm_qq_comp).

  (** The split type-category of a natural model. *)
  Definition nm_split_type_cat : SplitTypeCat C := Build_SplitTypeCat _ C nm_objext nm_qmor.

  Example nm_split_type_cat_q {Γ Γ' : C} (f : hom Γ' Γ) (A : Ty Γ)
    : qm_q (stc_qmor nm_split_type_cat) f A = nm_qq f A := idpath.

  (** * 4. Uniqueness of compatible q-morphisms *)

  (** A q-morphism structure is compatible with the terms when
      [q_A[q(f, A)] = q_{f*A}]. *)
  Definition IsCompatible (Z : QMor nm_objext) : Type
    := forall (Γ Γ' : C) (f : hom Γ' Γ) (A : Ty Γ),
         ty_subst Tm (qm_q Z f A) (q Γ A) = q Γ' (ty_subst Ty f A).

  Lemma iscompatible_nm_qmor : IsCompatible nm_qmor.
  Proof. intros Γ Γ' f A. exact (nm_qq_q f A). Qed.

  Theorem compatible_qmor_unique (Z : QMor nm_objext) (hZ : IsCompatible Z) {Γ Γ' : C}
    (f : hom Γ' Γ) (A : Ty Γ)
    : qm_q Z f A = nm_qq f A.
  Proof.
    apply nm_pair_unique.
    - exact (qm_comm Z f A).
    - exact (hZ Γ Γ' f A).
  Qed.

  (** The compatible q-morphism structures form a contractible type. *)
  Theorem contr_compatible_qmor : Contr {Z : QMor nm_objext & IsCompatible Z}.
  Proof.
    snapply (Build_Contr _ (nm_qmor; iscompatible_nm_qmor)).
    intros [Z hZ]. apply path_sigma_hprop. apply path_qmor.
    intros Γ Γ' f A. exact (compatible_qmor_unique Z hZ f A)^.
  Qed.

End OfModel.

(** * 5. The universe model *)

(** In the universe model, [q(f, A)] sends [(γ', a)] to [(f γ', a)]. *)
Example univ_qq `{Funext} (U : HSet) (El : U -> HSet) {Γ Γ' : HSet} (f : Γ' -> Γ) (A : Γ -> U)
  (z : univ_ext U El Γ' (A o f))
  : (nm_qq (univ_nm U El) f A z).1 = f z.1 := idpath.
