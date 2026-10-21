(** The natural model of a split type-category. Over the presheaf of
    terms of [SectionTerms], the generic term in [Γ.A] is the type
    [π_A*A] with the diagonal [δ_A : Γ.A -> Γ.A.π_A*A] as its section.
    It makes the typing representable: a map [d -> Γ.A] is a map
    [s : d -> Γ] with a term of type [s*A], the inverse sending
    [(s, (B, σ))] to [σ · Δ · q(s, A)]. The q-morphisms are compatible
    with these terms, [te_A[q(f, A)] = te_{f*A}], so by
    [compatible_qmor_unique] the split type-category of this natural
    model is the one it was built from.

    Original, following Ahrens, Lumsdaine and Voevodsky, "Categorical
    structures for type theory in univalent foundations", arXiv
    1705.04310v2, Construction 3.15 (page 9): "the universal element
    [te_A] is the pair [(π_A*A, δ_{π_A})], where [δ_{π_A}] is the
    diagonal map of the pullback square for [A] and [π_A]", the
    verification left there to the formalization. The round trip on
    split type-categories is the half of Construction 3.17 that needs
    no univalence, and the observation the paper (page 9) credits to
    Hofmann, that going from q-morphism structures to term-structures
    and back yields the original; the other half is the concept map's
    (c2b).

    Contents:
    1. The generic term
    2. Representability
    3. The natural model
    4. Compatibility and the round trip

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, NaturalTransformation,
    Equalizer; TypeTheory CwF, NaturalModel, TypeCategory,
    TypeCategoryLift, TypeCategoryOfModel, SectionTerms; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Equalizer.
From Quince.TypeTheory Require Import CwF NaturalModel TypeCategory TypeCategoryLift
  TypeCategoryOfModel SectionTerms.

Section ModelOfTypeCategory.

  Context `{Funext} {C : PreCategory} (T : SplitTypeCat C).

  Local Notation X := (stc_objext T).
  Local Notation Z := (stc_qmor T).
  Local Notation Ty := (ox_ty X).
  Local Notation Tm := (stc_tm T).

  (** * 1. The generic term *)

  (** [te_A := (π_A*A, δ_A)]. *)
  Definition stc_te (Γ : C) (A : Ty Γ) : Tm (ox_ext X Γ A)
    := (ty_subst Ty (ox_proj X Γ A) A; (qm_diag Z Γ A; qm_lift_proj Z _ A _ _ _)).

  Example stc_te_type (Γ : C) (A : Ty Γ)
    : stc_typing T _ (stc_te Γ A) = ty_subst Ty (ox_proj X Γ A) A := idpath.

  (** * 2. Representability *)

  Section Fibre.

    Context {Γ d : C} (A : Ty Γ).

    (** [(s, (B, σ)) ↦ σ · Δ · q(s, A)]. *)
    Definition stc_unpair (w : repn_fiber (stc_typing T) A d) : hom d (ox_ext X Γ A)
      := cat_comp w.2.1.2.1 (cat_comp (ext_delta X w.2.2) (qm_q Z w.1 A)).

    Definition stc_unpair_comm (u : hom d (ox_ext X Γ A))
      : cat_comp u (ox_proj X Γ A) = cat_comp (cat_id d) (cat_comp u (ox_proj X Γ A))
      := (id_left _)^.

    (** [u ↦ (u · π_A, ((u · π_A)*A, the lift of (u, 1)))]. *)
    Definition stc_fibre_of (u : hom d (ox_ext X Γ A)) : repn_fiber (stc_typing T) A d
      := (cat_comp u (ox_proj X Γ A);
          ((ty_subst Ty (cat_comp u (ox_proj X Γ A)) A;
            (qm_lift Z _ A u (cat_id d) (stc_unpair_comm u); qm_lift_proj Z _ A _ _ _));
           idpath)).

    Example stc_unpair_fibre_of (u : hom d (ox_ext X Γ A))
      : stc_unpair (stc_fibre_of u)
        = cat_comp (qm_lift Z _ A u (cat_id d) (stc_unpair_comm u))
            (cat_comp (cat_id _) (qm_q Z (cat_comp u (ox_proj X Γ A)) A))
      := idpath.

    Lemma stc_unpair_proj (w : repn_fiber (stc_typing T) A d)
      : cat_comp (stc_unpair w) (ox_proj X Γ A) = w.1.
    Proof.
      destruct w as [s [[B [σ hσ]] e]]; unfold stc_unpair; cbn in *.
      rewrite !assoc', (qm_comm Z s A), (assoc (ext_delta _ _)), ext_delta_proj, assoc, hσ.
      exact (id_left _).
    Qed.

    Lemma isequiv_stc_unpair : IsEquiv stc_unpair.
    Proof.
      snapply (isequiv_adjointify _ stc_fibre_of).
      - intro u. unfold stc_unpair; cbn. rewrite id_left. exact (qm_lift_q Z _ A _ _ _).
      - intro w. apply path_repn_fiber.
        + exact (stc_unpair_proj w).
        + destruct w as [s [[B [σ hσ]] e]]; cbn in e.
          refine (path_stc_tm T
                    (ap (fun t => ty_subst Ty t A) (stc_unpair_proj (s; ((B; (σ; hσ)); e))) @ e^)
                    _ _ _); cbn.
          rewrite <- ext_delta_concat, assoc.
          rewrite (qm_lift_path Z (stc_unpair_proj (s; ((B; (σ; hσ)); e))) A _ _ _
                     (stc_unpair_proj _ @ (id_left _)^)).
          refine (ap (fun v => cat_comp v _)
                    (qm_lift_unique Z s A _ _ _ (cat_comp σ (ext_delta X e)) _ _)^
                  @ _).
          * exact (assoc' _ _ _).
          * rewrite assoc', ext_delta_proj. exact hσ.
          * exact (assoc' _ _ _ @ ext_delta_cancel X e e^ σ).
    Qed.

    (** The representability map is the inverse of [stc_unpair]. *)
    Lemma stc_unpair_repn_map (u : hom d (ox_ext X Γ A))
      : stc_unpair (repn_map (stc_typing T) (ox_proj X Γ A) (stc_te Γ A) idpath d u) = u.
    Proof.
      unfold stc_unpair; cbn.
      rewrite (qm_comp Z (ox_proj X Γ A) u A), (assoc (ext_delta _ _)), ext_delta_concat.
      rewrite ext_delta_loop, (id_left (cat_comp (qm_q Z u _) _)), assoc, qm_lift_q, assoc'.
      unfold qm_diag. rewrite qm_lift_q. exact (id_right _).
    Qed.

  End Fibre.

  Lemma isequiv_stc_repn_map (Γ : C) (A : Ty Γ) (d : C)
    : IsEquiv (repn_map (stc_typing T) (ox_proj X Γ A) (stc_te Γ A) idpath d).
  Proof.
    pose (E := isequiv_stc_unpair (d := d) A).
    refine (isequiv_homotopic (@equiv_inv _ _ _ E) _). intro u.
    exact (ap (stc_unpair A)^-1 (stc_unpair_repn_map A u)^ @ eissect (stc_unpair A) _).
  Qed.

  Definition stc_representability : Representability (stc_typing T)
    := @Build_Representability _ C _ _ (stc_typing T) (ox_ext X) (ox_proj X) stc_te
         (fun Γ A => idpath) isequiv_stc_repn_map.

  (** * 3. The natural model *)

  Definition stc_nm : NaturalModel C := Build_NaturalModel _ C Ty Tm (stc_typing T) stc_representability.

  Example stc_nm_ext (Γ : C) (A : Ty Γ) : nm_ext stc_nm Γ A = ox_ext X Γ A := idpath.

  Example stc_nm_q (Γ : C) (A : Ty Γ) : nm_q stc_nm Γ A = stc_te Γ A := idpath.

  (** * 4. Compatibility and the round trip *)

  Definition stc_te_q_path {Γ Γ' : C} (f : hom Γ' Γ) (A : Ty Γ)
    : ty_subst Ty (qm_q Z f A) (ty_subst Ty (ox_proj X Γ A) A)
      = ty_subst Ty (ox_proj X Γ' (ty_subst Ty f A)) (ty_subst Ty f A).
  Proof.
    exact ((ty_subst_comp Ty _ _ A)^ @ ap (fun t => ty_subst Ty t A) (qm_comm Z f A)
           @ ty_subst_comp Ty _ _ A).
  Defined. (* data: [stc_te_q] reads the path through [unfold] *)

  (** [Δ · q(π_{f*A}, f*A) · q(f, A) = q(q(f, A), π_A*A) · q(π_A, A)]. *)
  Lemma stc_te_q_square {Γ Γ' : C} (f : hom Γ' Γ) (A : Ty Γ)
    : cat_comp (ext_delta X (stc_te_q_path f A))
        (cat_comp (qm_q Z (ox_proj X Γ' (ty_subst Ty f A)) (ty_subst Ty f A)) (qm_q Z f A))
      = cat_comp (qm_q Z (qm_q Z f A) (ty_subst Ty (ox_proj X Γ A) A)) (qm_q Z (ox_proj X Γ A) A).
  Proof.
    unfold stc_te_q_path. rewrite <- !ext_delta_concat, !assoc'.
    rewrite <- (qm_comp Z f), <- qm_q_path, (qm_comp Z (ox_proj X Γ A)), assoc.
    rewrite ext_delta_concat, ext_delta_loop. exact (id_left _).
  Qed.

  (** [te_A[q(f, A)] = te_{f*A}]. *)
  Theorem stc_te_q {Γ Γ' : C} (f : hom Γ' Γ) (A : Ty Γ)
    : ty_subst Tm (qm_q Z f A) (stc_te Γ A) = stc_te Γ' (ty_subst Ty f A).
  Proof.
    apply (path_stc_tm T (stc_te_q_path f A)); cbn.
    apply (qm_hom_ext Z (ox_proj X Γ' (ty_subst Ty f A))).
    - unfold qm_diag. rewrite qm_lift_q. apply (qm_hom_ext Z f A).
      + rewrite !assoc', stc_te_q_square, assoc, qm_lift_q, assoc', qm_lift_q, id_right.
        exact (id_left _)^.
      + rewrite !assoc', qm_comm, (assoc (ext_delta _ _)), ext_delta_proj, assoc, !qm_lift_proj.
        reflexivity.
    - rewrite assoc', ext_delta_proj, !qm_lift_proj. reflexivity.
  Qed.

End ModelOfTypeCategory.

(** The split type-category of the natural model of [T] is [T]. *)
Theorem stc_nm_round_trip `{Funext} {C : PreCategory} (T : SplitTypeCat C)
  : nm_split_type_cat (stc_nm T) = T.
Proof.
  destruct T as [[Ty ext p] Z].
  pose (T' := Build_SplitTypeCat _ C (Build_ObjExt _ C Ty ext p) Z).
  pose (hZ := fun Γ Γ' f A => @stc_te_q _ C T' Γ Γ' f A : _ = nm_q (stc_nm T') _ _).
  apply (ap (Build_SplitTypeCat _ C _)).
  exact (path_qmor (X := nm_objext (stc_nm T')) Z (nm_qmor (stc_nm T'))
           (fun Γ Γ' f A => compatible_qmor_unique (stc_nm T') Z hZ f A))^.
Qed.
