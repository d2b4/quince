(** Glued comprehension as a pullback. For a functor [F : D -> C], a
    map [φ : Γ -> FX] and [r : Y -> X] in [D], a square [π · φ = κ · Fr]
    from [E] is a pullback of [Fr] along [φ] when every [m : Δ -> Γ]
    and [k : Δ -> FY] with [m · φ = k · Fr] factor uniquely through it
    ([GluePb]). Such pullbacks paste ([gpb_paste]), move along an
    isomorphism of [Y] over [X] ([gpb_iso_base]) and of [E]
    ([gpb_iso_top]), and two pullbacks of the same map are isomorphic by
    the comparison map ([gpb_iso]), the only map commuting with both
    legs.

    For a pseudo cwf-morphism [Q : N -> M], the comprehension
    [(Γ.A, X.B, φ⁺)] of a glued type [(A, B, ψ)] over [(Γ, X, φ)] is a
    pullback of [F(p) : F(X.B) -> FX] along [φ] ([glue_ext_pb]), from
    the lift of [CwFGlueLift]; its map [φ⁺] is the map of contexts of
    [ψ] followed by [φ⁺] for the glued type [(Q(B)[φ], B, id)]
    ([glue_plus_iso]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules.

    Contents:
    1. Pullbacks along a functor
    2. The glued comprehension as a pullback

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso FullyFaithful.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFTypeCat CwFTySubst CwFPseudoMor
  CwFPseudoWeaken CwFGlueTy CwFGlueLift.

(** * 1. Pullbacks along a functor *)

Section Pb.

  Context {C D : PreCategory} (F : Functor D C).

  Record GluePb {Γ : C} {X Y : D} (φ : hom Γ (F X)) (r : hom Y X) {E : C} (pe : hom E Γ)
    (ke : hom E (F Y)) := {
    gpb_sq : cat_comp pe φ = cat_comp ke (fmor F r) ;
    gpb_lift : forall (Δ : C) (m : hom Δ Γ) (k : hom Δ (F Y)),
      cat_comp m φ = cat_comp k (fmor F r) -> hom Δ E ;
    gpb_lift_pi : forall (Δ : C) (m : hom Δ Γ) (k : hom Δ (F Y))
      (h : cat_comp m φ = cat_comp k (fmor F r)), cat_comp (gpb_lift Δ m k h) pe = m ;
    gpb_lift_kappa : forall (Δ : C) (m : hom Δ Γ) (k : hom Δ (F Y))
      (h : cat_comp m φ = cat_comp k (fmor F r)), cat_comp (gpb_lift Δ m k h) ke = k ;
    gpb_unique : forall (Δ : C) (l l' : hom Δ E),
      cat_comp l pe = cat_comp l' pe -> cat_comp l ke = cat_comp l' ke -> l = l' }.

  Arguments gpb_sq {Γ X Y φ r E pe ke} g : rename.
  Arguments gpb_lift {Γ X Y φ r E pe ke} g {Δ} m k h : rename.
  Arguments gpb_lift_pi {Γ X Y φ r E pe ke} g {Δ} m k h : rename.
  Arguments gpb_lift_kappa {Γ X Y φ r E pe ke} g {Δ} m k h : rename.
  Arguments gpb_unique {Γ X Y φ r E pe ke} g {Δ} l l' _ _ : rename.

  Context {Γ : C} {X : D} (φ : hom Γ (F X)).

  (** Pasting: a pullback of [Fr'] along [ke] over a pullback of [Fr] along [φ]. *)
  Definition gpb_paste {Y Y' : D} {r : hom Y X} {r' : hom Y' Y} {E E' : C} {pe : hom E Γ}
    {ke : hom E (F Y)} {pe' : hom E' E} {ke' : hom E' (F Y')}
    (G : GluePb φ r pe ke) (G' : GluePb ke r' pe' ke')
    : GluePb φ (cat_comp r' r) (cat_comp pe' pe) ke'.
  Proof.
    assert (sq : forall (Δ : C) (m : hom Δ Γ) (k : hom Δ (F Y')),
               cat_comp m φ = cat_comp k (fmor F (cat_comp r' r))
               -> cat_comp m φ = cat_comp (cat_comp k (fmor F r')) (fmor F r)).
    { intros Δ m k h. exact (h @ ap (cat_comp k) (fmor_comp F r' r) @ assoc _ _ _). }
    snapply Build_GluePb.
    - refine (assoc' _ _ _ @ ap (cat_comp pe') (gpb_sq G) @ assoc _ _ _ @ _).
      refine (ap (fun w => cat_comp w _) (gpb_sq G') @ assoc' _ _ _ @ _).
      exact (ap (cat_comp ke') (fmor_comp F r' r)^).
    - intros Δ m k h.
      exact (gpb_lift G' (gpb_lift G m _ (sq Δ m k h)) k (gpb_lift_kappa G _ _ _)).
    - intros Δ m k h; cbn.
      refine (assoc _ _ _ @ ap (fun w => cat_comp w pe) (gpb_lift_pi G' _ _ _) @ _).
      exact (gpb_lift_pi G _ _ _).
    - intros Δ m k h. exact (gpb_lift_kappa G' _ _ _).
    - intros Δ l l' e e'.
      refine (gpb_unique G' l l' _ e').
      apply (gpb_unique G).
      + exact (assoc' _ _ _ @ e @ assoc _ _ _).
      + refine (assoc' _ _ _ @ ap (cat_comp l) (gpb_sq G') @ assoc _ _ _ @ _).
        refine (ap (fun w => cat_comp w _) e' @ _).
        exact (assoc' _ _ _ @ ap (cat_comp l') (gpb_sq G')^ @ assoc _ _ _).
  Defined. (* data: its lift is used by the pasted pullback *)

  Example gpb_paste_lift {Y Y' : D} {r : hom Y X} {r' : hom Y' Y} {E E' : C} {pe : hom E Γ}
    {ke : hom E (F Y)} {pe' : hom E' E} {ke' : hom E' (F Y')}
    (G : GluePb φ r pe ke) (G' : GluePb ke r' pe' ke') {Δ : C} (m : hom Δ Γ) (k : hom Δ (F Y'))
    (h : cat_comp m φ = cat_comp k (fmor F (cat_comp r' r)))
    : cat_comp (gpb_lift (gpb_paste G G') m k h) pe' = gpb_lift G m (cat_comp k (fmor F r')) _
    := gpb_lift_pi G' _ _ _.

  (** Along an isomorphism [j : Y' ≅ Y] with [j · r = r']. *)
  Definition gpb_iso_base {Y Y' : D} {r : hom Y X} {r' : hom Y' X} (j : Iso Y' Y)
    (ej : cat_comp (iso_mor j) r = r') {E : C} {pe : hom E Γ} {ke : hom E (F Y)}
    (G : GluePb φ r pe ke)
    : GluePb φ r' pe (cat_comp ke (fmor F (iso_inv (iso_is_iso j)))).
  Proof.
    assert (er : cat_comp (iso_inv (iso_is_iso j)) r' = r).
    { refine (ap (cat_comp _) ej^ @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w r) (iso_retr (iso_is_iso j)) @ id_left _). }
    snapply Build_GluePb.
    - refine (gpb_sq G @ ap (cat_comp ke) (ap (fmor F) er^ @ fmor_comp F _ _) @ assoc _ _ _).
    - intros Δ m k h. refine (gpb_lift G m (cat_comp k (fmor F (iso_mor j))) _).
      exact (h @ ap (cat_comp k) (ap (fmor F) ej^ @ fmor_comp F _ _) @ assoc _ _ _).
    - intros Δ m k h. exact (gpb_lift_pi G _ _ _).
    - intros Δ m k h.
      refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (gpb_lift_kappa G _ _ _) @ _).
      refine (assoc' _ _ _ @ ap (cat_comp k) ((fmor_comp F _ _)^ @ ap (fmor F) _ @ fmor_id F _)
              @ id_right _).
      exact (iso_sect (iso_is_iso j)).
    - intros Δ l l' e e'. apply (gpb_unique G l l' e).
      pose proof (ap (fun w => cat_comp w (fmor F (iso_mor j))) e') as e''.
      cbv beta in e''.
      rewrite <- !assoc, <- (fmor_comp F), (iso_retr (iso_is_iso j)), (fmor_id F),
        !id_right in e''.
      exact e''.
  Defined. (* data: its lift is the lift of [G] at [k · Fj] *)

  Example gpb_iso_base_lift {Y Y' : D} {r : hom Y X} {r' : hom Y' X} (j : Iso Y' Y)
    (ej : cat_comp (iso_mor j) r = r') {E : C} {pe : hom E Γ} {ke : hom E (F Y)}
    (G : GluePb φ r pe ke) {Δ : C} (m : hom Δ Γ) (k : hom Δ (F Y'))
    (h : cat_comp m φ = cat_comp k (fmor F r'))
    : gpb_lift (gpb_iso_base j ej G) m k h = gpb_lift G m (cat_comp k (fmor F (iso_mor j))) _
    := idpath.

  (** Along an isomorphism [i : E' ≅ E]. *)
  Definition gpb_iso_top {Y : D} {r : hom Y X} {E E' : C} {pe : hom E Γ} {ke : hom E (F Y)}
    (i : Iso E' E) (G : GluePb φ r pe ke)
    : GluePb φ r (cat_comp (iso_mor i) pe) (cat_comp (iso_mor i) ke).
  Proof.
    snapply Build_GluePb.
    - exact (assoc' _ _ _ @ ap (cat_comp _) (gpb_sq G) @ assoc _ _ _).
    - intros Δ m k h. exact (cat_comp (gpb_lift G m k h) (iso_inv (iso_is_iso i))).
    - intros Δ m k h.
      refine (assoc _ _ _ @ ap (fun w => cat_comp w pe) (assoc' _ _ _) @ _).
      rewrite (iso_retr (iso_is_iso i)), id_right. exact (gpb_lift_pi G _ _ _).
    - intros Δ m k h.
      refine (assoc _ _ _ @ ap (fun w => cat_comp w ke) (assoc' _ _ _) @ _).
      rewrite (iso_retr (iso_is_iso i)), id_right. exact (gpb_lift_kappa G _ _ _).
    - intros Δ l l' e e'.
      refine ((id_right l)^ @ ap (cat_comp l) (iso_sect (iso_is_iso i))^ @ assoc _ _ _ @ _).
      refine (_ @ (assoc _ _ _)^ @ ap (cat_comp l') (iso_sect (iso_is_iso i)) @ id_right l').
      apply (ap (fun w => cat_comp w _)).
      exact (gpb_unique G _ _ (assoc' _ _ _ @ e @ assoc _ _ _) (assoc' _ _ _ @ e' @ assoc _ _ _)).
  Defined. (* data: its lift is the lift of [G] followed by [i⁻¹] *)

  (** The comparison of two pullbacks of the same map. *)
  Section Compare.

    Context {Y : D} {r : hom Y X} {E E' : C} {pe : hom E Γ} {ke : hom E (F Y)} {pe' : hom E' Γ}
      {ke' : hom E' (F Y)} (G : GluePb φ r pe ke) (G' : GluePb φ r pe' ke').

    Definition gpb_cmp : hom E E' := gpb_lift G' pe ke (gpb_sq G).

    Lemma gpb_cmp_pi : cat_comp gpb_cmp pe' = pe.
    Proof. exact (gpb_lift_pi G' _ _ _). Qed.

    Lemma gpb_cmp_kappa : cat_comp gpb_cmp ke' = ke.
    Proof. exact (gpb_lift_kappa G' _ _ _). Qed.

    (** A map commuting with both legs is the comparison. *)
    Lemma gpb_cmp_unique (l : hom E E') (e : cat_comp l pe' = pe) (e' : cat_comp l ke' = ke)
      : l = gpb_cmp.
    Proof.
      exact (gpb_unique G' l gpb_cmp (e @ gpb_cmp_pi^) (e' @ gpb_cmp_kappa^)).
    Qed.

  End Compare.

  Lemma gpb_cmp_cmp {Y : D} {r : hom Y X} {E E' : C} {pe : hom E Γ} {ke : hom E (F Y)}
    {pe' : hom E' Γ} {ke' : hom E' (F Y)} (G : GluePb φ r pe ke) (G' : GluePb φ r pe' ke')
    : cat_comp (gpb_cmp G G') (gpb_cmp G' G) = cat_id E.
  Proof.
    apply (gpb_unique G).
    - refine (assoc' _ _ _ @ ap (cat_comp _) (gpb_cmp_pi G' G) @ gpb_cmp_pi G G' @ _).
      exact (id_left _)^.
    - refine (assoc' _ _ _ @ ap (cat_comp _) (gpb_cmp_kappa G' G) @ gpb_cmp_kappa G G' @ _).
      exact (id_left _)^.
  Qed.

  (** Two pullbacks of the same map are isomorphic. *)
  Definition gpb_iso {Y : D} {r : hom Y X} {E E' : C} {pe : hom E Γ} {ke : hom E (F Y)}
    {pe' : hom E' Γ} {ke' : hom E' (F Y)} (G : GluePb φ r pe ke) (G' : GluePb φ r pe' ke')
    : Iso E E'
    := Build_Iso _ _ _ (gpb_cmp G G')
         (Build_IsIso _ _ _ _ (gpb_cmp G' G) (gpb_cmp_cmp G G') (gpb_cmp_cmp G' G)).

  Example gpb_iso_mor {Y : D} {r : hom Y X} {E E' : C} {pe : hom E Γ} {ke : hom E (F Y)}
    {pe' : hom E' Γ} {ke' : hom E' (F Y)} (G : GluePb φ r pe ke) (G' : GluePb φ r pe' ke')
    : iso_mor (gpb_iso G G') = gpb_cmp G G' := idpath.

End Pb.

Arguments gpb_sq {C D F Γ X Y φ r E pe ke} g : rename.
Arguments gpb_lift {C D F Γ X Y φ r E pe ke} g {Δ} m k h : rename.
Arguments gpb_lift_pi {C D F Γ X Y φ r E pe ke} g {Δ} m k h : rename.
Arguments gpb_lift_kappa {C D F Γ X Y φ r E pe ke} g {Δ} m k h : rename.
Arguments gpb_unique {C D F Γ X Y φ r E pe ke} g {Δ} l l' _ _ : rename.

(** * 2. The glued comprehension as a pullback *)

Section GlueExt.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).

  Context {Γ : C} {X : D} (φ : hom Γ (F X)).

  (** [(Γ.A, φ⁺)] is a pullback of [F(p)] along [φ]. *)
  Definition glue_ext_pb (A : TyM Γ) (B : cwf_ty N X)
    (ψ : Iso (C := ty_precategory M Γ) A (ty_subst TyM φ (pm_ty P B)))
    : GluePb F φ (cwf_p N X B) (cwf_p M Γ A) (glue_plus P φ A B ψ)
    := Build_GluePb _ _ _ _ _ _ _ _ _ (glue_plus_p P φ A B ψ)
         (fun Δ m k h => glue_lift P φ A B ψ m k h^)
         (fun Δ m k h => glue_lift_p P φ A B ψ m k h^)
         (fun Δ m k h => glue_lift_plus P φ A B ψ m k h^)
         (fun Δ l l' e e' => glue_plus_unique P φ A B ψ l l' e e').

  Example glue_ext_pb_lift (A : TyM Γ) (B : cwf_ty N X)
    (ψ : Iso (C := ty_precategory M Γ) A (ty_subst TyM φ (pm_ty P B)))
    {Δ : C} (m : hom Δ Γ) (k : hom Δ (F (cwf_ext N X B)))
    (h : cat_comp m φ = cat_comp k (fmor F (cwf_p N X B)))
    : gpb_lift (glue_ext_pb A B ψ) m k h = glue_lift P φ A B ψ m k h^
    := idpath.

  (** [φ⁺] for [ψ] is [ψ] followed by [φ⁺] for the identity of [Q(B)[φ]]. *)
  Lemma glue_plus_iso (A : TyM Γ) (B : cwf_ty N X)
    (ψ : Iso (C := ty_precategory M Γ) A (ty_subst TyM φ (pm_ty P B)))
    : glue_plus P φ A B ψ
      = cat_comp (iso_mor ψ).1 (glue_plus P φ _ B (iso_id (C := ty_precategory M Γ) _)).
  Proof.
    unfold glue_plus. refine (_ @ assoc' _ _ _). apply (ap (fun w => cat_comp w _)).
    apply (path_cwf_ext M).
    - refine (cwf_p_pair M _ _ @ _ @ assoc _ _ _).
      refine (_ @ ap (cat_comp _) (cwf_p_pair M _ _)^).
      refine (_ @ assoc' _ _ _). exact (ap (fun w => cat_comp w φ) (iso_mor ψ).2^).
    - refine ((ap (cwf_ext_tm M) (id_left _))^ @ _).
      rewrite (cwf_glue_pair_tm P φ A B ψ (cat_id _)), (cwf_glue_pair_tm P φ _ B _ (iso_mor ψ).1).
      refine ((cwf_ext_tm_pair M _ _)^ @ ap (cwf_ext_tm M) ((cwf_pair_ty_hom M (iso_mor ψ) _ _)^
              @ ap (fun w => cat_comp w _) (cwf_pair_ext_mor M _) @ id_left _) @ _).
      change (iso_mor (iso_id (C := ty_precategory M Γ) (ty_subst TyM φ (pm_ty P B))))
        with (ty_id M Γ (ty_subst TyM φ (pm_ty P B))).
      rewrite (ty_subst_hom_id M), (tm_along_id M). reflexivity.
  Qed.

End GlueExt.
