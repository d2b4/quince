(** Partial maps under substitution, in the presheaf model over the
    Cartesian cubes. Along [σ : Δ → Γ], a partial map [w : T → Aι] in
    [Γ, φ] restricts to [wσ : T[σ⁺] → (Aσ)ι] in [Δ, φσ], with [w]'s
    components; applied to a partial element moved along the law of
    PresheafPartialSubst, it gives [app(w, t)] moved along the law for
    [Aι], and the restriction [aι] of an element is moved the same way.

    Original over PresheafPartialSubst and PresheafPartialMap,
    following Cohen, Coquand, Huber and Mörtberg, "Cubical type theory:
    a constructive interpretation of the univalence axiom", TYPES 2015,
    arXiv 1611.02108v1, section 8.2, p. 20: [wσ] in the second of
    equations (3), [(Glue_Γ(φ, T, A, w))σ = Glue_Δ(φσ, Tσ, Aσ, wσ)].

    Contents:
    1. The restricted map
    2. Application and restriction along the law

    Layer: TypeTheory.
    Dependencies: CwF, PresheafTypes, PresheafTerms, PresheafCwF,
    PresheafPiData, PresheafPi, CartesianCube, CubeSieve, KanPiApp,
    PresheafCofType, PresheafPartialMap, PresheafPartialSubst;
    Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafTerms PresheafCwF PresheafPiData
  PresheafPi CartesianCube CubeSieve KanPiApp PresheafCofType PresheafPartialMap
  PresheafPartialSubst.

Section PartialMapSubst.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U El cart_cube (yoneda_obj cart_cube I) -> U)
    (El_pshpic : forall (I : cart_cube) (W : PiData U El cart_cube (yoneda_obj cart_cube I)),
        El (pshpic I W) <~> PiTm U El cart_cube W).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation M := (psh_cwf U El cart_cube).
  Local Notation Ty := (cwf_ty M).
  Local Notation CofTy := (psh_cof_ty U El cofc El_cofc).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation rmor := (psh_restrict_mor U El cofc El_cofc).
  Local Notation PartTy := (psh_partial_ty U El cofc El_cofc pshpic El_pshpic).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation partial_map_at := (partial_map_at U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_of_el := (partial_of_el U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_code_subst := (partial_code_subst U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_data_subst := (partial_data_subst U El cofc El_cofc).
  Local Notation partial_value_subst := (partial_value_subst U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_value_ty_path :=
    (partial_value_ty_path U El cofc El_cofc pshpic El_pshpic).
  Local Notation psh_restrict_mor_incl_ty := (psh_restrict_mor_incl_ty U El cofc El_cofc).

  (** * 1. The restricted map *)

  (** [wσ], with [w]'s components. *)
  Definition partial_map_subst {Γ Δ : Psh} (s : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A)
    : PshPartialMap (nattrans_comp s φ) (psh_ty_mor U El cart_cube (rmor s φ) T)
        (psh_ty_mor U El cart_cube s A).
  Proof.
    exists (fun z => w.1 (elements_on_nattrans (rmor s φ) z)).
    intros a b f x.
    refine (w.2 _ _ (fmor (elements_on_nattrans (rmor s φ)) f) x @ _).
    apply (ap (fun m => cpsh_mor A m _)). apply path_elem_mor. reflexivity.
  Defined. (* data: its components are [w]'s *)

  Example partial_map_subst_component {Γ Δ : Psh} (s : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A)
    (z : elements (Restr Δ (nattrans_comp s φ)))
    : (partial_map_subst s w).1 z = w.1 (elements_on_nattrans (rmor s φ) z) := idpath.

  (** * 2. Application and restriction along the law *)

  (** The codes of [[φ] → Aι] at [σ a] and of [[φσ] → (Aσ)ι] at [a]. *)
  Definition partial_code_subst_incl {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    (A : Ty Γ) (a : elements Δ)
    : cpsh_ob (PartTy φ (psh_ty_mor U El cart_cube (incl Γ φ) A)) (elements_on_nattrans s a)
      = cpsh_ob (PartTy (nattrans_comp s φ)
                   (psh_ty_mor U El cart_cube (incl Δ (nattrans_comp s φ))
                      (psh_ty_mor U El cart_cube s A))) a
    := partial_code_subst s φ _ a
       @ ap (fun B => cpsh_ob (PartTy (nattrans_comp s φ) B) a) (psh_restrict_mor_incl_ty s φ A).

  Example partial_code_subst_incl_unfold {Γ Δ : Psh} (s : NatTrans Δ Γ)
    (φ : NatTrans Γ cof_psh) (A : Ty Γ) (a : elements Δ)
    : partial_code_subst_incl s φ A a
      = partial_code_subst s φ _ a
        @ ap (fun B => cpsh_ob (PartTy (nattrans_comp s φ) B) a)
             (psh_restrict_mor_incl_ty s φ A)
    := idpath.

  (** [app(wσ, t) = app(w, t)] along the law. *)
  Lemma partial_map_at_subst {Γ Δ : Psh} (s : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (a : elements Δ)
    (t : El (cpsh_ob (PartTy φ T) (elements_on_nattrans s a)))
    : partial_map_at (partial_map_subst s w) a (transport El (partial_code_subst s φ T a) t)
      = transport El (partial_code_subst_incl s φ A a)
          (partial_map_at w (elements_on_nattrans s a) t).
  Proof.
    apply (equiv_inj (El_pshpic _ _)).
    unfold partial_map_at at 1. rewrite eisretr.
    apply path_pshtm; intros [L [g x]]. apply elv_inj.
    unfold partial_code_subst_incl. rewrite (transport_pp El).
    refine (_ @ (partial_value_ty_path (psh_restrict_mor_incl_ty s φ A) a
                  (transport El (partial_code_subst s φ (psh_ty_mor U El cart_cube (incl Γ φ) A) a)
                     (partial_map_at w (elements_on_nattrans s a) t)) L g x x)^).
    pose (x1 := transport El (ap (fun W : PiData U El cart_cube (yoneda_obj cart_cube a.1) =>
                    cpsh_ob W.1 ((L; g) : elements (yoneda_obj cart_cube a.1)))
                (partial_data_subst s φ T a))^ x).
    refine (_ @ (partial_value_subst s φ (psh_ty_mor U El cart_cube (incl Γ φ) A) a _ L g x1 x)^).
    unfold partial_map_at. rewrite eisretr. cbn.
    exact (elv_cpshmap U El w
             (ap (fun r => ((L; r) : elements (Restr Γ φ)))
                (path_ext_pt (CofTy φ) (ap10 (nt_natural s g) a.2) (elv_transport_El _ _)^))
             (partial_value_subst s φ T a t L g x1 x)).
  Qed.

  (** [aι = aι] along the law. *)
  Lemma partial_of_el_subst {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh) {A : Ty Γ}
    (a : elements Δ) (y : El (cpsh_ob A (elements_on_nattrans s a)))
    : partial_of_el (nattrans_comp s φ) (A := psh_ty_mor U El cart_cube s A) a y
      = transport El (partial_code_subst_incl s φ A a)
          (partial_of_el φ (elements_on_nattrans s a) y).
  Proof.
    apply (equiv_inj (El_pshpic _ _)).
    unfold partial_of_el at 1. rewrite eisretr.
    apply path_pshtm; intros [L [g x]]. apply elv_inj.
    unfold partial_code_subst_incl. rewrite (transport_pp El).
    refine (_ @ (partial_value_ty_path (psh_restrict_mor_incl_ty s φ A) a
                  (transport El (partial_code_subst s φ (psh_ty_mor U El cart_cube (incl Γ φ) A) a)
                     (partial_of_el φ (elements_on_nattrans s a) y)) L g x x)^).
    pose (x1 := transport El (ap (fun W : PiData U El cart_cube (yoneda_obj cart_cube a.1) =>
                    cpsh_ob W.1 ((L; g) : elements (yoneda_obj cart_cube a.1)))
                (partial_data_subst s φ (psh_ty_mor U El cart_cube (incl Γ φ) A) a))^ x).
    refine (_ @ (partial_value_subst s φ (psh_ty_mor U El cart_cube (incl Γ φ) A) a _ L g x1 x)^).
    unfold partial_of_el. rewrite eisretr. cbn.
    unshelve refine (elv_cpsh_mor A idpath _ _ _ _ idpath);
      [exact (ap10 (nt_natural s g) a.2) | reflexivity].
  Qed.

End PartialMapSubst.
