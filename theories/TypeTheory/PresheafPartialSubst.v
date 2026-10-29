(** Partial elements under substitution, in the presheaf model over the
    Cartesian cubes. Along [σ : Δ → Γ], the type [[φ] → B] of partial
    elements restricts to [[φσ] → B[σ⁺]], [σ⁺ : Δ, φσ → Γ, φ] the map of
    restricted contexts, which computes. An element moved along that
    law keeps its values, so evaluation where [φσ] holds is unchanged.

    Original over PresheafCofType, PresheafPartialMap and
    PresheafPiSubst, following Cohen, Coquand, Huber and Mörtberg,
    "Cubical type theory: a constructive interpretation of the
    univalence axiom", TYPES 2015, arXiv 1611.02108v1, section 8.2,
    p. 20, the second of equations (3), [(Glue_Γ(φ, T, A, w))σ =
    Glue_Δ(φσ, Tσ, Aσ, wσ)], whose parts these are.

    Contents:
    1. The partial type under substitution
    2. Values along the law

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, ReducibilityPi, PresheafTypes,
    PresheafTerms, PresheafCwF, PresheafLift, PresheafPiData, PresheafPi,
    PresheafPiSubst, CartesianCube, CubeSieve, KanPiApp,
    PresheafCofType, PresheafPartialMap; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF CwFWeaken ReducibilityPi PresheafTypes PresheafTerms
  PresheafCwF PresheafLift PresheafPiData PresheafPi PresheafPiSubst CartesianCube CubeSieve KanPiApp
  PresheafCofType PresheafPartialMap.

Section PartialSubst.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U El cart_cube (yoneda_obj cart_cube I) -> U)
    (El_pshpic : forall (I : cart_cube) (W : PiData U El cart_cube (yoneda_obj cart_cube I)),
        El (pshpic I W) <~> PiTm U El cart_cube W).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation PSh := (presheaf_precategory cart_cube).
  Local Notation M := (psh_cwf U El cart_cube).
  Local Notation Ty := (cwf_ty M).
  Local Notation CofTy := (psh_cof_ty U El cofc El_cofc).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation rmor := (psh_restrict_mor U El cofc El_cofc).
  Local Notation PartTy := (psh_partial_ty U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_eval := (partial_eval U El cofc El_cofc pshpic El_pshpic).

  #[local] Instance ishprop_El_cofc_subst (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 1. The partial type under substitution *)

  (** [φσ] at [a] is [φ] at [σ a], by computation. *)
  Example cof_at_comp {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh) (a : elements Δ)
    : cof_at (nattrans_comp s φ) a = cof_at φ (elements_on_nattrans s a) := idpath.

  Lemma transport_ext_nattrans_value {Δ X : Psh} {Z1 Z2 : Ty Δ} (e : Z1 = Z2)
    (h : NatTrans (psh_ext U El cart_cube Δ Z1) X) (c : opposite cart_cube)
    (z : psh_ext U El cart_cube Δ Z2 c)
    : (transport (fun Z => NatTrans (psh_ext U El cart_cube Δ Z) X) e h) c z
      = h c (transport (fun Z => psh_ext U El cart_cube Δ Z c) e^ z).
  Proof. destruct e. reflexivity. Qed.

  (** The weakening along [[φ][σ] = [φσ]] is [σ⁺]: the codes agree, so the
      path moves no point. *)
  Lemma psh_wk_cof_transport {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    : transport (fun Z => NatTrans (psh_ext U El cart_cube Δ Z) (Restr Γ φ))
        (psh_cof_ty_subst U El cofc El_cofc s φ) (psh_wk U El cart_cube s (CofTy φ))
      = rmor s φ.
  Proof.
    apply path_nattrans; intro c. apply path_forall; intro z.
    refine (transport_ext_nattrans_value _ _ c z @ _).
    refine (ap (psh_wk U El cart_cube s (CofTy φ) c)
              (transport_compose (fun f : elements Δ -> U => {δ : Δ c & El (f (c; δ))})
                 cpsh_ob _ z) @ _).
    rewrite (path_ishprop (ap cpsh_ob (psh_cof_ty_subst U El cofc El_cofc s φ)^) idpath).
    reflexivity.
  Qed.

  (** [([φ] → B)[σ] = [φσ] → B[σ⁺]]. *)
  Lemma psh_partial_ty_subst_restr {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    (B : Ty (Restr Γ φ))
    : psh_ty_mor U El cart_cube s (PartTy φ B)
      = PartTy (nattrans_comp s φ) (psh_ty_mor U El cart_cube (rmor s φ) B).
  Proof.
    refine (psh_pi_ty_subst_wk U El cart_cube pshpic El_pshpic (s : hom (A := PSh) Δ Γ)
              (CofTy φ) B
            @ psh_pi_ty_transport U El pshpic El_pshpic
                (psh_cof_ty_subst U El cofc El_cofc s φ) _ @ _).
    apply ap.
    refine (transport_ext_ty_subst M _ _ _ @ _).
    exact (ap (fun k => ty_subst Ty k B) (psh_wk_cof_transport s φ)).
  Qed.

  (** [Aι[σ⁺] = (Aσ)ι]. *)
  Lemma psh_restrict_mor_incl_ty {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    (A : Ty Γ)
    : psh_ty_mor U El cart_cube (rmor s φ) (psh_ty_mor U El cart_cube (incl Γ φ) A)
      = psh_ty_mor U El cart_cube (incl Δ (nattrans_comp s φ)) (psh_ty_mor U El cart_cube s A).
  Proof.
    change (ty_subst Ty (rmor s φ : hom (A := PSh) _ _) (ty_subst Ty (incl Γ φ : hom (A := PSh) _ _) A)
      = ty_subst Ty (incl Δ (nattrans_comp s φ) : hom (A := PSh) _ _)
          (ty_subst Ty (s : hom (A := PSh) _ _) A)).
    refine ((ty_subst_comp Ty _ _ A)^ @ _ @ ty_subst_comp Ty _ _ A).
    exact (ap (fun k => ty_subst Ty k A) (psh_restrict_mor_incl U El cofc El_cofc s φ)).
  Qed.

  (** The law's data at [a]: the Π data of [[φ] → B] at [σ a] and of
      [[φσ] → B[σ⁺]] at [a]. *)
  Lemma partial_data_subst {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    (B : Ty (Restr Γ φ)) (a : elements Δ)
    : psh_pi_data U El cart_cube (CofTy φ) B (elements_on_nattrans s a)
      = psh_pi_data U El cart_cube (CofTy (nattrans_comp s φ))
          (psh_ty_mor U El cart_cube (rmor s φ) B) a.
  Proof.
    refine (psh_pi_subst_data U El cart_cube (s : hom (A := PSh) Δ Γ) (CofTy φ) B a @ _).
    refine (ap (fun W : PiData U El cart_cube Δ => psh_pi_data U El cart_cube W.1 W.2 a)
              (path_sigma' _ (psh_cof_ty_subst U El cofc El_cofc s φ) _)).
    refine (transport_ext_ty_subst M _ _ _ @ _).
    exact (ap (fun k => ty_subst Ty k B) (psh_wk_cof_transport s φ)).
  Qed.

  (** The law's codes at [a]. *)
  Definition partial_code_subst {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    (B : Ty (Restr Γ φ)) (a : elements Δ)
    : cpsh_ob (PartTy φ B) (elements_on_nattrans s a)
      = cpsh_ob (PartTy (nattrans_comp s φ) (psh_ty_mor U El cart_cube (rmor s φ) B)) a
    := ap (fun Z => cpsh_ob Z a) (psh_partial_ty_subst_restr s φ B).

  Example partial_code_subst_unfold {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    (B : Ty (Restr Γ φ)) (a : elements Δ)
    : partial_code_subst s φ B a = ap (fun Z => cpsh_ob Z a) (psh_partial_ty_subst_restr s φ B)
    := idpath.

  (** * 2. Values along the law *)

  (** A path of types moves along the action. *)
  Lemma transport_cpsh_mor_ty {Θ : Psh} {X Y : Ty Θ} (E : X = Y) {a b : elements Θ}
    (f : hom a b) (v : El (cpsh_ob X a))
    : transport El (ap (fun Z => cpsh_ob Z b) E) (cpsh_mor X f v)
      = cpsh_mor Y f (transport El (ap (fun Z => cpsh_ob Z a) E) v).
  Proof. destruct E. reflexivity. Qed.

  Lemma elv_pitm_transport_value {Θ : Psh} {W1 W2 : PiData U El cart_cube Θ} (q : W1 = W2)
    (t : PiTm U El cart_cube W1) (L : cart_cube) (θ : Θ L) (x1 : El (cpsh_ob W1.1 (L; θ)))
    (x2 : El (cpsh_ob W2.1 (L; θ))) (l0 : cpsh_ob W1.1 (L; θ) = cpsh_ob W2.1 (L; θ))
    (hx : transport El l0 x1 = x2)
    : elv ((transport (PiTm U El cart_cube) q t).1 (psh_ext_el U El cart_cube W2.1 (L; θ) x2))
      = elv (t.1 (psh_ext_el U El cart_cube W1.1 (L; θ) x1)).
  Proof. destruct q, hx. destruct (path_ishprop idpath l0). reflexivity. Qed.

  (** A partial element moved along the law has the same values. *)
  Lemma partial_value_subst {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    (B : Ty (Restr Γ φ)) (a : elements Δ)
    (t : El (cpsh_ob (PartTy φ B) (elements_on_nattrans s a))) (L : cart_cube)
    (g : yoneda_obj cart_cube a.1 L)
    (x1 : El (cpsh_ob (psh_pi_data U El cart_cube (CofTy φ) B (elements_on_nattrans s a)).1
                ((L; g) : elements (yoneda_obj cart_cube a.1))))
    (x2 : El (cpsh_ob (psh_pi_data U El cart_cube (CofTy (nattrans_comp s φ))
                         (psh_ty_mor U El cart_cube (rmor s φ) B) a).1
                ((L; g) : elements (yoneda_obj cart_cube a.1))))
    : elv ((El_pshpic _ _ (transport El (partial_code_subst s φ B a) t)).1
             (psh_ext_el U El cart_cube _ ((L; g) : elements (yoneda_obj cart_cube a.1)) x2))
      = elv ((El_pshpic _ _ t).1
               (psh_ext_el U El cart_cube _ ((L; g) : elements (yoneda_obj cart_cube a.1)) x1)).
  Proof.
    rewrite (path_ishprop (partial_code_subst s φ B a)
               (ap (pshpic a.1) (partial_data_subst s φ B a))).
    rewrite (transport_El_pshpic U El cart_cube pshpic El_pshpic). rewrite eisretr.
    exact (elv_pitm_transport_value _ _ L g x1 x2
             (ap (fun W : PiData U El cart_cube (yoneda_obj cart_cube a.1) =>
                    cpsh_ob W.1 ((L; g) : elements (yoneda_obj cart_cube a.1)))
                (partial_data_subst s φ B a)) (path_ishprop _ _)).
  Qed.

  (** Evaluation where [φσ] holds is unchanged. *)
  Lemma partial_eval_subst {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    (B : Ty (Restr Γ φ)) (a : elements Δ)
    (t : El (cpsh_ob (PartTy φ B) (elements_on_nattrans s a)))
    (x : El (cpsh_ob (CofTy (nattrans_comp s φ)) a))
    : elv (partial_eval (nattrans_comp s φ) (psh_ty_mor U El cart_cube (rmor s φ) B)
             (c := a.1) (ρ := a.2) x (transport El (partial_code_subst s φ B a) t))
      = elv (partial_eval φ B (c := a.1) (ρ := s a.1 a.2) x t).
  Proof.
    unfold partial_eval, psh_pi_app.
    refine (elv_transport_El _ _ @ _ @ (elv_transport_El _ _)^).
    apply partial_value_subst.
  Qed.

  (** Moving along a path of the type of values keeps the values. *)
  Lemma partial_value_ty_path {Δ : Psh} {ψ : NatTrans Δ cof_psh} {B1 B2 : Ty (Restr Δ ψ)}
    (K : B1 = B2) (a : elements Δ) (v : El (cpsh_ob (PartTy ψ B1) a)) (L : cart_cube)
    (g : yoneda_obj cart_cube a.1 L)
    (x1 : El (cpsh_ob (psh_pi_data U El cart_cube (CofTy ψ) B1 a).1
                ((L; g) : elements (yoneda_obj cart_cube a.1))))
    (x2 : El (cpsh_ob (psh_pi_data U El cart_cube (CofTy ψ) B2 a).1
                ((L; g) : elements (yoneda_obj cart_cube a.1))))
    : elv ((El_pshpic _ _ (transport El (ap (fun B => cpsh_ob (PartTy ψ B) a) K) v)).1
             (psh_ext_el U El cart_cube _ ((L; g) : elements (yoneda_obj cart_cube a.1)) x2))
      = elv ((El_pshpic _ _ v).1
               (psh_ext_el U El cart_cube _ ((L; g) : elements (yoneda_obj cart_cube a.1)) x1)).
  Proof. destruct K. cbn. destruct (path_ishprop x1 x2). reflexivity. Qed.

End PartialSubst.
