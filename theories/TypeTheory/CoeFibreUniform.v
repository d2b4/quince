(** The fibre path for coercion, uniform under restriction. With the
    inputs of [CoeExtendUniform], the tube of the composite [ω'] of the
    restricted problem, the join of [Q] on [ψ], the coercions of [a'] on
    [j = 0] and [Q] on [j = 1], has the values of the tube of [ω'] at the
    maps composed with [h ↑↑]; so has the composite, by its uniformity,
    and the fibre path, its value on the face [i = ρ'], has those of the
    fibre path at the maps composed with [h ↑]: the field
    [eqv_path_uniform] of an equivalence structure for coercion.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.1, page 16 (the path [δ] composed over the square), with the
    uniformity [e f = e(ρf, ψf, bf, af, ωf)] of section 8.2, Definition
    16, page 21.

    Contents:
    1. Sieves
    2. The tube
    3. The composite and the fibre path

    Layer: TypeTheory.
    Dependencies: CoeExtendUniform, KanFillValue, CoeFibrePath,
    CoeFibreTube, CoeExtend, CoeSquare, LineGenElEnd, CoePartial, CoeMap,
    LineGenEl, LineEnds, GlueEquivStr, KanCapRead, KanJoin, KanFill,
    KanCoe, KanPiApp, KanStructure, KanFamily, CubeCofibration,
    CubeSieve, CartesianCube, PresheafTypes; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, RelativeKleisli;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanFill KanCoe KanPiApp KanJoin KanCapRead KanFillValue
  GlueEquivStr LineEnds CoeMap LineGenEl LineGenElEnd CoePartial CoeSquare CoeExtend
  CoeFibreTube CoeFibrePath CoeExtendUniform.

Section CoeFibreUniform.

  Context `{Funext} {U : HSet} {El : U -> HSet}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (** * 1. Sieves *)

  (** A map on the face [z = r h] of [[j + 1]], composed with [h ↑], is on
      the face [z = r] of [[n + 1]]. *)
  Lemma cap_lift_holds {m : cart_cube} {j n : nat} (h : hom (cube j) (cube n))
    (r : dim_term n) (g : hom m (cube (S j))) (p : ds_holds (cap_sieve j (dim_subst r h)) g)
    : ds_holds (cap_sieve n r) (cat_comp g (cube_lift h)).
  Proof. exact (transport (fun S => ds_holds S g) (cap_sieve_pull h r)^ p). Qed.

  (** The same through a weakening, for [f : [m] → [j + 2]]. *)
  Lemma cap_wk_holds {m : cart_cube} {j n : nat} (h : hom (cube j) (cube n))
    (r : dim_term n) (f : hom m (cube (S (S j))))
    (p : ds_holds (cap_sieve j (dim_subst r h)) (cat_comp f (cube_wk (S j))))
    : ds_holds (cap_sieve n r)
        (cat_comp (cat_comp f (cube_lift (cube_lift h))) (cube_wk (S n))).
  Proof.
    exact (transport (fun z => ds_holds (cap_sieve n r) z) (comp_lift_wk (cube_lift h) f)^
             (cap_lift_holds h r _ p)).
  Qed.

  Lemma ends_sieve_pull {j n : nat} (h : hom (cube j) (cube n))
    : ds_or (cap_sieve j (inr false)) (cap_sieve j (inr true))
      = ds_pull (ds_or (cap_sieve n (inr false)) (cap_sieve n (inr true))) (cube_lift h).
  Proof.
    exact (ap011 ds_or (cap_sieve_pull h (inr false))^ (cap_sieve_pull h (inr true))^
           @ (ds_pull_or _ _ _)^).
  Qed.

  (** [ψ h ∨ j = 0 ∨ j = 1] is [ψ ∨ j = 0 ∨ j = 1] restricted along [h ↑]. *)
  Lemma fib_sieve_pull {j n : nat} (h : hom (cube j) (cube n)) (ψ : DSieve (cube n))
    : fib_sieve (ds_pull ψ h) = ds_pull (fib_sieve ψ) (cube_lift h).
  Proof.
    exact (ap011 ds_or (wk_pull_restrict h ψ) (ends_sieve_pull h) @ (ds_pull_or _ _ _)^).
  Qed.

  (** * 2. The tube *)

  Lemma fib_tube_uniform {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {j n : nat} (h : hom (cube j) (cube n))
    {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    (b' : PFam (cl_ty ℓ E ρ') (genel_restrict h x) (ds_top (cube j)))
    (a' : PFam (cl_ty ℓ E ρ) (genel_restrict h x) (ds_pull ψ h))
    (ω' : Tube (cl_ty ℓ E ρ') (wk (genel_restrict h x)) (ds_pull ψ h))
    (e' : IsFibrePath (coe_map ℓ K ρ ρ') b' a' ω')
    (pb : forall m f hb hb', b'.1 m f hb' = b.1 m (cat_comp f h) hb)
    (pa : forall m f ha ha', a'.1 m f ha' = a.1 m (cat_comp f h) ha)
    (pω : forall m f hw hw', elv (ω'.1 m f hw') = elv (ω.1 m (cat_comp f (cube_lift h)) hw))
    (m : cart_cube) (f : hom m (cube (S (S j))))
    (hT : ds_holds (ds_pull (fib_sieve ψ) (cube_wk (S n)))
            (cat_comp f (cube_lift (cube_lift h))))
    (hT' : ds_holds (ds_pull (fib_sieve (ds_pull ψ h)) (cube_wk (S j))) f)
    : elv ((fib_tube ℓ K ρ ρ' (isnaturalel_restrict h xn) b' a' ω' e').1 m f hT')
      = elv ((fib_tube ℓ K ρ ρ' xn b a ω e).1 m (cat_comp f (cube_lift (cube_lift h))) hT).
  Proof.
    pose proof (coe_ext_square_uniform ℓ K ρ ρ' h xn b a ω e b' a' ω' e' pb pa pω m f) as eQ.
    pose (yn := isnaturalel_restrict h xn).
    pose (S01 := ds_or (cap_sieve n (inr false)) (cap_sieve n (inr true))).
    refine (pfam_join_elv (A := E) (fib_tube_psi ℓ K ρ ρ' yn b' a' ω' e')
              (fib_tube_ends ℓ K ρ ρ' yn b' a' ω' e') (fib_tube_psi_ends ℓ K ρ ρ' yn b' a' ω' e')
              (fib_tube_psi ℓ K ρ ρ' xn b a ω e) (fib_tube_ends ℓ K ρ ρ' xn b a ω e)
              (fib_tube_psi_ends ℓ K ρ ρ' xn b a ω e) f _
              (fun p => transport (fun z => ds_holds ψ z) (comp_wk_wk_restrict h f) p)
              (fun p => transport (fun z => ds_holds S01 z) (comp_lift_wk (cube_lift h) f)^
                          (transport (fun S => ds_holds S _) (ends_sieve_pull h) p))
              (fun _ _ => eQ) _ hT' hT).
    intros p q.
    refine (pfam_join_elv (A := E) (fib_tube_0 ℓ K ρ ρ' yn b' a' ω' e')
              (fib_tube_1 ℓ K ρ ρ' yn b' a' ω' e') (fib_tube_ends_agree ℓ K ρ ρ' yn b' a' ω' e')
              (fib_tube_0 ℓ K ρ ρ' xn b a ω e) (fib_tube_1 ℓ K ρ ρ' xn b a ω e)
              (fib_tube_ends_agree ℓ K ρ ρ' xn b a ω e) f _
              (cap_wk_holds h (inr false) f) (cap_wk_holds h (inr true) f) _ (fun _ _ => eQ) p q).
    intros p0 q0.
    refine (pcoe_elv ℓ K ρ (isnaturalel_restrict _ xn) _
              (isnaturalel_restrict _ (isnaturalel_restrict h xn)) _ _ f _ _
              (ap (x m) (comp_wk_wk_restrict h f)) _ idpath).
    exact (ap elv (coe_ext_uniform ℓ K ρ ρ' h xn b a ω e b' a' ω' e' pb pa pω m _ idpath idpath)
           @ elv_pfam (coe_ext ℓ K ρ ρ' xn b a ω e) (comp_wk_wk_restrict h f) _ _).
  Qed.

  (** * 3. The composite and the fibre path *)

  Lemma coe_fib_comp_uniform {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {j n : nat} (h : hom (cube j) (cube n))
    {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    (b' : PFam (cl_ty ℓ E ρ') (genel_restrict h x) (ds_top (cube j)))
    (a' : PFam (cl_ty ℓ E ρ) (genel_restrict h x) (ds_pull ψ h))
    (ω' : Tube (cl_ty ℓ E ρ') (wk (genel_restrict h x)) (ds_pull ψ h))
    (e' : IsFibrePath (coe_map ℓ K ρ ρ') b' a' ω')
    (pb : forall m f hb hb', b'.1 m f hb' = b.1 m (cat_comp f h) hb)
    (pa : forall m f ha ha', a'.1 m f ha' = a.1 m (cat_comp f h) ha)
    (pω : forall m f hw hw', elv (ω'.1 m f hw') = elv (ω.1 m (cat_comp f (cube_lift h)) hw))
    (m : cart_cube) (f : hom m (cube (S (S j))))
    (u : ds_holds (cap_sieve (S n) (de_genel ρ' (wk x))) (cat_comp f (cube_lift (cube_lift h))))
    (u' : ds_holds (cap_sieve (S j) (de_genel ρ' (wk (genel_restrict h x)))) f)
    : elv ((coe_fib_comp ℓ K ρ ρ' (isnaturalel_restrict h xn) b' a' ω' e').1 m f u')
      = elv ((coe_fib_comp ℓ K ρ ρ' xn b a ω e).1 m (cat_comp f (cube_lift (cube_lift h))) u).
  Proof.
    pose (yn := isnaturalel_restrict h xn).
    exact (kan_comp_restrict_elv K (cube_lift h) _ (fib_tube ℓ K ρ ρ' xn b a ω e)
             (fib_cap ℓ K ρ ρ' xn b a ω e) (fib_tube_cap ℓ K ρ ρ' xn b a ω e) _
             (fib_tube ℓ K ρ ρ' yn b' a' ω' e') (fib_cap ℓ K ρ ρ' yn b' a' ω' e')
             (fib_tube_cap ℓ K ρ ρ' yn b' a' ω' e')
             (cl_genel_wk_restrict ℓ h x) (de_genel_wk_restrict ρ h xn)
             (de_genel_wk_restrict ρ' h xn) (fib_sieve_pull h ψ)
             (fun m0 f0 h0 h0' => fib_tube_uniform ℓ K ρ ρ' h xn b a ω e b' a' ω' e' pb pa pω
                                    m0 f0 h0 h0')
             (fun m0 f0 _ _ => coe_ext_square_uniform ℓ K ρ ρ' h xn b a ω e b' a' ω' e' pb pa pω
                                 m0 f0) m f u' u).
  Qed.

  (** [⟨f, ρ (x h (f wk))⟩ h↑↑ = ⟨f h↑, ρ (x (f h↑ wk))⟩]. *)
  Lemma end_sect_wk_restrict {Γ : Psh} (ρ : DimEnd Γ) {j n : nat} (h : hom (cube j) (cube n))
    (x : GenEl (Γ := Γ) (cube n)) (m : cart_cube) (f : hom m (cube (S j)))
    : cat_comp (end_sect ρ (wk (genel_restrict h x)) m f) (cube_lift (cube_lift h))
      = end_sect ρ (wk x) m (cat_comp f (cube_lift h)).
  Proof.
    unfold end_sect.
    refine ((assoc _ _ _)^ @ ap (cat_comp _) (cube_lift_comp f (cube_lift h))^ @ _).
    exact (ap (fun g => cat_comp (dim_inst (rkl_ob m) (de_at ρ (rkl_ob m) (x m g)))
                          (cube_lift (cat_comp f (cube_lift h))))
              (comp_lift_wk h f)^).
  Qed.

  Lemma coe_fib_path_uniform {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {j n : nat} (h : hom (cube j) (cube n))
    {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    (b' : PFam (cl_ty ℓ E ρ') (genel_restrict h x) (ds_top (cube j)))
    (a' : PFam (cl_ty ℓ E ρ) (genel_restrict h x) (ds_pull ψ h))
    (ω' : Tube (cl_ty ℓ E ρ') (wk (genel_restrict h x)) (ds_pull ψ h))
    (e' : IsFibrePath (coe_map ℓ K ρ ρ') b' a' ω')
    (pb : forall m f hb hb', b'.1 m f hb' = b.1 m (cat_comp f h) hb)
    (pa : forall m f ha ha', a'.1 m f ha' = a.1 m (cat_comp f h) ha)
    (pω : forall m f hw hw', elv (ω'.1 m f hw') = elv (ω.1 m (cat_comp f (cube_lift h)) hw))
    (m : cart_cube) (f : hom m (cube (S j)))
    (hw : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) (cat_comp f (cube_lift h)))
    (hw' : ds_holds (ds_pull (ds_top (cube j)) (cube_wk j)) f)
    : elv ((coe_fib_path ℓ K ρ ρ' (isnaturalel_restrict h xn) b' a' ω' e').1 m f hw')
      = elv ((coe_fib_path ℓ K ρ ρ' xn b a ω e).1 m (cat_comp f (cube_lift h)) hw).
  Proof.
    refine (elv_transport (fun w => cpsh_ob E (m; w)) _ _ @ _).
    refine (_ @ (elv_transport (fun w => cpsh_ob E (m; w)) _ _)^).
    refine (coe_fib_comp_uniform ℓ K ρ ρ' h xn b a ω e b' a' ω' e' pb pa pω m _
              (transport (fun z => ds_holds _ z) (end_sect_wk_restrict ρ' h x m f)^
                 (end_sect_holds ρ' (isnaturalel_restrict _ xn) m (cat_comp f (cube_lift h))))
              _ @ _).
    exact (elv_pfam _ (end_sect_wk_restrict ρ' h x m f) _ _).
  Qed.

End CoeFibreUniform.

Arguments cap_lift_holds {_ m j n} h r g p.
Arguments cap_wk_holds {_ m j n} h r f p.
Arguments ends_sieve_pull {_ j n} h.
Arguments fib_sieve_pull {_ j n} h ψ.
Arguments fib_tube_uniform {_ U El Γ Δ} ℓ {E} K ρ ρ' {j n} h {x} xn {ψ} b a ω e
  b' a' ω' e' pb pa pω m f hT hT'.
Arguments coe_fib_comp_uniform {_ U El Γ Δ} ℓ {E} K ρ ρ' {j n} h {x} xn {ψ} b a ω e
  b' a' ω' e' pb pa pω m f u u'.
Arguments end_sect_wk_restrict {_ Γ} ρ {j n} h x m f.
Arguments coe_fib_path_uniform {_ U El Γ Δ} ℓ {E} K ρ ρ' {j n} h {x} xn {ψ} b a ω e
  b' a' ω' e' pb pa pω m f hw hw'.
