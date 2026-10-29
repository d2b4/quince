(** The extension for coercion, uniform under restriction. Let [h :
    [j] → [n]] and let [b'], [a'] and [ω'] be inputs at [x h] whose
    values are those of [b], [a] and [ω] at the composed maps. Then the
    fill [ω̃] of [ω'] has the values of the fill of [ω] at the maps
    composed with [h ↑], the square [Q] of the restricted problem has
    those of [Q] at the maps composed with [h ↑↑], and the extension
    [a' = Q(ρ, 0)] of the restricted problem is that of [a] at the maps
    composed with [h]: the field [eqv_el_uniform] of an equivalence
    structure for coercion. Each step compares values, with
    [kan_fill_restrict_elv], so no family is moved to the restricted
    line.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.1, pages 15–16 (that [transpⁱ E] is an equivalence), with the
    uniformity [e f = e(ρf, ψf, bf, af, ωf)] of section 8.2, Definition
    16, page 21.

    Contents:
    1. Restriction through a weakening
    2. The fill of the fibre path
    3. Coercions at related maps
    4. The square
    5. The extension

    Layer: TypeTheory.
    Dependencies: KanFillValue, CoeExtend, CoeSquare, LineGenElEnd,
    CoePartial, CoeMap, LineGenEl, LineEnds, GlueEquivStr, KanFill, KanCoe,
    KanPiApp, KanPiValue, KanStructure, KanFamily, CubeCofibration,
    CubeSieve, CartesianCube, PresheafTypes; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, RelativeKleisli;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanFill KanCoe KanPiApp KanPiValue KanFillValue GlueEquivStr LineEnds
  CoeMap LineGenEl LineGenElEnd CoePartial CoeSquare CoeExtend.

Section CoeExtendUniform.

  Context `{Funext} {U : HSet} {El : U -> HSet}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (** * 1. Restriction through a weakening *)

  Lemma comp_lift_wk {m : cart_cube} {j n : nat} (h : hom (cube j) (cube n))
    (f : hom m (cube (S j)))
    : cat_comp (cat_comp f (cube_lift h)) (cube_wk n) = cat_comp (cat_comp f (cube_wk j)) h.
  Proof. exact ((assoc _ _ _)^ @ ap (cat_comp f) (cube_lift_wk h) @ assoc _ _ _). Qed.

  (** [((f wk) wk) h = ((f h↑↑) wk) wk]. *)
  Lemma comp_wk_wk_restrict {m : cart_cube} {j n : nat} (h : hom (cube j) (cube n))
    (f : hom m (cube (S (S j))))
    : cat_comp (cat_comp (cat_comp f (cube_wk (S j))) (cube_wk j)) h
      = cat_comp (cat_comp (cat_comp f (cube_lift (cube_lift h))) (cube_wk (S n))) (cube_wk n).
  Proof.
    exact (ap (fun g => cat_comp g (cube_wk n)) (comp_lift_wk (cube_lift h) f)
           @ comp_lift_wk h (cat_comp f (cube_wk (S j))))^.
  Qed.

  Lemma wk_pull_restrict {j n : nat} (h : hom (cube j) (cube n)) (ψ : DSieve (cube n))
    : ds_pull (ds_pull ψ h) (cube_wk j) = ds_pull (ds_pull ψ (cube_wk n)) (cube_lift h).
  Proof. apply path_dsieve. intros d g. exact (ap (ds_mem ψ) (comp_lift_wk h g)^). Qed.

  (** [ψ h ∧ z = 0] is [ψ ∧ z = 0] restricted along [h ↑]. *)
  Lemma sq_sieve_pull {j n : nat} (h : hom (cube j) (cube n)) (ψ : DSieve (cube n))
    : sq_sieve (ds_pull ψ h) = ds_pull (sq_sieve ψ) (cube_lift h).
  Proof.
    refine (_ @ (ds_pull_and _ _ (cube_lift h))^).
    exact (ap011 ds_and (wk_pull_restrict h ψ) (cap_sieve_pull h (inr false))^).
  Qed.

  (** The line of [x h ∘ wk] has the points of the line of [x ∘ wk] at the
      maps composed with [h ↑↑]. *)
  Lemma cl_genel_wk_restrict {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {j n : nat}
    (h : hom (cube j) (cube n)) (x : GenEl (Γ := Γ) (cube n)) (m : cart_cube)
    (f : hom m (cube (S (S j))))
    : cl_genel ℓ (wk (genel_restrict h x)) m f
      = cl_genel ℓ (wk x) m (cat_comp f (cube_lift (cube_lift h))).
  Proof.
    refine (_ @ (cl_genel_restrict ℓ (cube_lift h) (wk x) m f)^).
    exact (ap (fun g => @fmor _ _ Δ _ _ (dim_inst (rkl_ob m) (dim_lastof f))
                          (cl_at ℓ (rkl_ob m) (x m g)))
              (comp_lift_wk h (cat_comp f (cube_wk (S j))))^).
  Qed.

  (** The end [ρ] of the line of [x h ∘ wk] is that of [x ∘ wk] restricted. *)
  Lemma de_genel_wk_restrict {Γ : Psh} (ρ : DimEnd Γ) {j n : nat} (h : hom (cube j) (cube n))
    {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
    : de_genel ρ (wk (genel_restrict h x)) = dim_subst (de_genel ρ (wk x)) (cube_lift h).
  Proof.
    refine (ap (fun g => de_at ρ (S j) (x (cube (S j)) g))
              (ap (fun g => cat_comp g h) (id_left _) @ (cube_lift_wk h)^) @ _).
    exact (de_genel_at ρ (isnaturalel_restrict _ xn) (cube_lift h)).
  Qed.

  (** * 2. The fill of the fibre path *)

  Lemma path_fill_uniform {Θ : Psh} {Z : CodePsh U El (elements Θ)} (KZ : KanStr Z)
    {j n : nat} (h : hom (cube j) (cube n)) {x : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x)
    {ψ : DSieve (cube n)} (b : PFam Z x (ds_top (cube n))) (ω : Tube Z (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    (b' : PFam Z (genel_restrict h x) (ds_top (cube j)))
    (ω' : Tube Z (wk (genel_restrict h x)) (ds_pull ψ h))
    (e1' : TubeEnd ω' (tube_const (pfam_sub (ds_pull ψ h) b')) (inr true))
    (pb : forall m f hb hb', b'.1 m f hb' = b.1 m (cat_comp f h) hb)
    (pω : forall m f hw hw', elv (ω'.1 m f hw') = elv (ω.1 m (cat_comp f (cube_lift h)) hw))
    (m : cart_cube) (f : hom m (cube (S j)))
    : elv ((path_fill KZ (isnaturalel_restrict h xn) b' ω' e1').1 m f idpath)
      = elv ((path_fill KZ xn b ω e1).1 m (cat_comp f (cube_lift h)) idpath).
  Proof.
    refine (kan_fill_restrict_elv KZ h _ ω (path_end_cap b) _ _ ω' (path_end_cap b') _
              (fun m0 f0 => ap (x m0) (comp_lift_wk h f0)^) idpath idpath pω _ m f _ _).
    intros m0 f0 h0 h0'.
    exact (ap elv (pb m0 _ idpath idpath) @ elv_pfam b (comp_lift_wk h f0)^ _ _).
  Qed.

  (** * 3. Coercions at related maps *)

  (** Coercions at maps whose points, values and last coordinates agree. *)
  Lemma pcoe_elv {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ : DimEnd Γ) {c c' : nat} {y : GenEl (Γ := Γ) (cube c)}
    (yn : IsNaturalEl y) {φ : DSieve (cube c)} (a : PFam (cl_ty ℓ E ρ) y φ)
    {y' : GenEl (Γ := Γ) (cube c')} (yn' : IsNaturalEl y') {φ' : DSieve (cube c')}
    (a' : PFam (cl_ty ℓ E ρ) y' φ') {m : cart_cube} (f : hom m (cube (S c)))
    (f' : hom m (cube (S c'))) (hf : ds_holds (ds_pull φ (cube_wk c)) f)
    (hf' : ds_holds (ds_pull φ' (cube_wk c')) f')
    (q : y' m (cat_comp f' (cube_wk c')) = y m (cat_comp f (cube_wk c)))
    (ev : elv (a'.1 m (cat_comp f' (cube_wk c')) hf') = elv (a.1 m (cat_comp f (cube_wk c)) hf))
    (el : dim_lastof f' = dim_lastof f)
    : elv ((pcoe ℓ K ρ yn' a').1 m f' hf') = elv ((pcoe ℓ K ρ yn a).1 m f hf).
  Proof.
    refine (elv_kan_coe_point K (ap (cl_at ℓ (rkl_ob m)) q) (ap (de_at ρ (rkl_ob m)) q) _ _ ev _
            @ _).
    exact (ap (fun t => elv (kan_coe K _ _ _ _ t)) el).
  Qed.

  (** * 4. The square *)

  Lemma coe_ext_square_uniform {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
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
    : elv ((coe_ext_square ℓ K ρ ρ' (isnaturalel_restrict h xn) b' a' ω' e').1 m f idpath)
      = elv ((coe_ext_square ℓ K ρ ρ' xn b a ω e).1 m (cat_comp f (cube_lift (cube_lift h)))
               idpath).
  Proof.
    refine (kan_fill_restrict_elv K (cube_lift h) _ _ _ _ _ _ _ _
              (cl_genel_wk_restrict ℓ h x) (de_genel_wk_restrict ρ' h xn) _ _ _ m f _ _).
    - exact (sq_sieve_pull h ψ).
    - intros m0 f0 h0 h0'.
      refine (pcoe_elv ℓ K ρ (isnaturalel_restrict _ xn) (tube_const a)
                (isnaturalel_restrict _ (isnaturalel_restrict h xn)) (tube_const a') _ f0 _ _
                (ap (x m0) (comp_wk_wk_restrict h f0)) _ idpath).
      exact (ap elv (pa m0 _ (sq_sieve_incl _ _ _ h0') _)
             @ elv_pfam a (comp_wk_wk_restrict h f0) _ _).
    - intros m0 f0 h0 h0'.
      refine (elv_transport (fun w => cpsh_ob E (m0; w)) _ _ @ _).
      refine (_ @ (elv_transport (fun w => cpsh_ob E (m0; w)) _ _)^).
      refine (path_fill_uniform (cl_kan ℓ E ρ' K) h xn b ω (snd e) b' ω' (snd e') pb pω m0 _
              @ _).
      exact (elv_pfam _ (comp_lift_wk (cube_lift h) f0)^ _ _).
  Qed.

  (** * 5. The extension *)

  Lemma coe_ext_uniform {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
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
    (m : cart_cube) (f : hom m (cube j)) (u : ds_holds (ds_top (cube n)) (cat_comp f h))
    (u' : ds_holds (ds_top (cube j)) f)
    : (coe_ext ℓ K ρ ρ' (isnaturalel_restrict h xn) b' a' ω' e').1 m f u'
      = (coe_ext ℓ K ρ ρ' xn b a ω e).1 m (cat_comp f h) u.
  Proof.
    apply elv_inj.
    refine (coe_ext_value ℓ K ρ ρ' _ b' a' ω' e' m f u' @ _).
    refine (coe_ext_square_uniform ℓ K ρ ρ' h xn b a ω e b' a' ω' e' pb pa pω m _ @ _).
    refine (_ @ (coe_ext_value ℓ K ρ ρ' xn b a ω e m (cat_comp f h) u)^).
    apply elv_pfam.
    refine ((assoc _ _ _)^ @ _).
    refine (ap (cat_comp _) (cube_lift_comp _ _)^ @ _).
    refine (ap (fun g => cat_comp _ (cube_lift g)) (dim_inst_restrict h (inr false))^ @ _).
    refine (ap (cat_comp _) (cube_lift_comp _ _) @ assoc _ _ _ @ _).
    apply (ap (fun g => cat_comp g _)).
    unfold end_sect.
    exact ((assoc _ _ _)^ @ ap (cat_comp _) (cube_lift_comp f h)^).
  Qed.

End CoeExtendUniform.

Arguments comp_lift_wk {_ m j n} h f.
Arguments comp_wk_wk_restrict {_ m j n} h f.
Arguments wk_pull_restrict {_ j n} h ψ.
Arguments sq_sieve_pull {_ j n} h ψ.
Arguments cl_genel_wk_restrict {_ Γ Δ} ℓ {j n} h x m f.
Arguments de_genel_wk_restrict {_ Γ} ρ {j n} h {x} xn.
Arguments path_fill_uniform {_ U El Θ Z} KZ {j n} h {x} xn {ψ} b ω e1 b' ω' e1' pb pω m f.
Arguments pcoe_elv {_ U El Γ Δ} ℓ {E} K ρ {c c' y} yn {φ} a {y'} yn' {φ'} a' {m} f f' hf hf'
  q ev el.
Arguments coe_ext_square_uniform {_ U El Γ Δ} ℓ {E} K ρ ρ' {j n} h {x} xn {ψ} b a ω e
  b' a' ω' e' pb pa pω m f.
Arguments coe_ext_uniform {_ U El Γ Δ} ℓ {E} K ρ ρ' {j n} h {x} xn {ψ} b a ω e
  b' a' ω' e' pb pa pω m f u u'.
