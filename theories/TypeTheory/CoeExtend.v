(** The extension for coercion. Let [w] be coercion along a line of
    contexts from the end [ρ] to the end [ρ'], [b] an element of
    [E(ρ')], [a] an element of [E(ρ)] on [ψ] and [ω] a path on [ψ] from
    [w a] to [b]. The path [ω] is first filled to a total path [ω̃] from
    [b]; on [ψ ∧ j = 0] it is [w a]. With [ω̃] as cap and the coercions
    of [a] as tube, [CoeSquare] fills the square [Q] over the line of [x
    ∘ wk], whose base name is [j] and whose last name is [i]. Its value
    [a' = Q(ρ, 0)], at the end [ρ] of its face [j = 0], is an element of
    [E(ρ)] everywhere; on [ψ] it is the coercion of [a] from [ρ] to [ρ],
    so [a] itself.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.1, pages 15–16 (that [f = λx : A. transpⁱ E x] is an equivalence:
    the filler [θ₁] of [E], read at [i0], is the path [ω = θ₁(i0)] in
    [A]). Here the filler is the square [Q], read at [ρ] and [j = 0].

    Contents:
    1. A partial path filled from its end
    2. The square of a coercion problem
    3. The extension

    Layer: TypeTheory.
    Dependencies: CoeSquare, LineGenElEnd, CoePartial, CoeMap, LineGenEl,
    LineEnds, GlueEquivStr, KanFill, KanSubst, KanCoe, KanPiApp, KanPiValue,
    KanStructure, KanFamily, CubeCofibration, CubeSieve, CartesianCube,
    PresheafTypes; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanSubst KanFill KanCoe KanPiApp KanPiValue GlueEquivStr LineEnds
  CoeMap LineGenEl LineGenElEnd CoePartial CoeSquare.

Section CoeExtend.

  Context `{Funext} {U : HSet} {El : U -> HSet}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (** * 1. A partial path filled from its end *)

  (** [b] as a cap on the face [z = 1]. *)
  Definition path_end_cap {Θ : Psh} {Z : CodePsh U El (elements Θ)} {n : nat}
    {x : GenEl (Γ := Θ) (cube n)} (b : PFam Z x (ds_top (cube n))) : Cap Z (wk x) (inr true)
    := pfam_mono (A := Z) (S' := ds_pull (ds_top (cube n)) (cube_wk n)) (fun _ _ _ => idpath)
         (tube_const b : PFam Z (wk x) (ds_pull (ds_top (cube n)) (cube_wk n))).

  Example path_end_cap_value {Θ : Psh} {Z : CodePsh U El (elements Θ)} {n : nat}
    {x : GenEl (Γ := Θ) (cube n)} (b : PFam Z x (ds_top (cube n))) (m : cart_cube)
    (f : hom m (cube (S n))) (h : ds_holds (cap_sieve n (inr true)) f)
    : (path_end_cap b).1 m f h = b.1 m (cat_comp f (cube_wk n)) idpath
    := idpath.

  (** [ω̃(j) = fill^{1→j} b [ψ ↦ ω]], for [ω] ending at [b]. *)
  Definition path_fill {Θ : Psh} {Z : CodePsh U El (elements Θ)} (KZ : KanStr Z) {n : nat}
    {x : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam Z x (ds_top (cube n))) (ω : Tube Z (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    : PFam Z (wk x) (ds_top (cube (S n)))
    := kan_fill KZ (wk x) (isnaturalel_restrict _ xn) (inr true) ψ ω (path_end_cap b) e1.

  Example path_fill_def {Θ : Psh} {Z : CodePsh U El (elements Θ)} (KZ : KanStr Z) {n : nat}
    {x : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam Z x (ds_top (cube n))) (ω : Tube Z (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    : path_fill KZ xn b ω e1
      = kan_fill KZ (wk x) (isnaturalel_restrict _ xn) (inr true) ψ ω (path_end_cap b) e1
    := idpath.

  Lemma path_fill_tube {Θ : Psh} {Z : CodePsh U El (elements Θ)} (KZ : KanStr Z) {n : nat}
    {x : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam Z x (ds_top (cube n))) (ω : Tube Z (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    : PAgree (A := Z) ω (path_fill KZ xn b ω e1).
  Proof. exact (kan_fill_tube KZ _ _ _ ψ ω (path_end_cap b) e1). Qed.

  Lemma path_fill_end {Θ : Psh} {Z : CodePsh U El (elements Θ)} (KZ : KanStr Z) {n : nat}
    {x : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam Z x (ds_top (cube n))) (ω : Tube Z (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    : PAgree (A := Z) (path_end_cap b) (path_fill KZ xn b ω e1).
  Proof. exact (kan_fill_cap KZ _ _ _ ψ ω (path_end_cap b) e1). Qed.

  (** * 2. The square of a coercion problem *)

  (** [ψ ∧ z = 0] over [[n + 1]]. *)
  Definition sq_sieve {n : nat} (ψ : DSieve (cube n)) : DSieve (cube (S n))
    := ds_and (ds_pull ψ (cube_wk n)) (cap_sieve n (inr false)).

  Definition sq_sieve_incl {n : nat} (ψ : DSieve (cube n)) (m : cart_cube)
    (f : hom m (cube (S n))) (h : ds_holds (sq_sieve ψ) f)
    : ds_holds (ds_pull ψ (cube_wk n)) f
    := fst (fst (ds_holds_and _ _ f) h).

  Example sq_sieve_mem {n : nat} (ψ : DSieve (cube n)) (m : cart_cube)
    (f : hom m (cube (S n)))
    : ds_mem (sq_sieve ψ) f
      = andb (ds_mem ψ (cat_comp f (cube_wk n))) (ds_mem (cap_sieve n (inr false)) f)
    := idpath.

  (** On [ψ ∧ j = 0], the fill [ω̃] of a fibre path is [w a]. *)
  Lemma coe_fill_start {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    (m : cart_cube) (g : hom m (cube (S n))) (h0 : ds_holds (sq_sieve ψ) g)
    : elv ((path_fill (cl_kan ℓ E ρ' K) xn b ω (snd e)).1 m g idpath)
      = elv (coe_at ℓ K ρ ρ' (rkl_ob m) (wk x m g)
               ((tube_const a).1 m g (sq_sieve_incl ψ m g h0))).
  Proof.
    apply ap.
    refine ((path_fill_tube (cl_kan ℓ E ρ' K) xn b ω (snd e) m g (sq_sieve_incl ψ m g h0)
               idpath)^ @ _).
    exact (fst e m g _ (snd (fst (ds_holds_and _ _ g) h0))).
  Qed.

  (** [Q(i, j) = fill^{ρ'→i} ω̃(j) [ψ ∧ j = 0 ↦ coe^{ρ→i} a]]. *)
  Definition coe_ext_square {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : PFam E (cl_genel ℓ (wk x)) (ds_top (cube (S (S n))))
    := coe_square ℓ K ρ ρ' (isnaturalel_restrict _ xn) (sq_sieve_incl ψ) (tube_const a)
         (path_fill (cl_kan ℓ E ρ' K) xn b ω (snd e)) (coe_fill_start ℓ K ρ ρ' xn b a ω e).

  Example coe_ext_square_def {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : coe_ext_square ℓ K ρ ρ' xn b a ω e
      = kan_fill K (cl_genel ℓ (wk x)) (isnaturalel_cl_genel ℓ (isnaturalel_restrict _ xn))
          (de_genel ρ' (wk x)) (sq_sieve ψ)
          (sq_tube ℓ K ρ (isnaturalel_restrict _ xn) (sq_sieve_incl ψ) (tube_const a))
          (sq_cap ℓ ρ' (isnaturalel_restrict _ xn) (path_fill (cl_kan ℓ E ρ' K) xn b ω (snd e)))
          (sq_agree ℓ K ρ ρ' _ _ _ _ (coe_fill_start ℓ K ρ ρ' xn b a ω e))
    := idpath.

  (** * 3. The extension *)

  (** The face [j = 0] of the line of [x ∘ wk] is the line of [x]. *)
  Definition face0_point {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {n : nat} (x : GenEl (Γ := Γ) (cube n))
    (m : cart_cube) (f : hom m (cube (S n)))
    : genel_restrict (cube_lift (dim_inst n (inr false))) (cl_genel ℓ (wk x)) m f
      = cl_genel ℓ x m f
    := cl_genel_restrict ℓ (dim_inst n (inr false)) (wk x) m f
       @ ap (fun g => @fmor _ _ Δ _ _ (dim_inst (rkl_ob m) (dim_lastof f))
                        (cl_at ℓ (rkl_ob m) (x m g)))
            ((assoc _ _ _)^ @ ap (cat_comp _) (dim_inst_wk n _) @ id_right _).

  (** A map on the face [j = 0] is its restriction to [j = 0]. *)
  Lemma face0_map {n : nat} {m : cart_cube} (f : hom m (cube (S n)))
    (h0 : ds_holds (cap_sieve n (inr false)) f)
    : f = cat_comp (cat_comp f (cube_wk n)) (dim_inst n (inr false)).
  Proof.
    refine ((dim_inst_lastof (k := rkl_ob m) f)^ @ _).
    refine (_ @ (dim_inst_restrict (j := rkl_ob m) (cat_comp f (cube_wk n)) (inr false))^).
    apply (ap (fun r => cat_comp (dim_inst (rkl_ob m) r) _)).
    exact (fst (ds_holds_eq _ _ f) h0).
  Qed.

  (** [a' = Q(ρ, 0)]. *)
  Definition coe_ext {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : PFam (cl_ty ℓ E ρ) x (ds_top (cube n))
    := cl_genel_end ℓ ρ xn
         (pfam_repoint (A := E) (face0_point ℓ x)
            (pfam_mono (A := E)
               (S' := ds_pull (ds_top (cube (S (S n)))) (cube_lift (dim_inst n (inr false))))
               (fun _ _ _ => idpath)
               (pfam_restrict (A := E) (cube_lift (dim_inst n (inr false)))
                  (coe_ext_square ℓ K ρ ρ' xn b a ω e)))).

  Example coe_ext_value {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    (m : cart_cube) (g : hom m (cube n)) (u : ds_holds (ds_top (cube n)) g)
    : elv ((coe_ext ℓ K ρ ρ' xn b a ω e).1 m g u)
      = elv ((coe_ext_square ℓ K ρ ρ' xn b a ω e).1 m
               (cat_comp (end_sect ρ x m g) (cube_lift (dim_inst n (inr false)))) idpath).
  Proof.
    refine (elv_transport (fun w => cpsh_ob E (m; w)) _ _ @ _).
    exact (elv_transport (fun w => cpsh_ob E (m; w)) _ _).
  Qed.

  (** On [ψ], the extension is [a]. *)
  Lemma coe_ext_agree {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : PAgree (A := cl_ty ℓ E ρ) a (coe_ext ℓ K ρ ρ' xn b a ω e).
  Proof.
    intros m g h u. apply elv_inj. symmetry.
    pose (d0 := dim_inst n (inr false)).
    pose (F := cat_comp (end_sect ρ x m g) (cube_lift d0)).
    assert (e1 : cat_comp F (cube_wk (S n)) = cat_comp g d0).
    { exact ((assoc _ _ _)^ @ ap (cat_comp _) (cube_lift_wk d0) @ assoc _ _ _
             @ ap (fun f => cat_comp f d0) (end_sect_wk ρ x m g)). }
    assert (eF : cat_comp (cat_comp F (cube_wk (S n))) (cube_wk n) = g).
    { exact (ap (fun f => cat_comp f (cube_wk n)) e1 @ (assoc _ _ _)^
             @ ap (cat_comp g) (dim_inst_wk n _) @ id_right g). }
    assert (hF : ds_holds (ds_pull (sq_sieve ψ) (cube_wk (S n))) F).
    { apply (snd (ds_holds_and _ _ _)). split.
      - exact (transport (fun f => ds_holds ψ f) eF^ h).
      - apply (snd (ds_holds_eq _ _ _)). reflexivity. }
    refine (coe_ext_value ℓ K ρ ρ' xn b a ω e m g u @ _).
    refine (ap elv (coe_square_tube ℓ K ρ ρ' _ _ _ _ _ m F hF idpath)^ @ _).
    refine (pcoe_end ℓ K ρ (isnaturalel_restrict _ xn) (tube_const a) m F (sq_sieve_incl ψ m _ hF)
              (ap (fun f => de_at ρ (rkl_ob m) (x m f)) eF^) @ _).
    exact (elv_pfam a eF _ h).
  Qed.

End CoeExtend.

Arguments path_end_cap {_ U El Θ Z n x} b.
Arguments path_fill {_ U El Θ Z} KZ {n x} xn {ψ} b ω e1.
Arguments path_fill_tube {_ U El Θ Z} KZ {n x} xn {ψ} b ω e1 _ _ _ _.
Arguments path_fill_end {_ U El Θ Z} KZ {n x} xn {ψ} b ω e1 _ _ _ _.
Arguments sq_sieve {_ n} ψ.
Arguments sq_sieve_incl {_ n} ψ m f h.
Arguments coe_fill_start {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e m g h0.
Arguments face0_point {_ Γ Δ} ℓ {n} x m f.
Arguments face0_map {_ n m} f h0.
Arguments coe_ext_square {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e.
Arguments coe_ext {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e.
Arguments coe_ext_agree {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e _ _ _ _.
