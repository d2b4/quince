(** The tube of the fibre path for coercion. For the coercion problem of
    [CoeExtend], with square [Q] and extension [a' = Q(ρ, 0)], the path
    [ω'] from [w a'] to [b] is a composite along [ℓ] from [ρ] to [ρ'] over
    the line of [x ∘ wk], with cap [Q(ρ, ·)] and a tube on [ψ ∨ j = 0 ∨
    j = 1]: [Q] on [ψ], the coercions of [a'] on [j = 0], and [Q] on
    [j = 1]. The faces [j = 0] and [j = 1] are disjoint; on [ψ ∧ j = 0]
    the square is the coercions of [a], which are those of [a'] since [a'
    = a] on [ψ]. On the face [i = ρ] the coercions of [a'] are [a'
    = Q(ρ, 0)] itself, so the tube agrees with the cap.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.1, page 16 ([δ = compⁱ E [(k = 0) ↦ θ₀, (k = 1) ↦ θ₁, (j = 0) ↦ v
    y, (j = 1) ↦ u ω(j/k)] ω(j/j ∧ k)], a composite whose tube has a
    face for each end of [j]). Here the composite runs from [ρ] to [ρ'],
    and its tube on [j = 0] is [u a'], on [j = 1] the square.

    Contents:
    1. Sieves and faces
    2. The tube
    3. Agreement with the cap

    Layer: TypeTheory.
    Dependencies: CoeExtend, CoeSquare, LineGenElEnd, CoePartial, CoeMap,
    LineGenEl, LineEnds, GlueEquivStr, KanJoin, KanFill, KanCoe,
    KanPiApp, KanStructure, KanFamily, CubeCofibration,
    CubeSieve, CartesianCube, PresheafTypes; Categories Category,
    Functor, Presheaf, Elements, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanFill KanCoe KanJoin KanPiApp GlueEquivStr LineEnds
  CoeMap LineGenEl LineGenElEnd CoePartial CoeSquare CoeExtend.

Section CoeFibreTube.

  Context `{Funext} {U : HSet} {El : U -> HSet}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (** * 1. Sieves and faces *)

  (** [ψ ∨ j = 0 ∨ j = 1] over [[n + 1]]. *)
  Definition fib_sieve {n : nat} (ψ : DSieve (cube n)) : DSieve (cube (S n))
    := ds_or (ds_pull ψ (cube_wk n)) (ds_or (cap_sieve n (inr false)) (cap_sieve n (inr true))).

  Example fib_sieve_mem {n : nat} (ψ : DSieve (cube n)) (m : cart_cube)
    (f : hom m (cube (S n)))
    : ds_mem (fib_sieve ψ) f
      = orb (ds_mem ψ (cat_comp f (cube_wk n)))
          (orb (ds_mem (cap_sieve n (inr false)) f) (ds_mem (cap_sieve n (inr true)) f))
    := idpath.

  Lemma cap_sieve_disjoint {n : nat} {m : cart_cube} (f : hom m (cube (S n)))
    (h0 : ds_holds (cap_sieve n (inr false)) f) (h1 : ds_holds (cap_sieve n (inr true)) f)
    : Empty.
  Proof.
    pose proof (fst (ds_holds_eq _ _ f) h0) as p0. pose proof (fst (ds_holds_eq _ _ f) h1) as p1.
    pose (last := fun s : dim_term (rkl_ob m) => match s with inl _ => false | inr t => t end).
    exact (false_ne_true (ap last (p0^ @ p1))).
  Qed.

  (** * 2. The tube *)

  Definition fib_tube_psi {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : Tube E (cl_genel ℓ (wk x)) (ds_pull ψ (cube_wk n))
    := pfam_mono (A := E) (S' := ds_top (cube (S (S n)))) (fun _ _ _ => idpath)
         (coe_ext_square ℓ K ρ ρ' xn b a ω e).

  Definition fib_tube_0 {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : Tube E (cl_genel ℓ (wk x)) (cap_sieve n (inr false))
    := pfam_mono (A := E) (S' := ds_pull (ds_pull (ds_top (cube n)) (cube_wk n)) (cube_wk (S n)))
         (fun _ _ _ => idpath)
         (pcoe ℓ K ρ (isnaturalel_restrict _ xn) (tube_const (coe_ext ℓ K ρ ρ' xn b a ω e))).

  Definition fib_tube_1 {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : Tube E (cl_genel ℓ (wk x)) (cap_sieve n (inr true))
    := pfam_mono (A := E) (S' := ds_top (cube (S (S n)))) (fun _ _ _ => idpath)
         (coe_ext_square ℓ K ρ ρ' xn b a ω e).

  Lemma fib_tube_ends_agree {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : PAgree (A := E) (fib_tube_0 ℓ K ρ ρ' xn b a ω e) (fib_tube_1 ℓ K ρ ρ' xn b a ω e).
  Proof. intros m f h0 h1. destruct (cap_sieve_disjoint _ h0 h1). Qed.

  (** The coercions of [a'] on [j = 0] and [Q] on [j = 1]. *)
  Definition fib_tube_ends {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : Tube E (cl_genel ℓ (wk x)) (ds_or (cap_sieve n (inr false)) (cap_sieve n (inr true)))
    := pfam_mono (A := E) (fun _ _ h => h)
         (pfam_join (A := E) (S := ds_pull (cap_sieve n (inr false)) (cube_wk (S n)))
            (S' := ds_pull (cap_sieve n (inr true)) (cube_wk (S n)))
            (fib_tube_0 ℓ K ρ ρ' xn b a ω e) (fib_tube_1 ℓ K ρ ρ' xn b a ω e)
              (fib_tube_ends_agree ℓ K ρ ρ' xn b a ω e)).

  (** On [ψ ∧ j = 0], [Q] is the coercions of [a], so of [a']. *)
  Lemma fib_tube_psi_0 {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : PAgree (A := E) (fib_tube_psi ℓ K ρ ρ' xn b a ω e) (fib_tube_0 ℓ K ρ ρ' xn b a ω e).
  Proof.
    intros m f hψ h0.
    assert (hs : ds_holds (ds_pull (sq_sieve ψ) (cube_wk (S n))) f)
      by exact (snd (ds_holds_and _ _ _) (hψ, h0)).
    refine ((coe_square_tube ℓ K ρ ρ' _ _ _ _ _ m f hs idpath)^ @ _).
    exact (ap (fun v => kan_coe K _ (isnaturalel_point _) _ v _)
             (coe_ext_agree ℓ K ρ ρ' xn b a ω e m _ (sq_sieve_incl ψ m _ hs) idpath)).
  Qed.

  Lemma fib_tube_psi_ends {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : PAgree (A := E) (fib_tube_psi ℓ K ρ ρ' xn b a ω e) (fib_tube_ends ℓ K ρ ρ' xn b a ω e).
  Proof.
    apply pagree_sym.
    apply (pagree_join (A := E) (S := ds_pull (cap_sieve n (inr false)) (cube_wk (S n)))
               (S' := ds_pull (cap_sieve n (inr true)) (cube_wk (S n)))
             (fib_tube_0 ℓ K ρ ρ' xn b a ω e) (fib_tube_1 ℓ K ρ ρ' xn b a ω e)).
    - exact (pagree_sym (fib_tube_psi_0 ℓ K ρ ρ' xn b a ω e)).
    - intros m f h h'. reflexivity.
  Qed.

  (** [Q] on [ψ], [coe^{ρ→·} a'] on [j = 0], [Q] on [j = 1]. *)
  Definition fib_tube {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : Tube E (cl_genel ℓ (wk x)) (fib_sieve ψ)
    := pfam_mono (A := E) (fun _ _ h => h)
         (pfam_join (A := E) (S := ds_pull (ds_pull ψ (cube_wk n)) (cube_wk (S n)))
            (S' := ds_pull (ds_or (cap_sieve n (inr false)) (cap_sieve n (inr true)))
                     (cube_wk (S n)))
            (fib_tube_psi ℓ K ρ ρ' xn b a ω e) (fib_tube_ends ℓ K ρ ρ' xn b a ω e)
              (fib_tube_psi_ends ℓ K ρ ρ' xn b a ω e)).

  (** * 3. Agreement with the cap *)

  (** [Q(ρ, ·)], the cap. *)
  Definition fib_cap {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : Cap E (cl_genel ℓ (wk x)) (de_genel ρ (wk x))
    := pfam_mono (A := E) (S' := ds_top (cube (S (S n)))) (fun _ _ _ => idpath)
         (coe_ext_square ℓ K ρ ρ' xn b a ω e).

  Example fib_cap_value {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω) (m : cart_cube)
      (f : hom m (cube (S (S n))))
    (h : ds_holds (cap_sieve (S n) (de_genel ρ (wk x))) f)
    : (fib_cap ℓ K ρ ρ' xn b a ω e).1 m f h = (coe_ext_square ℓ K ρ ρ' xn b a ω e).1 m f idpath
    := idpath.

  (** On the face [i = ρ], the coercions of [a'] are [a' = Q(ρ, 0)]. *)
  Lemma fib_tube_0_cap {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : PAgree (A := E) (fib_tube_0 ℓ K ρ ρ' xn b a ω e) (fib_cap ℓ K ρ ρ' xn b a ω e).
  Proof.
    intros m f h0 hc. apply elv_inj.
    pose (g := cat_comp (cat_comp f (cube_wk (S n))) (cube_wk n)).
    refine (pcoe_end ℓ K ρ (isnaturalel_restrict _ xn) (tube_const (coe_ext ℓ K ρ ρ' xn b a ω e))
              m f idpath (de_genel_face ρ (isnaturalel_restrict _ xn) f hc)^ @ _).
    refine (coe_ext_value ℓ K ρ ρ' xn b a ω e m g idpath @ _).
    apply (elv_pfam (coe_ext_square ℓ K ρ ρ' xn b a ω e)). unfold end_sect.
    pose (D := dim_inst (rkl_ob m) (de_at ρ (rkl_ob m) (x m g))).
    refine ((assoc _ _ _)^
            @ ap (cat_comp D) (cube_lift_comp g (dim_inst n (inr false)))^ @ _).
    refine (_ @ end_sect_face ρ (isnaturalel_restrict _ xn) f hc).
    unfold end_sect. apply (ap (fun d => cat_comp D (cube_lift d))).
    exact (face0_map (cat_comp f (cube_wk (S n))) h0)^.
  Qed.

  Lemma fib_tube_cap {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : PAgree (A := E) (fib_tube ℓ K ρ ρ' xn b a ω e) (fib_cap ℓ K ρ ρ' xn b a ω e).
  Proof.
    apply (pagree_join (A := E) (S := ds_pull (ds_pull ψ (cube_wk n)) (cube_wk (S n)))
             (S' := ds_pull (ds_or (cap_sieve n (inr false)) (cap_sieve n (inr true)))
                      (cube_wk (S n)))
             (fib_tube_psi ℓ K ρ ρ' xn b a ω e) (fib_tube_ends ℓ K ρ ρ' xn b a ω e)).
    - intros m f h h'. reflexivity.
    - apply (pagree_join (A := E) (S := ds_pull (cap_sieve n (inr false)) (cube_wk (S n)))
               (S' := ds_pull (cap_sieve n (inr true)) (cube_wk (S n)))
               (fib_tube_0 ℓ K ρ ρ' xn b a ω e) (fib_tube_1 ℓ K ρ ρ' xn b a ω e)).
      + exact (fib_tube_0_cap ℓ K ρ ρ' xn b a ω e).
      + intros m f h h'. reflexivity.
  Qed.

End CoeFibreTube.

Arguments fib_sieve {_ n} ψ.
Arguments cap_sieve_disjoint {_ n m} f h0 h1.
Arguments fib_tube_psi {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e.
Arguments fib_tube_0 {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e.
Arguments fib_tube_1 {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e.
Arguments fib_tube_ends_agree {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e _ _ _ _.
Arguments fib_tube_ends {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e.
Arguments fib_tube_psi_0 {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e _ _ _ _.
Arguments fib_tube_psi_ends {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e _ _ _ _.
Arguments fib_tube {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e.
Arguments fib_cap {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e.
Arguments fib_tube_0_cap {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e _ _ _ _.
Arguments fib_tube_cap {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e _ _ _ _.
