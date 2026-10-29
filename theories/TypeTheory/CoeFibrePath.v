(** The fibre path for coercion. For the coercion problem of [CoeExtend],
    with square [Q] and extension [a'], the composite of [CoeFibreTube]
    from [ρ] to [ρ'], read on the face [i = ρ'] as a family of [E(ρ')],
    is a path [ω'] from [w a'] to [b], equal to [ω] on [ψ]: at [j = 0]
    it is the coercion of [a'] to [ρ'], which is [w a']; at [j = 1] and on
    [ψ] it is [Q] on the face [i = ρ'], which is the fill [ω̃] of [ω], so
    [b] at [j = 1] and [ω] on [ψ].

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.1, page 16 (the composite [δ] and the path [⟨k⟩ (ω(j/k), ⟨j⟩ δ)]
    between elements of the fibre). Here [ω'] is the extension of [ω]
    that [GlueEquivStr.EquivStr] asks for.

    Contents:
    1. The composite
    2. Its values
    3. The fibre path

    Layer: TypeTheory.
    Dependencies: CoeFibreTube, CoeExtend, CoeSquare, LineGenElEnd,
    CoePartial, CoeMap, LineGenEl, LineEnds, GlueEquivStr, KanJoin,
    KanFill, KanCoe, KanPiApp, KanStructure, KanFamily, CubeCofibration,
    CubeSieve, CartesianCube, PresheafTypes; Categories Category,
    Functor, Presheaf, Elements, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanFill KanCoe KanJoin KanPiApp GlueEquivStr LineEnds CoeMap
  LineGenEl LineGenElEnd CoePartial CoeSquare CoeExtend CoeFibreTube.

Section CoeFibrePath.

  Context `{Funext} {U : HSet} {El : U -> HSet}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (** * 1. The composite *)

  (** [comp^{ρ→ρ'} Q(ρ, ·) [ψ ↦ Q, j = 0 ↦ coe^{ρ→·} a', j = 1 ↦ Q]]. *)
  Definition coe_fib_comp {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : Cap E (cl_genel ℓ (wk x)) (de_genel ρ' (wk x))
    := kan_comp K (cl_genel ℓ (wk x)) (isnaturalel_cl_genel ℓ (isnaturalel_restrict _ xn))
         (de_genel ρ (wk x)) (de_genel ρ' (wk x)) (fib_sieve ψ) (fib_tube ℓ K ρ ρ' xn b a ω e)
         (fib_cap ℓ K ρ ρ' xn b a ω e) (fib_tube_cap ℓ K ρ ρ' xn b a ω e).

  (** [ω'], the composite on the face [i = ρ'], a path in [E(ρ')]. *)
  Definition coe_fib_path {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : Tube (cl_ty ℓ E ρ') (wk x) (ds_top (cube n))
    := pfam_mono (A := cl_ty ℓ E ρ') (S' := ds_top (cube (S n))) (fun _ _ _ => idpath)
         (cl_genel_end_on ℓ (E := E) ρ' (isnaturalel_restrict _ xn)
            (end_sect_holds ρ' (isnaturalel_restrict _ xn)) (coe_fib_comp ℓ K ρ ρ' xn b a ω e)).

  Example coe_fib_path_value {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω) (m : cart_cube)
      (g : hom m (cube (S n)))
    (u : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) g)
    : (coe_fib_path ℓ K ρ ρ' xn b a ω e).1 m g u
      = transport (fun w => El (cpsh_ob E (m; w))) (end_point ℓ ρ' (wk x) m g)
          ((coe_fib_comp ℓ K ρ ρ' xn b a ω e).1 m (end_sect ρ' (wk x) m g)
             (end_sect_holds ρ' (isnaturalel_restrict _ xn) m g))
    := idpath.

  (** * 2. Its values *)

  (** Where the tube is defined, [ω'] is the tube at [⟨g, ρ'⟩]. *)
  Lemma coe_fib_path_tube {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω) (m : cart_cube)
      (g : hom m (cube (S n)))
    (u : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) g)
    (hT : ds_holds (ds_pull (fib_sieve ψ) (cube_wk (S n))) (end_sect ρ' (wk x) m g))
    : elv ((coe_fib_path ℓ K ρ ρ' xn b a ω e).1 m g u)
      = elv ((fib_tube ℓ K ρ ρ' xn b a ω e).1 m (end_sect ρ' (wk x) m g) hT).
  Proof.
    refine (elv_transport (fun w => cpsh_ob E (m; w)) _ _ @ _).
    exact (ap elv (kan_comp_tube K _ _ _ _ _ _ _ (fib_tube_cap ℓ K ρ ρ' xn b a ω e) m _ hT _)^).
  Qed.

  (** On the face [i = ρ'], [Q] is the fill [ω̃]. *)
  Lemma coe_square_face {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω) (m : cart_cube)
      (g : hom m (cube (S n)))
    : elv ((coe_ext_square ℓ K ρ ρ' xn b a ω e).1 m (end_sect ρ' (wk x) m g) idpath)
      = elv ((path_fill (cl_kan ℓ E ρ' K) xn b ω (snd e)).1 m g idpath).
  Proof.
    pose (yn := isnaturalel_restrict (cube_wk n) xn).
    refine (ap elv (coe_square_cap ℓ K ρ ρ' yn (sq_sieve_incl ψ) (tube_const a)
              (path_fill (cl_kan ℓ E ρ' K) xn b ω (snd e)) (coe_fill_start ℓ K ρ ρ' xn b a ω e) m _
              (end_sect_holds ρ' yn m g) idpath)^ @ _).
    refine (elv_transport (fun w => cpsh_ob E (m; w)) _ _ @ _).
    exact (elv_pfam (path_fill (cl_kan ℓ E ρ' K) xn b ω (snd e)) (end_sect_wk ρ' (wk x) m g) _ _).
  Qed.

  (** Where [Q] is the tube, [ω'] is [ω̃]. *)
  Lemma coe_fib_path_square {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω) (m : cart_cube)
      (g : hom m (cube (S n)))
    (u : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) g)
    (hT : ds_holds (ds_pull (fib_sieve ψ) (cube_wk (S n))) (end_sect ρ' (wk x) m g))
    (hQ : (fib_tube ℓ K ρ ρ' xn b a ω e).1 m (end_sect ρ' (wk x) m g) hT
          = (coe_ext_square ℓ K ρ ρ' xn b a ω e).1 m (end_sect ρ' (wk x) m g) idpath)
    : elv ((coe_fib_path ℓ K ρ ρ' xn b a ω e).1 m g u)
      = elv ((path_fill (cl_kan ℓ E ρ' K) xn b ω (snd e)).1 m g idpath).
  Proof.
    exact (coe_fib_path_tube ℓ K ρ ρ' xn b a ω e m g u hT @ ap elv hQ
      @ coe_square_face ℓ K ρ ρ' xn b a ω e m g).
  Qed.

  (** * 3. The fibre path *)

  (** At [j = 0], [ω'] is [w a']. *)
  Lemma coe_fib_path_start {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : TubeEnd (coe_fib_path ℓ K ρ ρ' xn b a ω e) (tube_const (pfam_map (coe_map ℓ K ρ ρ')
      (coe_ext ℓ K ρ ρ' xn b a ω e)))
        (inr false).
  Proof.
    intros m g u hz. apply elv_inj.
    pose (F := end_sect ρ' (wk x) m g).
    pose (q := end_sect_wk ρ' (wk x) m g).
    assert (h0 : ds_holds (cap_sieve n (inr false)) (cat_comp F (cube_wk (S n))))
      by exact (transport (fun f => ds_holds (cap_sieve n (inr false)) f) q^ hz).
    assert (hE : ds_holds (ds_or (cap_sieve n (inr false)) (cap_sieve n (inr true)))
                   (cat_comp F (cube_wk (S n))))
      by exact (snd (ds_holds_or _ _ _) (inl h0)).
    assert (hT : ds_holds (ds_pull (fib_sieve ψ) (cube_wk (S n))) F)
      by exact (snd (ds_holds_or _ _ _) (inr hE)).
    refine (coe_fib_path_tube ℓ K ρ ρ' xn b a ω e m g u hT @ _).
    refine (ap elv (pagree_join_r (A := E) (S := ds_pull (ds_pull ψ (cube_wk n)) (cube_wk (S n)))
               (S' := ds_pull (ds_or (cap_sieve n (inr false)) (cap_sieve n (inr true)))
                        (cube_wk (S n)))
              (fib_tube_psi ℓ K ρ ρ' xn b a ω e) (fib_tube_ends ℓ K ρ ρ' xn b a ω e)
                (fib_tube_psi_ends ℓ K ρ ρ' xn b a ω e) m F hE hT)^ @ _).
    refine (ap elv (pagree_join_l (A := E) (S := ds_pull (cap_sieve n (inr false)) (cube_wk (S n)))
               (S' := ds_pull (cap_sieve n (inr true)) (cube_wk (S n)))
              (fib_tube_0 ℓ K ρ ρ' xn b a ω e) (fib_tube_1 ℓ K ρ ρ' xn b a ω e)
                (fib_tube_ends_agree ℓ K ρ ρ' xn b a ω e) m F h0 hE)^ @ _).
    pose (r := ap (fun f => cat_comp f (cube_wk n)) q).
    exact (elv_kan_coe_point K (ap (fun f => cl_at ℓ (rkl_ob m) (x m f)) r)
             (ap (fun f => de_at ρ (rkl_ob m) (x m f)) r) _ _
             (elv_pfam (coe_ext ℓ K ρ ρ' xn b a ω e) r _ _) _).
  Qed.

  (** At [j = 1], [ω'] is [b]. *)
  Lemma coe_fib_path_end {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : TubeEnd (coe_fib_path ℓ K ρ ρ' xn b a ω e) (tube_const (pfam_sub (ds_top (cube n)) b))
        (inr true).
  Proof.
    intros m g u hz. apply elv_inj.
    pose (F := end_sect ρ' (wk x) m g).
    pose (q := end_sect_wk ρ' (wk x) m g).
    assert (h1 : ds_holds (cap_sieve n (inr true)) (cat_comp F (cube_wk (S n))))
      by exact (transport (fun f => ds_holds (cap_sieve n (inr true)) f) q^ hz).
    assert (hE : ds_holds (ds_or (cap_sieve n (inr false)) (cap_sieve n (inr true)))
                   (cat_comp F (cube_wk (S n))))
      by exact (snd (ds_holds_or _ _ _) (inr h1)).
    assert (hT : ds_holds (ds_pull (fib_sieve ψ) (cube_wk (S n))) F)
      by exact (snd (ds_holds_or _ _ _) (inr hE)).
    refine (coe_fib_path_square ℓ K ρ ρ' xn b a ω e m g u hT _ @ _).
    - exact ((pagree_join_r (A := E) (S := ds_pull (ds_pull ψ (cube_wk n)) (cube_wk (S n)))
               (S' := ds_pull (ds_or (cap_sieve n (inr false)) (cap_sieve n (inr true)))
                        (cube_wk (S n)))
                (fib_tube_psi ℓ K ρ ρ' xn b a ω e) (fib_tube_ends ℓ K ρ ρ' xn b a ω e)
                  (fib_tube_psi_ends ℓ K ρ ρ' xn b a ω e) m F hE hT)^
             @ (pagree_join_r (A := E) (S := ds_pull (cap_sieve n (inr false)) (cube_wk (S n)))
               (S' := ds_pull (cap_sieve n (inr true)) (cube_wk (S n)))
                  (fib_tube_0 ℓ K ρ ρ' xn b a ω e) (fib_tube_1 ℓ K ρ ρ' xn b a ω e)
                    (fib_tube_ends_agree ℓ K ρ ρ' xn b a ω e) m F h1 hE)^).
    - exact (ap elv (path_fill_end (cl_kan ℓ E ρ' K) xn b ω (snd e) m g hz idpath)^).
  Qed.

  (** On [ψ], [ω'] is [ω]. *)
  Lemma coe_fib_path_agree {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : PAgree (A := cl_ty ℓ E ρ') ω (coe_fib_path ℓ K ρ ρ' xn b a ω e).
  Proof.
    intros m g h u. apply elv_inj. symmetry.
    pose (F := end_sect ρ' (wk x) m g).
    pose (q := end_sect_wk ρ' (wk x) m g).
    assert (hψ : ds_holds (ds_pull (ds_pull ψ (cube_wk n)) (cube_wk (S n))) F)
      by exact (transport (fun f => ds_holds ψ (cat_comp f (cube_wk n))) q^ h).
    assert (hT : ds_holds (ds_pull (fib_sieve ψ) (cube_wk (S n))) F)
      by exact (snd (ds_holds_or (ds_pull ψ (cube_wk n)) _ (cat_comp F (cube_wk (S n))))
                  (inl hψ)).
    refine (coe_fib_path_square ℓ K ρ ρ' xn b a ω e m g u hT _ @ _).
    - exact (pagree_join_l (A := E) (S := ds_pull (ds_pull ψ (cube_wk n)) (cube_wk (S n)))
               (S' := ds_pull (ds_or (cap_sieve n (inr false)) (cap_sieve n (inr true)))
                        (cube_wk (S n)))
               (fib_tube_psi ℓ K ρ ρ' xn b a ω e) (fib_tube_ends ℓ K ρ ρ' xn b a ω e)
                 (fib_tube_psi_ends ℓ K ρ ρ' xn b a ω e) m F hψ hT)^.
    - exact (ap elv (path_fill_tube (cl_kan ℓ E ρ' K) xn b ω (snd e) m g h idpath)^).
  Qed.

  (** [ω'] is a fibre path from [w a'] to [b]. *)
  Lemma coe_fib_path_fibre {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : IsFibrePath (coe_map ℓ K ρ ρ') b (coe_ext ℓ K ρ ρ' xn b a ω e)
      (coe_fib_path ℓ K ρ ρ' xn b a ω e).
  Proof. exact (coe_fib_path_start ℓ K ρ ρ' xn b a ω e, coe_fib_path_end ℓ K ρ ρ' xn b a ω e). Qed.

End CoeFibrePath.

Arguments coe_fib_comp {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e.
Arguments coe_fib_path {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e.
Arguments coe_fib_path_tube {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e m g u hT.
Arguments coe_square_face {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e m g.
Arguments coe_fib_path_square {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e m g u hT hQ.
Arguments coe_fib_path_start {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e _ _ _ _.
Arguments coe_fib_path_end {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e _ _ _ _.
Arguments coe_fib_path_agree {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e _ _ _ _.
Arguments coe_fib_path_fibre {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn {ψ} b a ω e.
