(** Coercion's fibre path in types decoded from the universe. For
    lines of contexts [ℓ] and [ℓ'] and maps [c], [c'] into the universe
    whose composites with the lines have the same points, the fibre path
    [CoeFibrePath.coe_fib_path] of a fibre of coercion in [c]'s decoded
    type has the values of that in [c']'s, from inputs with the same
    values ([coe_fib_path_decode_elv]). The path is a composite of the
    universe's [fib_el], whose cap is the square [coe_ext_square] and
    whose tube joins the square, on [ψ] and [j = 1], with coercion of
    the extension [coe_ext], on [j = 0]; each has the same values by
    [CoeExtDecode], and the composites by [KanPiApp.kan_comp_elv].

    Original over CoeFibrePath, CoeFibreTube and CoeExtDecode, following
    Angiuli, Brunerie, Coquand, Harper, Hou and Licata, "Syntax and
    models of Cartesian cubical type theory", MSCS 31(4) (2021), section
    2.12, page 450, where the composite in the universe glues the
    equivalence of coercion on [α], and Cohen, Coquand, Huber and
    Mörtberg, "Cubical type theory", arXiv 1611.02108v1, section 7.1,
    page 16 (the path between elements of the fibre).

    Contents:
    1. The tube and the cap
    2. The fibre path

    Layer: TypeTheory.
    Dependencies: CoeExtDecode, CoeFibrePath, CoeFibreTube, CoeExtend,
    CoeSquare, CoePartial, CoeMap, LineGenElEnd, LineGenEl, LineEnds,
    KanCapRead, KanJoin, KanPiApp, KanCoe, KanFill, KanSubst, FibDecode,
    FibUniverse, GlueEquivStr, KanStructure, KanFamily, PresheafTypes,
    CubeCofibration, CubeSieve, CartesianCube; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, RelativeKleisli;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanSubst KanPiApp KanFill KanCoe KanJoin KanCapRead GlueEquivStr
  LineEnds LineGenEl LineGenElEnd CoeMap CoePartial CoeSquare CoeExtend CoeFibreTube
  CoeFibrePath FibUniverse FibDecode CoeExtDecode.

Section CoeFibPathDecode.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The tube and the cap *)

  (** On [j = 0] the tube is coercion of the extensions, so has the
      same values. *)
  Lemma fib_tube_0_decode_elv (U0 : HSet) (El0 : U0 -> HSet) {Γ Δ Γ' Δ' : Psh}
    (ℓ : CtxLine Γ Δ) (ℓ' : CtxLine Γ' Δ') (c : NatTrans Δ (fib_presheaf U0 El0))
    (c' : NatTrans Δ' (fib_presheaf U0 El0)) (ρ ρ' : DimEnd Γ) (ρ2 ρ2' : DimEnd Γ') {n : nat}
    {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
    {x' : GenEl (Γ := Γ') (cube n)} (xn' : IsNaturalEl x')
    (pc : forall (m : cart_cube) (g : hom m (cube n)),
        c _ (cl_at ℓ (rkl_ob m) (x m g)) = c' _ (cl_at ℓ' (rkl_ob m) (x' m g)))
    (pr : forall (m : cart_cube) (g : hom m (cube n)),
        de_at ρ (rkl_ob m) (x m g) = de_at ρ2 (rkl_ob m) (x' m g))
    (pr' : forall (m : cart_cube) (g : hom m (cube n)),
        de_at ρ' (rkl_ob m) (x m g) = de_at ρ2' (rkl_ob m) (x' m g))
    {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ') x (ds_top (cube n)))
    (a : PFam (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ) x ψ)
    (ω : Tube (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ') (wk x) ψ)
    (e : IsFibrePath (coe_map ℓ (fib_decode_kan U0 El0 c) ρ ρ') b a ω)
    (b' : PFam (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2') x'
            (ds_top (cube n)))
    (a' : PFam (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2) x' ψ)
    (ω' : Tube (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2') (wk x') ψ)
    (e' : IsFibrePath (coe_map ℓ' (fib_decode_kan U0 El0 c') ρ2 ρ2') b' a' ω')
    (pb : forall m f h h', elv (b'.1 m f h') = elv (b.1 m f h))
    (pa : forall m f h h', elv (a'.1 m f h') = elv (a.1 m f h))
    (pω : forall m f h h', elv (ω'.1 m f h') = elv (ω.1 m f h))
    (m : cart_cube) (f : hom m (cube (S (S n))))
    (h : ds_holds (ds_pull (cap_sieve n (inr false)) (cube_wk (S n))) f)
    (h' : ds_holds (ds_pull (cap_sieve n (inr false)) (cube_wk (S n))) f)
    : elv ((fib_tube_0 ℓ' (fib_decode_kan U0 El0 c') ρ2 ρ2' xn' b' a' ω' e').1 m f h')
      = elv ((fib_tube_0 ℓ (fib_decode_kan U0 El0 c) ρ ρ' xn b a ω e).1 m f h).
  Proof.
    exact (sq_tube_decode_elv U0 El0 ℓ ℓ' c c' ρ ρ2 (isnaturalel_restrict (cube_wk n) xn)
             (isnaturalel_restrict (cube_wk n) xn')
             (fun m0 g0 => pc m0 (cat_comp g0 (cube_wk n)))
             (fun m0 g0 => pr m0 (cat_comp g0 (cube_wk n))) (fun _ _ h0 => h0)
             (tube_const (coe_ext ℓ (fib_decode_kan U0 El0 c) ρ ρ' xn b a ω e))
             (tube_const (coe_ext ℓ' (fib_decode_kan U0 El0 c') ρ2 ρ2' xn' b' a' ω' e'))
             (fun m1 f1 h1 h1' => coe_ext_decode_elv U0 El0 ℓ ℓ' c c' ρ ρ' ρ2 ρ2' xn xn' pc pr pr'
                                    b a ω e b' a' ω' e' pb pa pω m1 _ _ _)
             m f idpath idpath).
  Qed.

  (** The tube joins the square, on [ψ] and [j = 1], with coercion on
      [j = 0], so has the same values. *)
  Lemma fib_tube_decode_elv (U0 : HSet) (El0 : U0 -> HSet) {Γ Δ Γ' Δ' : Psh}
    (ℓ : CtxLine Γ Δ) (ℓ' : CtxLine Γ' Δ') (c : NatTrans Δ (fib_presheaf U0 El0))
    (c' : NatTrans Δ' (fib_presheaf U0 El0)) (ρ ρ' : DimEnd Γ) (ρ2 ρ2' : DimEnd Γ') {n : nat}
    {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
    {x' : GenEl (Γ := Γ') (cube n)} (xn' : IsNaturalEl x')
    (pc : forall (m : cart_cube) (g : hom m (cube n)),
        c _ (cl_at ℓ (rkl_ob m) (x m g)) = c' _ (cl_at ℓ' (rkl_ob m) (x' m g)))
    (pr : forall (m : cart_cube) (g : hom m (cube n)),
        de_at ρ (rkl_ob m) (x m g) = de_at ρ2 (rkl_ob m) (x' m g))
    (pr' : forall (m : cart_cube) (g : hom m (cube n)),
        de_at ρ' (rkl_ob m) (x m g) = de_at ρ2' (rkl_ob m) (x' m g))
    {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ') x (ds_top (cube n)))
    (a : PFam (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ) x ψ)
    (ω : Tube (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ') (wk x) ψ)
    (e : IsFibrePath (coe_map ℓ (fib_decode_kan U0 El0 c) ρ ρ') b a ω)
    (b' : PFam (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2') x'
            (ds_top (cube n)))
    (a' : PFam (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2) x' ψ)
    (ω' : Tube (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2') (wk x') ψ)
    (e' : IsFibrePath (coe_map ℓ' (fib_decode_kan U0 El0 c') ρ2 ρ2') b' a' ω')
    (pb : forall m f h h', elv (b'.1 m f h') = elv (b.1 m f h))
    (pa : forall m f h h', elv (a'.1 m f h') = elv (a.1 m f h))
    (pω : forall m f h h', elv (ω'.1 m f h') = elv (ω.1 m f h))
    (m : cart_cube) (f : hom m (cube (S (S n))))
    (h h' : ds_holds (ds_pull (fib_sieve ψ) (cube_wk (S n))) f)
    : elv ((fib_tube ℓ' (fib_decode_kan U0 El0 c') ρ2 ρ2' xn' b' a' ω' e').1 m f h')
      = elv ((fib_tube ℓ (fib_decode_kan U0 El0 c) ρ ρ' xn b a ω e).1 m f h).
  Proof.
    pose (E := psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)).
    pose (E' := psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)).
    pose (K := fib_decode_kan U0 El0 c). pose (K' := fib_decode_kan U0 El0 c').
    pose (sq := coe_ext_square_decode_elv U0 El0 ℓ ℓ' c c' ρ ρ' ρ2 ρ2' xn xn' pc pr pr'
                  b a ω e b' a' ω' e' pb pa pω m f idpath idpath).
    pose (Sψ := ds_pull (ds_pull ψ (cube_wk n)) (cube_wk (S n))).
    pose (Se := ds_pull (ds_or (cap_sieve n (inr false)) (cap_sieve n (inr true)))
                  (cube_wk (S n))).
    (* On [ψ] and on the ends. *)
    refine (pfam_join_elv_ty (A1 := E') (A2 := E) (S1 := Sψ) (S1' := Se) (S2 := Sψ) (S2' := Se)
              (fib_tube_psi ℓ' K' ρ2 ρ2' xn' b' a' ω' e')
              (fib_tube_ends ℓ' K' ρ2 ρ2' xn' b' a' ω' e')
              (fib_tube_psi_ends ℓ' K' ρ2 ρ2' xn' b' a' ω' e')
              (fib_tube_psi ℓ K ρ ρ' xn b a ω e) (fib_tube_ends ℓ K ρ ρ' xn b a ω e)
              (fib_tube_psi_ends ℓ K ρ ρ' xn b a ω e) f f (fun p => p) (fun p => p) _ _ h' h).
    - intros p q. exact sq.
    - intros p q.
      pose (S0 := ds_pull (cap_sieve n (inr false)) (cube_wk (S n))).
      pose (S1 := ds_pull (cap_sieve n (inr true)) (cube_wk (S n))).
      (* On [j = 0] and on [j = 1]. *)
      refine (pfam_join_elv_ty (A1 := E') (A2 := E) (S1 := S0) (S1' := S1) (S2 := S0)
                (S2' := S1) (fib_tube_0 ℓ' K' ρ2 ρ2' xn' b' a' ω' e')
                (fib_tube_1 ℓ' K' ρ2 ρ2' xn' b' a' ω' e')
                (fib_tube_ends_agree ℓ' K' ρ2 ρ2' xn' b' a' ω' e')
                (fib_tube_0 ℓ K ρ ρ' xn b a ω e) (fib_tube_1 ℓ K ρ ρ' xn b a ω e)
                (fib_tube_ends_agree ℓ K ρ ρ' xn b a ω e) f f (fun p => p) (fun p => p)
                _ _ p q).
      + intros p0 q0.
        exact (fib_tube_0_decode_elv U0 El0 ℓ ℓ' c c' ρ ρ' ρ2 ρ2' xn xn' pc pr pr' b a ω e
                 b' a' ω' e' pb pa pω m f q0 p0).
      + intros p0 q0. exact sq.
  Qed.

  (** * 2. The fibre path *)

  (** Along lines whose points agree under [c] and [c'], with the same
      ends, fibre paths of inputs with the same values have the same
      values. *)
  Theorem coe_fib_path_decode_elv (U0 : HSet) (El0 : U0 -> HSet) {Γ Δ Γ' Δ' : Psh}
    (ℓ : CtxLine Γ Δ) (ℓ' : CtxLine Γ' Δ') (c : NatTrans Δ (fib_presheaf U0 El0))
    (c' : NatTrans Δ' (fib_presheaf U0 El0)) (ρ ρ' : DimEnd Γ) (ρ2 ρ2' : DimEnd Γ') {n : nat}
    {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
    {x' : GenEl (Γ := Γ') (cube n)} (xn' : IsNaturalEl x')
    (pc : forall (m : cart_cube) (g : hom m (cube n)),
        c _ (cl_at ℓ (rkl_ob m) (x m g)) = c' _ (cl_at ℓ' (rkl_ob m) (x' m g)))
    (pr : forall (m : cart_cube) (g : hom m (cube n)),
        de_at ρ (rkl_ob m) (x m g) = de_at ρ2 (rkl_ob m) (x' m g))
    (pr' : forall (m : cart_cube) (g : hom m (cube n)),
        de_at ρ' (rkl_ob m) (x m g) = de_at ρ2' (rkl_ob m) (x' m g))
    {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ') x (ds_top (cube n)))
    (a : PFam (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ) x ψ)
    (ω : Tube (cl_ty ℓ (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)) ρ') (wk x) ψ)
    (e : IsFibrePath (coe_map ℓ (fib_decode_kan U0 El0 c) ρ ρ') b a ω)
    (b' : PFam (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2') x'
            (ds_top (cube n)))
    (a' : PFam (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2) x' ψ)
    (ω' : Tube (cl_ty ℓ' (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)) ρ2') (wk x') ψ)
    (e' : IsFibrePath (coe_map ℓ' (fib_decode_kan U0 El0 c') ρ2 ρ2') b' a' ω')
    (pb : forall m f h h', elv (b'.1 m f h') = elv (b.1 m f h))
    (pa : forall m f h h', elv (a'.1 m f h') = elv (a.1 m f h))
    (pω : forall m f h h', elv (ω'.1 m f h') = elv (ω.1 m f h))
    (m : cart_cube) (g : hom m (cube (S n)))
    (u u' : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) g)
    : elv ((coe_fib_path ℓ' (fib_decode_kan U0 El0 c') ρ2 ρ2' xn' b' a' ω' e').1 m g u')
      = elv ((coe_fib_path ℓ (fib_decode_kan U0 El0 c) ρ ρ' xn b a ω e).1 m g u).
  Proof.
    pose (E := psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0)).
    pose (E' := psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0)).
    pose (K := fib_decode_kan U0 El0 c). pose (K' := fib_decode_kan U0 El0 c').
    refine (elv_transport (fun w => cpsh_ob E' (m; w)) _ _ @ _
            @ (elv_transport (fun w => cpsh_ob E (m; w)) _ _)^).
    (* The two composites are read at the same point. *)
    assert (qF : end_sect ρ2' (wk x') m g = end_sect ρ' (wk x) m g).
    { unfold end_sect.
      exact (ap (fun d => cat_comp (dim_inst (rkl_ob m) d) (cube_lift g))
               (pr' m (cat_comp g (cube_wk n)))^). }
    pose (F := end_sect ρ' (wk x) m g).
    pose (wxn := isnaturalel_restrict (cube_wk n) xn).
    pose (wxn' := isnaturalel_restrict (cube_wk n) xn').
    pose (h := end_sect_holds ρ' wxn m g).
    pose (h' := transport (fun f => ds_holds (cap_sieve (S n) (de_genel ρ2' (wk x'))) f) qF
                  (end_sect_holds ρ2' wxn' m g)).
    refine (elv_pfam (C := E') (coe_fib_comp ℓ' K' ρ2 ρ2' xn' b' a' ω' e') qF
              (end_sect_holds ρ2' wxn' m g) h' @ _
            @ (elv_pfam (C := E) (coe_fib_comp ℓ K ρ ρ' xn b a ω e) idpath
                 (end_sect_holds ρ' wxn m g) h)^).
    (* Both composites are composites of [fib_el]. *)
    unshelve refine (kan_comp_elv (fib_el_kan U0 El0)
                       (isnaturalel_push c (isnaturalel_cl_genel ℓ wxn))
                       (isnaturalel_push c' (isnaturalel_cl_genel ℓ' wxn'))
                       (decode_cl_genel U0 El0 ℓ ℓ' c c' (wk x) (wk x')
                          (fun m0 g0 => pc m0 (cat_comp g0 (cube_wk n))))
                       _ _ idpath
                       (pfam_push c (fib_el U0 El0) (isnaturalel_cl_genel ℓ wxn)
                          (fib_tube ℓ K ρ ρ' xn b a ω e))
                       (pfam_push c (fib_el U0 El0) (isnaturalel_cl_genel ℓ wxn)
                          (fib_cap ℓ K ρ ρ' xn b a ω e))
                       (fib_tube_cap ℓ K ρ ρ' xn b a ω e)
                       (pfam_push c' (fib_el U0 El0) (isnaturalel_cl_genel ℓ' wxn')
                          (fib_tube ℓ' K' ρ2 ρ2' xn' b' a' ω' e'))
                       (pfam_push c' (fib_el U0 El0) (isnaturalel_cl_genel ℓ' wxn')
                          (fib_cap ℓ' K' ρ2 ρ2' xn' b' a' ω' e'))
                       (fib_tube_cap ℓ' K' ρ2 ρ2' xn' b' a' ω' e')
                       _ _ m F h h').
    - exact (pr (cube n.+1) (cat_comp (cat_id _) (cube_wk n))).
    - exact (pr' (cube n.+1) (cat_comp (cat_id _) (cube_wk n))).
    - intros m0 f0 h0 h0'.
      exact (fib_tube_decode_elv U0 El0 ℓ ℓ' c c' ρ ρ' ρ2 ρ2' xn xn' pc pr pr' b a ω e
               b' a' ω' e' pb pa pω m0 f0 h0 h0').
    - intros m0 f0 h0 h0'.
      exact (coe_ext_square_decode_elv U0 El0 ℓ ℓ' c c' ρ ρ' ρ2 ρ2' xn xn' pc pr pr' b a ω e
               b' a' ω' e' pb pa pω m0 f0 idpath idpath).
  Qed.

End CoeFibPathDecode.
