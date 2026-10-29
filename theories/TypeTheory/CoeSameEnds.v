(** Coercion where the ends of its line coincide. Let [ρ] and [ρ'] be
    ends of a line [ℓ] that agree along a generalised element [x]. Then
    coercion [coe^{ρ→ρ'}] at the points of [x] has the values of the
    identity, and its equivalence structure ([CoeEquivStr]) has the
    values of the identity's ([IdEquivStr]) for [E(ρ')]: the extension
    [a' = Q(ρ, 0)] is the start [ω̃(0)] of the fill, because the face
    [i = ρ] of the square [Q] is its cap face [i = ρ'], where [Q] is
    [ω̃]; and the path [ω'], a composite from [ρ] to [ρ'], is its cap
    [Q(ρ, ·)], which is [ω̃].

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.12, page 450: the equivalence [e] of the
    universe's composite "agrees with [e'] under [r = r']", there
    because [e] is [e'] transported along the line, here by comparing
    values.

    Contents:
    1. Ends that agree along a generalised element
    2. Coercion
    3. The extension
    4. The path

    Layer: TypeTheory.
    Dependencies: IdEquivStr, CoeEquivStr, CoeFibrePath, CoeFibreTube,
    CoeExtend, CoeSquare, CoePartial, CoeMap, LineGenElEnd, LineEnds,
    GlueEquivStr, KanCapRead, KanPiApp, KanStructure, KanFamily, CubeCofibration,
    CubeSieve, CartesianCube, PresheafTypes; Categories Category,
    Functor, Presheaf, Elements, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanPiApp KanCapRead GlueEquivStr LineEnds LineGenElEnd CoeMap CoePartial
  CoeSquare CoeExtend CoeFibreTube CoeFibrePath CoeEquivStr IdEquivStr.

Section CoeSameEnds.

  Context `{Funext} {U : HSet} {El : U -> HSet}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (** * 1. Ends that agree along a generalised element *)

  (** Ends equal at the centre of a natural [x] are equal at every
      point of [x]. *)
  Lemma de_agree_genel {Γ : Psh} (ρ ρ' : DimEnd Γ) {c : nat} {x : GenEl (Γ := Γ) (cube c)}
    (xn : IsNaturalEl x) (es : de_genel ρ x = de_genel ρ' x) (m : cart_cube)
    (g : hom m (cube c))
    : de_at ρ (rkl_ob m) (x m g) = de_at ρ' (rkl_ob m) (x m g).
  Proof.
    exact (de_genel_at ρ xn g @ ap (fun r => dim_subst r g) es @ (de_genel_at ρ' xn g)^).
  Qed.

  Example de_agree_genel_same {Γ : Psh} (ρ : DimEnd Γ) {c : nat} {x : GenEl (Γ := Γ) (cube c)}
    (xn : IsNaturalEl x) (m : cart_cube) (g : hom m (cube c))
    : de_at ρ (rkl_ob m) (x m g) = de_at ρ (rkl_ob m) (x m g)
    := de_agree_genel ρ ρ xn idpath m g.

  (** * 2. Coercion *)

  (** At a point where the ends agree, coercion has the value of the
      identity. *)
  Lemma coe_map_same_at {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) (a : elements Γ)
    (es : de_at ρ (rkl_ob a.1) a.2 = de_at ρ' (rkl_ob a.1) a.2)
    (u : El (cpsh_ob (cl_ty ℓ E ρ) a))
    : elv ((coe_map ℓ K ρ ρ').1 a u) = elv u.
  Proof. exact (elv_kan_coe_same K _ _ _ _ es^ u). Qed.

  (** * 3. The extension *)

  (** The extension of coercion is that of the identity on [E(ρ')]. *)
  Lemma coe_ext_same {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x)
    (es : forall (m : cart_cube) (g : hom m (cube n)),
          de_at ρ (rkl_ob m) (x m g) = de_at ρ' (rkl_ob m) (x m g))
    {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    (m : cart_cube) (g : hom m (cube n)) (u : ds_holds (ds_top (cube n)) g)
    : elv ((coe_ext ℓ K ρ ρ' xn b a ω e).1 m g u)
      = elv ((id_ext (cl_kan ℓ E ρ' K) xn b ω (snd e)).1 m g u).
  Proof.
    pose (d0 := dim_inst n (inr false)).
    assert (eF : cat_comp (end_sect ρ x m g) (cube_lift d0)
                 = end_sect ρ' (wk x) m (cat_comp g d0)).
    { unfold end_sect.
      refine ((assoc _ _ _)^ @ ap (cat_comp _) (cube_lift_comp g d0)^ @ _).
      apply (ap (fun r => cat_comp (dim_inst (rkl_ob m) r) (cube_lift (cat_comp g d0)))).
      exact (es m g @ ap (de_at ρ' (rkl_ob m)) (ap (x m) (cap_read_map (inr false) g)^)). }
    refine (coe_ext_value ℓ K ρ ρ' xn b a ω e m g u @ _).
    refine (elv_pfam (coe_ext_square ℓ K ρ ρ' xn b a ω e) eF idpath idpath @ _).
    refine (coe_square_face ℓ K ρ ρ' xn b a ω e m (cat_comp g d0) @ _).
    exact (id_ext_value (cl_kan ℓ E ρ' K) xn b ω (snd e) m g u)^.
  Qed.

  (** As fields of the two equivalence structures. *)
  Example coe_equivstr_el_same {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x)
    (es : forall (m : cart_cube) (g : hom m (cube n)),
          de_at ρ (rkl_ob m) (x m g) = de_at ρ' (rkl_ob m) (x m g))
    {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (a0 : PFam (cl_ty ℓ E ρ') x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    (e0 : IsFibrePath (cpshmap_id (cl_ty ℓ E ρ')) b a0 ω)
    (m : cart_cube) (g : hom m (cube n)) (u : ds_holds (ds_top (cube n)) g)
    : elv ((eqv_el (coe_equivstr ℓ K ρ ρ') x xn ψ b a ω e).1 m g u)
      = elv ((eqv_el (id_equivstr (cl_kan ℓ E ρ' K)) x xn ψ b a0 ω e0).1 m g u)
    := coe_ext_same ℓ K ρ ρ' xn es b a ω e m g u
       @ ap (fun e1 => elv ((id_ext (cl_kan ℓ E ρ' K) xn b ω e1).1 m g u))
            (path_ishprop (snd e) (snd e0)).

  (** * 4. The path *)

  (** The fibre path of coercion is the fill [ω̃], the path of the
      identity on [E(ρ')]. *)
  Lemma coe_fib_path_same {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} {x : GenEl (Γ := Γ) (cube n)}
    (xn : IsNaturalEl x)
    (es : forall (m : cart_cube) (g : hom m (cube n)),
          de_at ρ (rkl_ob m) (x m g) = de_at ρ' (rkl_ob m) (x m g))
    {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    (m : cart_cube) (g : hom m (cube (S n)))
    (u : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) g)
    : elv ((coe_fib_path ℓ K ρ ρ' xn b a ω e).1 m g u)
      = elv ((path_fill (cl_kan ℓ E ρ' K) xn b ω (snd e)).1 m g idpath).
  Proof.
    pose (yn := isnaturalel_restrict (cube_wk n) xn).
    pose (hS := end_sect_holds ρ' yn m g).
    pose (hS' := transport (fun r => ds_holds (cap_sieve (S n) r) (end_sect ρ' (wk x) m g))
                   (es (cube (S n)) (cat_comp (cat_id _) (cube_wk n)))^ hS).
    refine (elv_transport (fun w => cpsh_ob E (m; w)) _ _ @ _).
    refine (ap elv (kan_comp_cap K _ _ _ _ _ _ _ (fib_tube_cap ℓ K ρ ρ' xn b a ω e) m _
                      hS' hS)^ @ _).
    exact (coe_square_face ℓ K ρ ρ' xn b a ω e m g).
  Qed.

  Example coe_equivstr_path_same {Γ Δ : Psh} (ℓ : CtxLine Γ Δ)
    {E : CodePsh U El (elements Δ)} (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat}
    {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
    (es : forall (m : cart_cube) (g : hom m (cube n)),
          de_at ρ (rkl_ob m) (x m g) = de_at ρ' (rkl_ob m) (x m g))
    {ψ : DSieve (cube n)}
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (a0 : PFam (cl_ty ℓ E ρ') x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (wk x) ψ) (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    (e0 : IsFibrePath (cpshmap_id (cl_ty ℓ E ρ')) b a0 ω)
    (m : cart_cube) (g : hom m (cube (S n)))
    (u : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) g)
    : elv ((eqv_path (coe_equivstr ℓ K ρ ρ') x xn ψ b a ω e).1 m g u)
      = elv ((eqv_path (id_equivstr (cl_kan ℓ E ρ' K)) x xn ψ b a0 ω e0).1 m g u)
    := coe_fib_path_same ℓ K ρ ρ' xn es b a ω e m g u
       @ ap (fun e1 => elv ((path_fill (cl_kan ℓ E ρ' K) xn b ω e1).1 m g u))
            (path_ishprop (snd e) (snd e0)).

End CoeSameEnds.

Arguments de_agree_genel {_ Γ} ρ ρ' {c x} xn es m g.
Arguments coe_map_same_at {_ U El Γ Δ} ℓ {E} K ρ ρ' a es u.
Arguments coe_ext_same {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn es {ψ} b a ω e m g u.
Arguments coe_fib_path_same {_ U El Γ Δ} ℓ {E} K ρ ρ' {n x} xn es {ψ} b a ω e m g u.
