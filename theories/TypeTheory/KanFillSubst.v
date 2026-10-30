(** Fillers along a substitution, by their values. The filler of
    [A[σ]] ([KanSubst.kan_subst]) along [x] has the values of the
    filler of [A] along [σ ∘ x], and so do the path filler and the
    identity's extension built from it ([CoeExtend.path_fill],
    [IdEquivStr.id_ext]). These two also have the same values along
    elements with the same points and inputs with the same values. Two
    Kan types decoded from maps into the universe can so be compared
    where the maps agree.

    Original over KanSubst, KanFill, KanFillValue and IdEquivStr; the
    stability of filling under re-indexing is Orton and Pitts, "Axioms
    for modelling cubical type theory in a topos", LMCS 14(4:23) (2018),
    arXiv 1712.04864v4, Lemma 5.10, page 11.

    Contents:
    1. Along a substitution
    2. Along a path of elements

    Layer: TypeTheory.
    Dependencies: IdEquivStr, CoeExtend, KanFillValue, KanFill, KanSubst,
    KanCapRead, KanPiApp, GlueEquivStr, KanStructure, KanFamily,
    CubeCofibration, CubeSieve, CartesianCube, PresheafTypes; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanSubst KanFill KanFillValue KanCapRead KanPiApp GlueEquivStr
  CoeExtend IdEquivStr.

Section KanFillSubst.

  Context `{Funext} {U : HSet} {El : U -> HSet}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation wk x := (genel_restrict (cube_wk _) x).
  Local Notation elv := (elv (U := U) (El := El)).

  (** * 1. Along a substitution *)

  Lemma kan_fill_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) (A : CodePsh U El (elements Γ))
    (K : KanStr A) {n : nat} (x : GenEl (Γ := Δ) (cube (S n))) (xn : IsNaturalEl x)
    (r : dim_term n) (φ : DSieve (cube n)) (t : Tube (psh_ty_mor U El cart_cube σ A) x φ)
    (b : Cap (psh_ty_mor U El cart_cube σ A) x r)
    (a : PAgree (A := psh_ty_mor U El cart_cube σ A) t b)
    (m : cart_cube) (f : hom m (cube (S n))) (u : ds_holds (ds_top (cube (S n))) f)
    : elv ((kan_fill (kan_subst σ A K) x xn r φ t b a).1 m f u)
      = elv ((kan_fill K (genel_push σ x) (isnaturalel_push σ xn) r φ (pfam_push σ A xn t)
                (pfam_push σ A xn b) a).1 m f u).
  Proof.
    refine (elv_transport (fun w => cpsh_ob A (m; σ m w)) _ _ @ _
            @ (elv_transport (fun w => cpsh_ob A (m; w)) _ _)^).
    unfold fill_comp.
    pose (y := genel_push σ (genel_restrict (cube_lift (cube_wk n)) x)).
    pose (t1 := pfam_push σ A (isnaturalel_restrict _ xn) (tube_restrict (cube_wk n) t)).
    pose (t2 := tube_restrict (cube_wk n) (pfam_push σ A xn t) : Tube A y (ds_pull φ (cube_wk n))).
    pose (b1 := pfam_push σ A (isnaturalel_restrict _ xn) (cap_restrict (cube_wk n) b)).
    pose (b2 := cap_restrict (cube_wk n) (pfam_push σ A xn b)
                : Cap A y (dim_subst r (cube_wk n))).
    exact (ap (fun c : Cap A y (dim_last n)
               => elv (c.1 m (cat_comp f (dim_inst (S n) (dim_last n))) (fill_holds f)))
             (kan_comp_congr K y (isnaturalel_push σ (isnaturalel_restrict _ xn))
                (isnaturalel_restrict _ (isnaturalel_push σ xn)) _ _ _
                (path_pfam t1 t2 (fun _ _ _ => idpath)) (path_pfam b1 b2 (fun _ _ _ => idpath))
                (pagree_tube_cap (cube_wk n) a) _)).
  Qed.

  Lemma path_fill_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) (A : CodePsh U El (elements Γ))
    (K : KanStr A) {n : nat} {x : GenEl (Γ := Δ) (cube n)} (xn : IsNaturalEl x)
    {ψ : DSieve (cube n)} (b : PFam (psh_ty_mor U El cart_cube σ A) x (ds_top (cube n)))
    (ω : Tube (psh_ty_mor U El cart_cube σ A) (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    (m : cart_cube) (f : hom m (cube (S n))) (u : ds_holds (ds_top (cube (S n))) f)
    : elv ((path_fill (kan_subst σ A K) xn b ω e1).1 m f u)
      = elv ((path_fill K (isnaturalel_push σ xn) (pfam_push σ A xn b)
                (pfam_push σ A (isnaturalel_restrict _ xn) ω) e1).1 m f u).
  Proof.
    refine (kan_fill_subst σ A K (wk x) _ (inr true) ψ ω (path_end_cap b) e1 m f u @ _).
    symmetry. refine (kan_fill_elv K _ _ (fun _ _ => idpath) idpath idpath _ _ _ _ _ _ _ _ m f u u).
    - intros m0 f0 h0 h0'. exact (elv_pfam _ idpath h0' h0).
    - intros m0 f0 h0 h0'. reflexivity.
  Qed.

  Lemma id_ext_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) (A : CodePsh U El (elements Γ))
    (K : KanStr A) {n : nat} {x : GenEl (Γ := Δ) (cube n)} (xn : IsNaturalEl x)
    {ψ : DSieve (cube n)} (b : PFam (psh_ty_mor U El cart_cube σ A) x (ds_top (cube n)))
    (ω : Tube (psh_ty_mor U El cart_cube σ A) (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    (m : cart_cube) (g : hom m (cube n)) (u : ds_holds (ds_top (cube n)) g)
    : elv ((id_ext (kan_subst σ A K) xn b ω e1).1 m g u)
      = elv ((id_ext K (isnaturalel_push σ xn) (pfam_push σ A xn b)
                (pfam_push σ A (isnaturalel_restrict _ xn) ω) e1).1 m g u).
  Proof.
    refine (id_ext_value _ xn b ω e1 m g u @ _
            @ (id_ext_value K (isnaturalel_push σ xn) (pfam_push σ A xn b)
                 (pfam_push σ A (isnaturalel_restrict _ xn) ω) e1 m g u)^).
    exact (path_fill_subst σ A K xn b ω e1 m _ idpath).
  Qed.

  (** * 2. Along a path of elements *)

  Lemma path_fill_line {Θ : Psh} {Z : CodePsh U El (elements Θ)} (KZ : KanStr Z) {n : nat}
    {x x' : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x) (xn' : IsNaturalEl x')
    (p : forall (m : cart_cube) (f : hom m (cube n)), x m f = x' m f) {ψ : DSieve (cube n)}
    (b : PFam Z x (ds_top (cube n))) (ω : Tube Z (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    (b' : PFam Z x' (ds_top (cube n))) (ω' : Tube Z (wk x') ψ)
    (e1' : TubeEnd ω' (tube_const (pfam_sub ψ b')) (inr true))
    (pb : forall m f h h', elv (b'.1 m f h') = elv (b.1 m f h))
    (pω : forall m f h h', elv (ω'.1 m f h') = elv (ω.1 m f h))
    (m : cart_cube) (f : hom m (cube (S n))) (u u' : ds_holds (ds_top (cube (S n))) f)
    : elv ((path_fill KZ xn' b' ω' e1').1 m f u') = elv ((path_fill KZ xn b ω e1).1 m f u).
  Proof.
    exact (kan_fill_elv KZ _ _ (fun m0 f0 => p m0 (cat_comp f0 (cube_wk n))) idpath idpath
             ω (path_end_cap b) e1 ω' (path_end_cap b') e1' pω
             (fun m0 f0 h0 h0' => pb m0 _ idpath idpath) m f u u').
  Qed.

  Lemma id_ext_line {Θ : Psh} {Z : CodePsh U El (elements Θ)} (KZ : KanStr Z) {n : nat}
    {x x' : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x) (xn' : IsNaturalEl x')
    (p : forall (m : cart_cube) (f : hom m (cube n)), x m f = x' m f) {ψ : DSieve (cube n)}
    (b : PFam Z x (ds_top (cube n))) (ω : Tube Z (wk x) ψ)
    (e1 : TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true))
    (b' : PFam Z x' (ds_top (cube n))) (ω' : Tube Z (wk x') ψ)
    (e1' : TubeEnd ω' (tube_const (pfam_sub ψ b')) (inr true))
    (pb : forall m f h h', elv (b'.1 m f h') = elv (b.1 m f h))
    (pω : forall m f h h', elv (ω'.1 m f h') = elv (ω.1 m f h))
    (m : cart_cube) (g : hom m (cube n)) (u u' : ds_holds (ds_top (cube n)) g)
    : elv ((id_ext KZ xn' b' ω' e1').1 m g u') = elv ((id_ext KZ xn b ω e1).1 m g u).
  Proof.
    refine (id_ext_value KZ xn' b' ω' e1' m g u' @ _ @ (id_ext_value KZ xn b ω e1 m g u)^).
    exact (path_fill_line KZ xn xn' p b ω e1 b' ω' e1' pb pω m _ idpath idpath).
  Qed.

End KanFillSubst.
