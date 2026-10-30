(** Aligned Glue structures over equal cofibrations. Two Glue data
    [(φ, T, A, w, K, E, K_T)] and [(φ', T', A', w', K', E', K_T')] over
    one context give equal fibrant types [Glue [φ ↦ (T, w)] A] with
    their aligned Kan structures ([GlueAligned.glue_kan_aligned]) once
    [φ = φ'], the fibrant types [(T, K_T)] and [(T', K_T')] agree along
    the cast between the two restricted contexts ([restr_cast]),
    [(A, K) = (A', K')], and the maps and the equivalence structures
    have the same values at points with the same underlying point
    ([glue_aligned_path]). Each is a path induction, after which the
    values decide the maps and, by [path_equivstr], the structures.
    The data of the universe's composite along a map of cubes are
    related this way: their cofibrations are equal only by a path.

    Original over GlueAligned and KanCwF, following Cohen, Coquand,
    Huber and Mörtberg, "Cubical type theory: a constructive
    interpretation of the univalence axiom", TYPES 2015, arXiv
    1611.02108v1, p. 21: Glue's composition structure is stable under
    substitution (Theorem 17), and restriction in the semantic universe
    along [f] is substitution along [y f] (Definition 18).

    Contents:
    1. The cast between restrictions to equal cofibrations
    2. Equivalence structures from their values
    3. Aligned Glue structures from their data

    Layer: TypeTheory.
    Dependencies: GlueAligned, KanCwF, GlueEquivStr, PresheafGlueAction,
    PresheafPartialMap, PresheafCofType, KanPiApp, KanStructure,
    KanFamily, CubeCofibration, CubeSieve, CartesianCube, PresheafPiData, PresheafCwF,
    PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData CartesianCube
  CubeSieve CubeCofibration KanFamily KanStructure KanPiApp PresheafCofType PresheafPartialMap
  PresheafGlueAction GlueEquivStr GlueAligned KanCwF.

Section GlueAlignedPath.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true)).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation FTy := (cwf_ty (fib_cwf U El)).
  Local Notation Ty := (cwf_ty (psh_cwf U El cart_cube)).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation elv := (elv (U := U) (El := El)).

  (** * 1. The cast between restrictions to equal cofibrations *)

  (** [Γ, φ'] to [Γ, φ] for [φ = φ']. *)
  Definition restr_cast {Γ : Psh} {φ φ' : NatTrans Γ cof_psh} (p : φ = φ')
    : NatTrans (Restr Γ φ') (Restr Γ φ)
    := transport (fun ψ => NatTrans (Restr Γ ψ) (Restr Γ φ)) p (nattrans_id _).

  Example restr_cast_idpath {Γ : Psh} (φ : NatTrans Γ cof_psh)
    : restr_cast (idpath φ) = nattrans_id _ := idpath.

  (** It keeps the point of [Γ]. *)
  Lemma restr_cast_point {Γ : Psh} {φ φ' : NatTrans Γ cof_psh} (p : φ = φ') (m : cart_cube)
    (z : Restr Γ φ' m)
    : (restr_cast p m z).1 = z.1.
  Proof. destruct p. reflexivity. Qed.

  (** * 2. Equivalence structures from their values *)

  (** Two equivalence structures with the same extensions and paths are
      equal; the other fields are propositions. *)
  Lemma path_equivstr {Δ : Psh} {X Y : CodePsh U El (elements Δ)} {w : CpshMap U El X Y}
    (E E' : EquivStr w)
    (pel : forall n x xn ψ b a ω e m f h,
        (eqv_el E (n := n) x xn ψ b a ω e).1 m f h = (eqv_el E' x xn ψ b a ω e).1 m f h)
    (ppath : forall n x xn ψ b a ω e m f h,
        (eqv_path E (n := n) x xn ψ b a ω e).1 m f h = (eqv_path E' x xn ψ b a ω e).1 m f h)
    : E = E'.
  Proof.
    destruct E as [el pa ea pag pf eu pu], E' as [el' pa' ea' pag' pf' eu' pu'].
    cbn in pel, ppath.
    assert (q : el = el').
    { repeat (apply path_forall; intro). apply path_pfam. apply pel. }
    destruct q.
    assert (q : pa = pa').
    { repeat (apply path_forall; intro). apply path_pfam. apply ppath. }
    destruct q.
    assert (q : ea = ea') by apply path_ishprop. destruct q.
    assert (q : pag = pag') by apply path_ishprop. destruct q.
    assert (q : pf = pf') by apply path_ishprop. destruct q.
    assert (q : eu = eu') by apply path_ishprop. destruct q.
    assert (q : pu = pu') by apply path_ishprop. destruct q.
    reflexivity.
  Qed.

  (** * 3. Aligned Glue structures from their data *)

  Context (pshpic : forall I : cart_cube, PiData U El cart_cube (yoneda_obj cart_cube I) -> U)
    (El_pshpic : forall (I : cart_cube) (W : PiData U El cart_cube (yoneda_obj cart_cube I)),
        El (pshpic I W) <~> PiTm U El cart_cube W)
    (sigc : forall u : U, (El u -> U) -> U)
    (El_sigc : forall (u : U) (b : El u -> U), El (sigc u b) <~> {x : El u & El (b x)})
    (idc : forall u : U, El u -> El u -> U)
    (El_idc : forall (u : U) (x y : El u), El (idc u x y) <~> x = y).

  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).

  (** Glue data over [φ] and [φ'] with [φ = φ'], whose types, maps and
      structures agree, give the same fibrant Glue type. *)
  Theorem glue_aligned_path {Γ : Psh} {φ φ' : NatTrans Γ cof_psh} (pφ : φ = φ')
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    (KT : KanStr T)
    {T' : Ty (Restr Γ φ')} {A' : Ty Γ} (w' : PshPartialMap φ' T' A') (K' : KanStr A')
    (E' : EquivStr (w' : CpshMap U El T' (psh_ty_mor U El cart_cube (incl Γ φ') A')))
    (KT' : KanStr T')
    (pT : ty_subst FTy (restr_cast pφ) ((T; KT) : FTy _) = (T'; KT'))
    (pA : ((A; K) : FTy Γ) = (A'; K'))
    (pw : forall (m : cart_cube) (z : Restr Γ φ m) (z' : Restr Γ φ' m), z.1 = z'.1 ->
          forall u u', elv u = elv u' -> elv (w.1 (m; z) u) = elv (w'.1 (m; z') u'))
    (pel : forall (j : nat) (x0 : GenEl (Γ := Restr Γ φ) (cube j)) (xn0 : IsNaturalEl x0)
             (z : GenEl (Γ := Restr Γ φ') (cube j)) (zn : IsNaturalEl z)
             (pz : forall (m : cart_cube) (g : hom m (cube j)), (x0 m g).1 = (z m g).1)
             (χ : DSieve (cube j))
             (bb : PFam _ x0 (ds_top (cube j))) (aa : PFam _ x0 χ)
             (ωω : Tube _ (genel_restrict (cube_wk j) x0) χ) (ee : IsFibrePath _ bb aa ωω)
             (bb' : PFam _ z (ds_top (cube j))) (aa' : PFam _ z χ)
             (ωω' : Tube _ (genel_restrict (cube_wk j) z) χ) (ee' : IsFibrePath _ bb' aa' ωω'),
           (forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q')) ->
           (forall m f q q', elv (aa.1 m f q) = elv (aa'.1 m f q')) ->
           (forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q')) ->
           forall (m : cart_cube) (f : hom m (cube j)) (u u' : ds_holds (ds_top (cube j)) f),
           elv ((eqv_el E x0 xn0 χ bb aa ωω ee).1 m f u)
           = elv ((eqv_el E' z zn χ bb' aa' ωω' ee').1 m f u'))
    (ppath : forall (j : nat) (x0 : GenEl (Γ := Restr Γ φ) (cube j)) (xn0 : IsNaturalEl x0)
               (z : GenEl (Γ := Restr Γ φ') (cube j)) (zn : IsNaturalEl z)
               (pz : forall (m : cart_cube) (g : hom m (cube j)), (x0 m g).1 = (z m g).1)
               (χ : DSieve (cube j))
               (bb : PFam _ x0 (ds_top (cube j))) (aa : PFam _ x0 χ)
               (ωω : Tube _ (genel_restrict (cube_wk j) x0) χ) (ee : IsFibrePath _ bb aa ωω)
               (bb' : PFam _ z (ds_top (cube j))) (aa' : PFam _ z χ)
               (ωω' : Tube _ (genel_restrict (cube_wk j) z) χ)
               (ee' : IsFibrePath _ bb' aa' ωω'),
             (forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q')) ->
             (forall m f q q', elv (aa.1 m f q) = elv (aa'.1 m f q')) ->
             (forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q')) ->
             forall (m : cart_cube) (f : hom m (cube (S j)))
               (u u' : ds_holds (ds_pull (ds_top (cube j)) (cube_wk j)) f),
             elv ((eqv_path E x0 xn0 χ bb aa ωω ee).1 m f u)
             = elv ((eqv_path E' z zn χ bb' aa' ωω' ee').1 m f u'))
    : ((glue_ty w; glue_kan_aligned w K E KT) : FTy Γ)
      = (glue_ty w'; glue_kan_aligned w' K' E' KT').
  Proof.
    destruct pφ.
    pose proof ((ty_subst_id FTy _)^ @ pT) as q. clear pT.
    apply (equiv_path_sigma _ _ _)^-1 in q. destruct q as [pT pKT].
    simpl in pT. destruct pT. simpl in pKT. destruct pKT.
    apply (equiv_path_sigma _ _ _)^-1 in pA. destruct pA as [pA pK].
    simpl in pA. destruct pA. simpl in pK. destruct pK.
    assert (q : w = w').
    { apply path_sigma_hprop. apply path_forall; intros [m z]. apply path_forall; intro u.
      apply elv_inj. exact (pw m z z idpath u u idpath). }
    destruct q.
    assert (q : E = E').
    { apply path_equivstr; intros n x xn ψ b a ω e m f u; apply elv_inj.
      - refine (pel n x xn x xn (fun _ _ => idpath) ψ b a ω e b a ω e _ _ _ m f u u);
          intros m0 f0 q q'; exact (ap (fun d => elv (_ m0 f0 d)) (path_ishprop q q')).
      - refine (ppath n x xn x xn (fun _ _ => idpath) ψ b a ω e b a ω e _ _ _ m f u u);
          intros m0 f0 q q'; exact (ap (fun d => elv (_ m0 f0 d)) (path_ishprop q q')). }
    destruct q. reflexivity.
  Qed.

End GlueAlignedPath.
