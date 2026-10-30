(** Glue's extension and weak glueing along a substitution. For
    [σ : Δ → Γ], weak glueing in [Glue(φσ, Tσ, Aσ, w[σ])] with [K]
    restricted along [σ], from inputs over a line [x] of [Δ], has the
    values of weak glueing in [Glue(φ, T, A, w)] with [K] from inputs
    with the same values over any line equal to [σ ∘ x]
    ([weak_glue_subst]): the two glued elements agree across
    [glue_ty_subst] by [GlueInMor.glue_ext], since their [unglue] are the
    composites in [A], which agree by [KanPiApp.kan_comp_elv], and where
    [φ] holds both are the given partial elements. The extension of
    [GlueEquivFam] built from [glue_eqv_subst σ w E] has the values of
    the one built from [E] ([ge_t_subst], [ge_tube_subst]), so weak
    glueing with it does too ([weak_glue_ge_subst]).

    Original over GlueDataSubst, GlueEquivFam and GlueWeak, following
    Cohen, Coquand, Huber and Mörtberg, "Cubical type theory: a
    constructive interpretation of the univalence axiom", TYPES 2015,
    arXiv 1611.02108v1, section 8.2, equations (3), p. 20, which ask
    Glue's composition structure to be stable under substitution; weak
    glueing is the step of that structure this file carries along [σ].

    Contents:
    1. Paths of equivalence structures along paths of lines
    2. Paths of [w[σ]]'s equivalence structure
    3. [unglue] of elements with the same value
    4. The extension of [w[σ]]
    5. Weak glueing along the substitution

    Layer: TypeTheory.
    Dependencies: GlueDataSubst, GlueWeak, GlueWeakBase, GlueEquivLaws,
    GlueEquivFam, GlueEquivSieve, GlueEquivLift, GlueInMor,
    GlueFamPartial, KanAdjustSubst, KanCapRead, KanFill, KanJoin,
    PresheafGlueSubst, PresheafPartialMapSubst, PresheafPartialSubst,
    GlueEquivSubst, EquivStrTransport, CpshMapJoin, GlueEquivStr,
    GlueUnglueNat, PresheafGlueAction, PresheafGlueFibre,
    PresheafPartialMap, PresheafCofType, KanCwF, KanPiApp, KanSubst,
    KanStructure, KanFamily, CubeCofibration, CubeSieve, CartesianCube,
    PresheafPiData, PresheafCwF, PresheafTypes, CwF; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements, Yoneda;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData CartesianCube
  CubeSieve CubeCofibration KanFamily KanStructure KanSubst KanPiApp KanCwF PresheafCofType
  PresheafPartialMap PresheafGlueFibre PresheafGlueAction GlueUnglueNat GlueEquivStr CpshMapJoin
  EquivStrTransport GlueEquivSubst PresheafPartialSubst PresheafPartialMapSubst PresheafGlueSubst
  GlueDataSubst GlueFamPartial GlueInMor GlueEquivLift GlueEquivSieve GlueEquivFam GlueWeakBase
  GlueEquivLaws GlueWeak KanJoin KanFill KanCapRead KanAdjustSubst.

(** * 1. Paths of equivalence structures along paths of lines *)

Section EqvPathLine.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  Lemma elv_eqv_path_line {Θ : Psh} {X Y : CodePsh U El (elements Θ)} {w : CpshMap U El X Y}
    (E : EquivStr w) {n : nat} {x x' : GenEl (cube n)} (Q : x = x') (xn : IsNaturalEl x)
    (xn' : IsNaturalEl x') (ψ : DSieve (cube n)) (b : PFam Y x (ds_top (cube n)))
    (a : PFam X x ψ) (ω : Tube Y (wk x) ψ) (e : IsFibrePath w b a ω)
    (b' : PFam Y x' (ds_top (cube n))) (a' : PFam X x' ψ) (ω' : Tube Y (wk x') ψ)
    (e' : IsFibrePath w b' a' ω')
    (pb : forall m f h, elv (b'.1 m f h) = elv (b.1 m f h))
    (pa : forall m f h, elv (a'.1 m f h) = elv (a.1 m f h))
    (pω : forall m f h, elv (ω'.1 m f h) = elv (ω.1 m f h))
    (m : cart_cube) (f : hom m (cube (S n))) (u : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) f)
    : elv ((eqv_path E x' xn' ψ b' a' ω' e').1 m f u) = elv ((eqv_path E x xn ψ b a ω e).1 m f u).
  Proof.
    destruct Q.
    pose (Pb := path_pfam b' b (fun m0 f0 h0 => elv_inj (pb m0 f0 h0))). destruct Pb.
    pose (Pa := path_pfam a' a (fun m0 f0 h0 => elv_inj (pa m0 f0 h0))). destruct Pa.
    pose (Pω := path_pfam (A := Y) ω' ω (fun m0 f0 h0 => elv_inj (pω m0 f0 h0))). destruct Pω.
    destruct (path_ishprop xn xn'), (path_ishprop e e'). reflexivity.
  Qed.

  (** A family's value restricted along an arrow is its value at the
      composite. *)
  Lemma elv_pfam_mor {Θ : Psh} (C : CodePsh U El (elements Θ)) {n : nat}
    {x : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x) {S : DSieve (cube n)} (G : PFam C x S)
    {m : cart_cube} (f : hom m (cube n)) (u : ds_holds S f) {L : cart_cube} {δ : Θ L}
    (g0 : hom ((m; x m f) : elements Θ) (L; δ))
    (u' : ds_holds S (cat_comp (g0.1 : hom (A := cart_cube) L m) f))
    : elv (cpsh_mor C g0 (G.1 m f u))
      = elv (G.1 L (cat_comp (g0.1 : hom (A := cart_cube) L m) f) u').
  Proof.
    destruct g0 as [h0 e1]. pose (h1 := h0 : hom (A := cart_cube) L m).
    refine (elv_cpsh_mor C idpath (e1^ @ xn m L h1 f) (h0; e1) (h1; xn m L h1 f) idpath idpath
            @ _).
    exact (ap elv (G.2 m L h1 f _ u u' (xn m L h1 f) idpath)).
  Qed.

  (** Restriction commutes with carrying along a path of types. *)
  Lemma elv_cpsh_mor_transport {Θ : Psh} {B1 B2 : CodePsh U El (elements Θ)} (e : B1 = B2)
    {a a' : elements Θ} (g0 : hom a a') (y : El (cpsh_ob B1 a))
    : elv (cpsh_mor B2 g0 (transport (fun B => El (cpsh_ob B a)) e y)) = elv (cpsh_mor B1 g0 y).
  Proof. destruct e. reflexivity. Qed.

End EqvPathLine.

Section GlueWeakSubst.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U El cart_cube (yoneda_obj cart_cube I) -> U)
    (El_pshpic : forall (I : cart_cube) (W : PiData U El cart_cube (yoneda_obj cart_cube I)),
        El (pshpic I W) <~> PiTm U El cart_cube W)
    (sigc : forall u : U, (El u -> U) -> U)
    (El_sigc : forall (u : U) (b : El u -> U), El (sigc u b) <~> {x : El u & El (b x)})
    (idc : forall u : U, El u -> El u -> U)
    (El_idc : forall (u : U) (x y : El u), El (idc u x y) <~> x = y).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation M := (psh_cwf U El cart_cube).
  Local Notation Ty := (cwf_ty M).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation rmor := (psh_restrict_mor U El cofc El_cofc).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation partial_map_subst := (partial_map_subst U El cofc El_cofc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation glue_ty_subst :=
    (glue_ty_subst U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation ungl := (unglue_map (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).
  Local Notation cof_lift := (cof_lift U El cofc El_cofc).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  #[local] Instance ishprop_El_cofc_wsubst (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 2. Paths of [w[σ]]'s equivalence structure *)

  Theorem elv_glue_eqv_subst_path {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    {n : nat} (x : GenEl (Γ := Restr Δ (nattrans_comp σ φ)) (cube n)) (xn : IsNaturalEl x)
    (ψ : DSieve (cube n))
    (b : PFam (psh_ty_mor U El cart_cube (incl Δ (nattrans_comp σ φ))
                 (psh_ty_mor U El cart_cube σ A)) x (ds_top (cube n)))
    (a : PFam (psh_ty_mor U El cart_cube (rmor σ φ) T) x ψ)
    (ω : Tube (psh_ty_mor U El cart_cube (incl Δ (nattrans_comp σ φ))
                 (psh_ty_mor U El cart_cube σ A)) (wk x) ψ)
    (e : IsFibrePath (partial_map_subst σ w : CpshMap U El _ _) b a ω)
    (x' : GenEl (Γ := Restr Γ φ) (cube n)) (Q : genel_push (rmor σ φ) x = x')
    (xn' : IsNaturalEl x')
    (b' : PFam (psh_ty_mor U El cart_cube (incl Γ φ) A) x' (ds_top (cube n)))
    (a' : PFam T x' ψ) (ω' : Tube (psh_ty_mor U El cart_cube (incl Γ φ) A) (wk x') ψ)
    (e' : IsFibrePath (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)) b' a' ω')
    (pb : forall m f h, elv (b'.1 m f h) = elv (b.1 m f h))
    (pa : forall m f h, elv (a'.1 m f h) = elv (a.1 m f h))
    (pω : forall m f h, elv (ω'.1 m f h) = elv (ω.1 m f h))
    (m : cart_cube) (f : hom m (cube (S n)))
    (u : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) f)
    : elv ((eqv_path (glue_eqv_subst σ w E) x xn ψ b a ω e).1 m f u)
      = elv ((eqv_path E x' xn' ψ b' a' ω' e').1 m f u).
  Proof.
    pose (eY := psh_restrict_mor_incl_ty U El cofc El_cofc σ φ A).
    refine (ap (fun z : Tube _ (wk x) _ => elv (z.1 m f u))
              (snd (eqv_el_map_path U El (partial_map_subst_path σ w) _ x xn ψ b a ω e)) @ _).
    refine (elv_eqv_path_transport U El idpath eY (eqv_subst (rmor σ φ) E) x xn ψ b a ω _ m f u
            @ _).
    symmetry. unshelve refine (elv_eqv_path_line U El E Q _ xn' ψ _ _ _ _ b' a' ω' e' _ _ _ m f u).
    - intros m0 f0 h0. exact (pb m0 f0 h0 @ (elv_pfam_ty U El eY^ b m0 f0 h0)^).
    - intros m0 f0 h0. exact (pa m0 f0 h0).
    - intros m0 f0 h0. exact (pω m0 f0 h0 @ (elv_pfam_ty U El eY^ ω m0 f0 h0)^).
  Qed.

  (** * 3. [unglue] of elements with the same value *)

  Lemma elv_unglue_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (a : elements Δ)
    (u : El (cpsh_ob (glue_ty (partial_map_subst σ w)) a))
    (u' : El (cpsh_ob (glue_ty w) (elements_on_nattrans σ a))) (q : elv u = elv u')
    : elv (unglue U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc (partial_map_subst σ w) a u)
      = elv (unglue U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc w
               (elements_on_nattrans σ a) u').
  Proof.
    assert (P : transport (fun B => El (cpsh_ob B a)) (glue_ty_subst σ w) u' = u).
    { apply elv_inj. exact (elv_transport (fun B => cpsh_ob B a) (glue_ty_subst σ w) u' @ q^). }
    destruct P. exact (ap elv (unglue_glue_ty_subst σ w a u')).
  Qed.

  (** * 4. The extension of [w[σ]] *)

  Section Ext.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
      {A : Ty Γ} (w : PshPartialMap φ T A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {n : nat} {x : GenEl (Γ := Δ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam (psh_ty_mor U El cart_cube σ A) x (ds_top (cube n))) (ψ : DSieve (cube n))
      (g : PFam (glue_ty (partial_map_subst σ w)) x ψ)
      (gb : PAgree (A := psh_ty_mor U El cart_cube σ A)
              (pfam_map (ungl (partial_map_subst σ w)) g) b)
      {x' : GenEl (Γ := Γ) (cube n)} (Q : genel_push σ x = x') (xn' : IsNaturalEl x')
      (b' : PFam A x' (ds_top (cube n))) (g' : PFam (glue_ty w) x' ψ)
      (gb' : PAgree (A := A) (pfam_map (ungl w) g') b')
      (hb : forall m f p p', elv (b.1 m f p) = elv (b'.1 m f p'))
      (hg : forall m f p p', elv (g.1 m f p) = elv (g'.1 m f p')).

    Local Notation Eσ := (glue_eqv_subst σ w E).
    Local Notation wσ := (partial_map_subst σ w).

    Lemma ge_t_subst (m : cart_cube) (f : hom m (cube n))
      (p : ds_holds (cof_sieve (nattrans_comp σ φ) xn) f) (p' : ds_holds (cof_sieve φ xn') f)
      : elv ((ge_t wσ Eσ xn b ψ g gb).1 m f p) = elv ((ge_t w E xn' b' ψ g' gb').1 m f p').
    Proof.
      refine (elv_ge_t_val wσ Eσ xn b ψ g gb f p @ _ @ (elv_ge_t_val w E xn' b' ψ g' gb' f p')^).
      destruct Q.
      unshelve refine (elv_glue_eqv_subst_el σ w E _ _ (ds_pull ψ f) _ _ _ _ _ _ _ _ _ _ _ _ _ _
                         m (cat_id m) idpath).
      - apply path_forall; intro l; apply path_forall; intro g0.
        apply path_sigma_hprop. reflexivity.
      - intros m0 f0 h. exact (hb _ _ _ _)^.
      - intros m0 f0 h. exact (elv_transport_El _ _ @ (hg _ _ _ _)^ @ (elv_transport_El _ _)^).
      - intros m0 f0 h. exact (elv_unglue_subst σ w _ _ _ (hg _ _ _ _))^.
    Qed.

    Lemma ge_tube_subst (m : cart_cube) (f1 : hom m (cube (S n)))
      (p : ds_holds (ds_pull (cof_sieve (nattrans_comp σ φ) xn) (cube_wk n)) f1)
      (p' : ds_holds (ds_pull (cof_sieve φ xn') (cube_wk n)) f1)
      : elv ((ge_tube wσ Eσ xn b ψ g gb).1 m f1 p)
        = elv ((ge_tube w E xn' b' ψ g' gb').1 m f1 p').
    Proof.
      refine (ge_tube_val_value U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc wσ Eσ xn
                b ψ g gb f1 p @ _
              @ (ge_tube_val_value U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc w E
                   xn' b' ψ g' gb' f1 p')^).
      destruct Q.
      unshelve refine (elv_glue_eqv_subst_path σ w E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m
                         (line_at_name f1) idpath).
      - apply path_forall; intro l; apply path_forall; intro g0.
        apply path_sigma_hprop. reflexivity.
      - intros m0 f0 h. exact (hb _ _ _ _)^.
      - intros m0 f0 h. exact (elv_transport_El _ _ @ (hg _ _ _ _)^ @ (elv_transport_El _ _)^).
      - intros m0 f0 h. exact (elv_unglue_subst σ w _ _ _ (hg _ _ _ _))^.
    Qed.

  End Ext.

  (** * 5. Weak glueing along the substitution *)

  (** [K]'s composite along [σ] glues inputs over [x] as [K] glues
      inputs with the same values over a line equal to [σ ∘ x]. *)
  Lemma wg_base_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (K : KanStr A)
    {n : nat} {x : GenEl (Γ := Δ) (cube n)} (xn : IsNaturalEl x)
    (b : PFam (psh_ty_mor U El cart_cube σ A) x (ds_top (cube n))) (ψ : DSieve (cube n))
    (g : PFam (glue_ty (partial_map_subst σ w)) x ψ)
    (gb : PAgree (A := psh_ty_mor U El cart_cube σ A)
            (pfam_map (ungl (partial_map_subst σ w)) g) b)
    (t : PFam (glue_ty (partial_map_subst σ w)) x (cof_sieve (nattrans_comp σ φ) xn))
    (ω : Tube (psh_ty_mor U El cart_cube σ A) (wk x) (cof_sieve (nattrans_comp σ φ) xn))
    (e : IsFibrePath (ungl (partial_map_subst σ w)) b t ω)
    (gω : PAgree (A := psh_ty_mor U El cart_cube σ A)
            (tube_const (pfam_map (ungl (partial_map_subst σ w)) g)) ω)
    {x' : GenEl (Γ := Γ) (cube n)} (Q : genel_push σ x = x') (xn' : IsNaturalEl x')
    (b' : PFam A x' (ds_top (cube n))) (g' : PFam (glue_ty w) x' ψ)
    (gb' : PAgree (A := A) (pfam_map (ungl w) g') b')
    (t' : PFam (glue_ty w) x' (cof_sieve φ xn')) (ω' : Tube A (wk x') (cof_sieve φ xn'))
    (e' : IsFibrePath (ungl w) b' t' ω')
    (gω' : PAgree (A := A) (tube_const (pfam_map (ungl w) g')) ω')
    (hb : forall m f p p', elv (b.1 m f p) = elv (b'.1 m f p'))
    (hg : forall m f p p', elv (g.1 m f p) = elv (g'.1 m f p'))
    (hω : forall m f p p', elv (ω.1 m f p) = elv (ω'.1 m f p'))
    (m : cart_cube) (f : hom m (cube n)) (u u' : ds_holds (ds_top (cube n)) f)
    : elv ((wg_base (partial_map_subst σ w) (kan_subst σ A K) xn b ψ g gb t ω e gω).1 m f u)
      = elv ((wg_base w K xn' b' ψ g' gb' t' ω' e' gω').1 m f u').
  Proof.
    destruct Q.
    unfold wg_base. cbn [cap_read pfam_repoint pfam_mono pfam_restrict pr1].
    refine (elv_transport (fun r => cpsh_ob (psh_ty_mor U El cart_cube σ A) (m; r)) _ _ @ _
            @ (elv_transport (fun r => cpsh_ob A (m; r)) _ _)^).
    unfold wg_comp. cbn [kan_comp kan_subst pfam_pull proj1].
    unshelve refine (kan_comp_elv K _ _ (fun _ _ => idpath) idpath idpath _ _ _ _ _ _ _ _ _ m _ _ _).
    1: apply path_dsieve; intros d f1; reflexivity.
    2: intros m0 f0 h h'; exact (hb _ _ _ _).
    intros m0 f0 h h'. cbn [pfam_push wg_tube pfam_mono pr1].
    pose (ωσ := ω : PFam (psh_ty_mor U El cart_cube σ A) (wk x)
                      (ds_pull (cof_sieve (nattrans_comp σ φ) xn) (cube_wk n))).
    pose (ω1 := ω' : PFam A (wk (genel_push σ x)) (ds_pull (cof_sieve φ xn') (cube_wk n))).
    pose (gσ := tube_const (pfam_map (ungl (partial_map_subst σ w)) g)).
    pose (g1 := tube_const (pfam_map (ungl w) g')).
    destruct (fst (ds_holds_or (ds_pull (cof_sieve φ xn') (cube_wk n)) (ds_pull ψ (cube_wk n)) f0)
                h) as [p|p].
    - refine ((ap elv (pagree_join_l (A := psh_ty_mor U El cart_cube σ A) ωσ gσ
                         (pagree_sym (A := psh_ty_mor U El cart_cube σ A) gω) m0 f0 p h'))^
              @ _ @ ap elv (pagree_join_l (A := A) ω1 g1 (pagree_sym (A := A) gω') m0 f0 p h)).
      exact (hω _ _ _ _).
    - refine ((ap elv (pagree_join_r (A := psh_ty_mor U El cart_cube σ A) ωσ gσ
                         (pagree_sym (A := psh_ty_mor U El cart_cube σ A) gω) m0 f0 p h'))^
              @ _ @ ap elv (pagree_join_r (A := A) ω1 g1 (pagree_sym (A := A) gω') m0 f0 p h)).
      exact (elv_unglue_subst σ w _ _ _ (hg _ _ _ _)).
  Qed.

  (** Weak glueing along [σ] glues inputs over [x] as weak glueing glues
      inputs with the same values over a line equal to [σ ∘ x]. *)
  Theorem weak_glue_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (K : KanStr A)
    {n : nat} {x : GenEl (Γ := Δ) (cube n)} (xn : IsNaturalEl x)
    (b : PFam (psh_ty_mor U El cart_cube σ A) x (ds_top (cube n))) (ψ : DSieve (cube n))
    (g : PFam (glue_ty (partial_map_subst σ w)) x ψ)
    (gb : PAgree (A := psh_ty_mor U El cart_cube σ A)
            (pfam_map (ungl (partial_map_subst σ w)) g) b)
    (t : PFam (glue_ty (partial_map_subst σ w)) x (cof_sieve (nattrans_comp σ φ) xn))
    (ω : Tube (psh_ty_mor U El cart_cube σ A) (wk x) (cof_sieve (nattrans_comp σ φ) xn))
    (e : IsFibrePath (ungl (partial_map_subst σ w)) b t ω)
    (gω : PAgree (A := psh_ty_mor U El cart_cube σ A)
            (tube_const (pfam_map (ungl (partial_map_subst σ w)) g)) ω)
    {x' : GenEl (Γ := Γ) (cube n)} (Q : genel_push σ x = x') (xn' : IsNaturalEl x')
    (b' : PFam A x' (ds_top (cube n))) (g' : PFam (glue_ty w) x' ψ)
    (gb' : PAgree (A := A) (pfam_map (ungl w) g') b')
    (t' : PFam (glue_ty w) x' (cof_sieve φ xn')) (ω' : Tube A (wk x') (cof_sieve φ xn'))
    (e' : IsFibrePath (ungl w) b' t' ω')
    (gω' : PAgree (A := A) (tube_const (pfam_map (ungl w) g')) ω')
    (hb : forall m f p p', elv (b.1 m f p) = elv (b'.1 m f p'))
    (hg : forall m f p p', elv (g.1 m f p) = elv (g'.1 m f p'))
    (ht : forall m f p p', elv (t.1 m f p) = elv (t'.1 m f p'))
    (hω : forall m f p p', elv (ω.1 m f p) = elv (ω'.1 m f p'))
    (m : cart_cube) (f : hom m (cube n)) (u u' : ds_holds (ds_top (cube n)) f)
    : elv ((weak_glue (partial_map_subst σ w) (kan_subst σ A K) xn b ψ g gb t ω e gω).1 m f u)
      = elv ((weak_glue w K xn' b' ψ g' gb' t' ω' e' gω').1 m f u').
  Proof.
    destruct Q.
    pose (G := weak_glue (partial_map_subst σ w) (kan_subst σ A K) xn b ψ g gb t ω e gω).
    pose (G' := weak_glue w K xn' b' ψ g' gb' t' ω' e' gω').
    refine (_ @ elv_transport (fun B : Ty Δ => cpsh_ob B (m; x m f)) (glue_ty_subst σ w)
                                (G'.1 m f u')).
    apply ap. apply (glue_ext (partial_map_subst σ w) (m; x m f)).
    - (* [unglue]: the composites in [A] *)
      refine (_ @ (unglue_glue_ty_subst σ w (m; x m f) (G'.1 m f u'))^).
      refine (unglue_glue U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                (partial_map_subst σ w) (m; x m f) _ _ _ @ _
              @ (unglue_glue U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                   w (elements_on_nattrans σ (m; x m f)) _ _ _)^).
      apply elv_inj.
      exact (wg_base_subst σ w K xn b ψ g gb t ω e gω idpath xn' b' g' gb' t' ω' e' gω' hb hg hω
               m f idpath idpath).
    - (* where [φ] holds: [t] and [t'] *)
      intros [L δ] g0 pa. apply elv_inj.
      refine (_ @ (elv_cpsh_mor_transport U El (glue_ty_subst σ w) g0 (G'.1 m f u'))^).
      refine (elv_pfam_mor U El _ xn G f u g0 idpath @ _
              @ (elv_pfam_mor U El (glue_ty w) xn' G' f u' _ idpath)^).
      pose (pt := transport (fun r => cof_at (nattrans_comp σ φ) (L; r) = true)
                    (g0.2^ @ xn m L g0.1 f) pa).
      exact ((ap elv (weak_glue_t (partial_map_subst σ w) (kan_subst σ A K) xn b ψ g gb t ω e gω
                        L _ pt idpath))^
             @ ht _ _ pt pt
             @ ap elv (weak_glue_t w K xn' b' ψ g' gb' t' ω' e' gω' L _ pt idpath)).
  Qed.

  (** With the extension of [GlueEquivFam], as [GlueIcom.ic_wg] glues. *)
  Corollary weak_glue_ge_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    {n : nat} {x : GenEl (Γ := Δ) (cube n)} (xn : IsNaturalEl x)
    (b : PFam (psh_ty_mor U El cart_cube σ A) x (ds_top (cube n))) (ψ : DSieve (cube n))
    (g : PFam (glue_ty (partial_map_subst σ w)) x ψ)
    (gb : PAgree (A := psh_ty_mor U El cart_cube σ A)
            (pfam_map (ungl (partial_map_subst σ w)) g) b)
    {x' : GenEl (Γ := Γ) (cube n)} (Q : genel_push σ x = x') (xn' : IsNaturalEl x')
    (b' : PFam A x' (ds_top (cube n))) (g' : PFam (glue_ty w) x' ψ)
    (gb' : PAgree (A := A) (pfam_map (ungl w) g') b')
    (hb : forall m f p p', elv (b.1 m f p) = elv (b'.1 m f p'))
    (hg : forall m f p p', elv (g.1 m f p) = elv (g'.1 m f p'))
    (m : cart_cube) (f : hom m (cube n)) (u u' : ds_holds (ds_top (cube n)) f)
    : elv ((weak_glue (partial_map_subst σ w) (kan_subst σ A K) xn b ψ g gb
              (ge_t (partial_map_subst σ w) (glue_eqv_subst σ w E) xn b ψ g gb)
              (ge_tube (partial_map_subst σ w) (glue_eqv_subst σ w E) xn b ψ g gb)
              (ge_fibre_path (partial_map_subst σ w) (glue_eqv_subst σ w E) xn b ψ g gb)
              (ge_tube_g (partial_map_subst σ w) (glue_eqv_subst σ w E) xn b ψ g gb)).1 m f u)
      = elv ((weak_glue w K xn' b' ψ g' gb' (ge_t w E xn' b' ψ g' gb') (ge_tube w E xn' b' ψ g' gb')
                (ge_fibre_path w E xn' b' ψ g' gb') (ge_tube_g w E xn' b' ψ g' gb')).1 m f u').
  Proof.
    exact (weak_glue_subst σ w K xn b ψ g gb _ _ _ _ Q xn' b' g' gb' _ _ _ _ hb hg
             (ge_t_subst σ w E xn b ψ g gb Q xn' b' g' gb' hb hg)
             (ge_tube_subst σ w E xn b ψ g gb Q xn' b' g' gb' hb hg) m f u u').
  Qed.

End GlueWeakSubst.

Arguments elv_eqv_path_line {_ U El Θ X Y w} E {n x x'} Q xn xn' ψ b a ω e b' a' ω' e' pb pa pω
  m f u.
Arguments elv_pfam_mor {_ U El Θ} C {n x} xn {S} G {m} f u {L δ} g0 u'.
Arguments elv_cpsh_mor_transport {_ U El Θ B1 B2} e {a a'} g0 y.
Arguments elv_glue_eqv_subst_path {_ U El cofc El_cofc Γ Δ} σ {φ T A} w E {n} x xn ψ b a ω e x'
  Q xn' b' a' ω' e' pb pa pω m f u.
Arguments elv_unglue_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w a u u' q.
Arguments ge_t_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w E {n x} xn b ψ g gb {x'} Q xn' b' g' gb' hb hg m f p p'.
Arguments ge_tube_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w E {n x} xn b ψ g gb {x'} Q xn' b' g' gb' hb hg m f1 p p'.
Arguments wg_base_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w K {n x} xn b ψ g gb t ω e gω {x'} Q xn' b' g' gb' t' ω' e' gω' hb hg hω m f u u'.
Arguments weak_glue_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w K {n x} xn b ψ g gb t ω e gω {x'} Q xn' b' g' gb' t' ω' e' gω' hb hg ht hω m f u u'.
Arguments weak_glue_ge_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w K E {n x} xn b ψ g gb {x'} Q xn' b' g' gb' hb hg m f u u'.
