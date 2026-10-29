(** The equivalence structure of a Glue type applied over the sieve
    where [φ] holds. At a natural generalised element [x] of [Γ], given
    an element [b] of [A] and a family [g] of Glue elements on [ψ] whose
    [unglue] is [b], at each map [f] along which [φ] holds the structure
    is given, over the lift of [x] along [f], [b], [g] read in [T], and
    the constant path at [unglue g]; it extends them to an element
    [ge_el] of [T] and a path [ge_path] from its image to [b]. Its
    outputs at [g0 f] are its outputs at [f] along [g0], by its
    uniformity.

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.11, page 449 ([c := contr_extend_partial
    (f_eq(b'))[β ↦ glue_to_fiber(u⟨s'/z⟩), s = s' ↦ glue_to_fiber(v)]],
    an element of [HFiber(f⟨s'/z⟩, b')] under [α⟨s'/z⟩]); Cohen,
    Coquand, Huber and Mörtberg, "Cubical type theory", TYPES 2015
    (LIPIcs 69, 2018), arXiv 1611.02108v1, section 8.2, Definition 16,
    pages 20-21.

    Contents:
    1. The inputs over the lift
    2. The structure's outputs

    Layer: TypeTheory.
    Dependencies: GlueEquivLift, GlueEquivCongr, GlueEquivStr, GlueInMor, GlueUnglueNat,
    GlueFamPartial, PresheafGlueAction, PresheafGlueFibre,
    PresheafPartialMap, PresheafCofType, KanPiApp, KanStructure,
    KanFamily, CubeCofibration, CubeSieve, CartesianCube, PresheafPiData,
    PresheafCwF, PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, RelativeKleisli, Yoneda;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanPiApp
  PresheafCofType PresheafPartialMap PresheafGlueFibre PresheafGlueAction GlueUnglueNat
  GlueFamPartial GlueEquivStr GlueInMor GlueEquivCongr GlueEquivLift.

Section GlueEquivSieve.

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
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation ungl := (unglue_map (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).
  Local Notation glue_fibre_true := (glue_fibre_true U El cofc El_cofc pshpic El_pshpic sigc idc).
  Local Notation cof_lift := (cof_lift U El cofc El_cofc).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  #[local] Instance ishprop_El_cofc_sieve (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  Section Problem.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {n : nat} {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
      (gb : PAgree (A := A) (pfam_map (ungl w) g) b).

    (** * 1. The inputs over the lift *)

    Definition ge_b {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      : PFam (psh_ty_mor U El cart_cube (incl Γ φ) A) (cof_lift φ xn f p) (ds_top m)
      := pfam_mono (S := ds_top m) (S' := ds_pull (ds_top (cube n)) f)
           (fun _ _ _ => idpath) (pfam_lift U El cofc El_cofc φ xn b f p).

    Example ge_b_value {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      (l : cart_cube) (g0 : hom l m) (u : ds_holds (ds_top m) g0)
      : (ge_b f p).1 l g0 u = b.1 l (cat_comp g0 f) idpath
      := idpath.

    Definition ge_a {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      : PFam T (cof_lift φ xn f p) (ds_pull ψ f)
      := pfam_glue_lift w xn g f p.

    Example ge_a_value {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      (l : cart_cube) (g0 : hom l m) (h : ds_holds (ds_pull ψ f) g0)
      : elv ((ge_a f p).1 l g0 h) = elv (g.1 l (cat_comp g0 f) h)
      := elv_transport_El _ _.

    Definition ge_path0 {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      : Tube (psh_ty_mor U El cart_cube (incl Γ φ) A) (wk (cof_lift φ xn f p)) (ds_pull ψ f)
      := tube_const (pfam_lift U El cofc El_cofc φ xn (pfam_map (ungl w) g) f p).

    Example ge_path0_value {m : cart_cube} (f : hom m (cube n))
      (p : ds_holds (cof_sieve φ xn) f) (l : cart_cube) (f1 : hom l (cube (S (rkl_ob m))))
      (h : ds_holds (ds_pull (ds_pull ψ f) (cube_wk _)) f1)
      : (ge_path0 f p).1 l f1 h
        = (ungl w).1 (l; x l (cat_comp (cat_comp f1 (cube_wk _)) f))
            (g.1 l (cat_comp (cat_comp f1 (cube_wk _)) f) h)
      := idpath.

    Lemma ge_fibre {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      : IsFibrePath (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)) (ge_b f p) (ge_a f p) (ge_path0 f p).
    Proof.
      split.
      - intros l f1 h _. apply elv_inj.
        exact (unglue_at_true w _ _ idpath _ _).
      - intros l f1 h _. exact (gb l _ h idpath).
    Qed.

    (** * 2. The structure's outputs *)

    Definition ge_el {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      : PFam T (cof_lift φ xn f p) (ds_top m)
      := eqv_el E (cof_lift φ xn f p) (isnaturalel_cof_lift U El cofc El_cofc φ xn f p)
           (ds_pull ψ f) (ge_b f p) (ge_a f p) (ge_path0 f p) (ge_fibre f p).

    (** Where [ψ] holds along [f], the element is [g]'s, read in [T]. *)
    Example ge_el_g {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      (l : cart_cube) (g0 : hom l m) (h : ds_holds (ds_pull ψ f) g0)
      : (ge_a f p).1 l g0 h = (ge_el f p).1 l g0 idpath
      := eqv_el_agree E _ _ _ _ _ _ _ l g0 h idpath.

    Definition ge_path {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      : Tube (psh_ty_mor U El cart_cube (incl Γ φ) A) (wk (cof_lift φ xn f p)) (ds_top m)
      := eqv_path E (cof_lift φ xn f p) (isnaturalel_cof_lift U El cofc El_cofc φ xn f p)
           (ds_pull ψ f) (ge_b f p) (ge_a f p) (ge_path0 f p) (ge_fibre f p).

    (** Where [ψ] holds along [f], the path is constant at [unglue g]. *)
    Example ge_path_g {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      (l : cart_cube) (f1 : hom l (cube (S (rkl_ob m))))
      (h : ds_holds (ds_pull (ds_pull ψ f) (cube_wk _)) f1)
      : (ge_path0 f p).1 l f1 h = (ge_path f p).1 l f1 idpath
      := eqv_path_agree E _ _ _ _ _ _ _ l f1 h idpath.

    (** Its outputs at [f' = g0 f] are those at [f] along [g0]. *)
    Lemma ge_el_shift {m k : cart_cube} (g0 : hom k m) (f : hom m (cube n))
      (p : ds_holds (cof_sieve φ xn) f) (f' : hom k (cube n))
      (p' : ds_holds (cof_sieve φ xn) f') (q : cat_comp g0 f = f') (l : cart_cube)
      (g1 : hom l k)
      : elv ((ge_el f' p').1 l g1 idpath) = elv ((ge_el f p).1 l (cat_comp g1 g0) idpath).
    Proof.
      pose (Q := fun (l0 : cart_cube) (g2 : hom l0 k)
                   => ap (cat_comp g2) q^ @ assoc g2 g0 f
                 : cat_comp g2 f' = cat_comp (cat_comp g2 g0) f).
      refine (eqv_el_shift E g0 (isnaturalel_cof_lift U El cofc El_cofc φ xn f p) (ge_b f p)
                (ge_a f p) (ge_path0 f p) (ge_fibre f p)
                (isnaturalel_cof_lift U El cofc El_cofc φ xn f' p') _ _ (ge_b f' p') (ge_a f' p')
                (ge_path0 f' p') (ge_fibre f' p') _ _ _ l g1 idpath idpath).
      - intros l0 g2. exact (path_sigma' _ (ap (x l0) (Q l0 g2)) (path_ishprop _ _)).
      - apply path_dsieve. intros l0 g2. exact (ap (ds_mem ψ) (Q l0 g2)).
      - intros l0 g2 h0 h0'. exact (elv_pfam b (Q l0 g2) _ _).
      - intros l0 g2 h0 h0'.
        refine (elv_transport_El _ _ @ _ @ (elv_transport_El _ _)^).
        exact (elv_pfam g (Q l0 g2) _ _).
      - intros l0 f2 h0 h0'.
        exact (elv_pfam (pfam_map (ungl w) g)
                 (ap (cat_comp _) q^ @ assoc _ g0 f
                  @ ap (fun z => cat_comp z f)
                      ((assoc f2 _ _)^ @ ap (cat_comp f2) (cube_lift_wk g0)^ @ assoc f2 _ _)) _ _).
    Qed.

    (** Its paths at [f' = g0 f] are those at [f] along [g0]. *)
    Lemma ge_path_shift {m k : cart_cube} (g0 : hom k m) (f : hom m (cube n))
      (p : ds_holds (cof_sieve φ xn) f) (f' : hom k (cube n))
      (p' : ds_holds (cof_sieve φ xn) f') (q : cat_comp g0 f = f') (l : cart_cube)
      (f2 : hom l (cube (S (rkl_ob k))))
      : elv ((ge_path f' p').1 l f2 idpath)
        = elv ((ge_path f p).1 l (cat_comp f2 (cube_lift g0)) idpath).
    Proof.
      pose (Q := fun (l0 : cart_cube) (g2 : hom l0 k)
                   => ap (cat_comp g2) q^ @ assoc g2 g0 f
                 : cat_comp g2 f' = cat_comp (cat_comp g2 g0) f).
      refine (eqv_path_shift E g0 (isnaturalel_cof_lift U El cofc El_cofc φ xn f p) (ge_b f p)
                (ge_a f p) (ge_path0 f p) (ge_fibre f p)
                (isnaturalel_cof_lift U El cofc El_cofc φ xn f' p') _ _ (ge_b f' p') (ge_a f' p')
                (ge_path0 f' p') (ge_fibre f' p') _ _ _ l f2 idpath idpath).
      - intros l0 g2. exact (path_sigma' _ (ap (x l0) (Q l0 g2)) (path_ishprop _ _)).
      - apply path_dsieve. intros l0 g2. exact (ap (ds_mem ψ) (Q l0 g2)).
      - intros l0 g2 h0 h0'. exact (elv_pfam b (Q l0 g2) _ _).
      - intros l0 g2 h0 h0'.
        refine (elv_transport_El _ _ @ _ @ (elv_transport_El _ _)^).
        exact (elv_pfam g (Q l0 g2) _ _).
      - intros l0 f3 h0 h0'.
        exact (elv_pfam (pfam_map (ungl w) g)
                 (ap (cat_comp _) q^ @ assoc _ g0 f
                  @ ap (fun z => cat_comp z f)
                      ((assoc f3 _ _)^ @ ap (cat_comp f3) (cube_lift_wk g0)^ @ assoc f3 _ _)) _ _).
    Qed.

  End Problem.

End GlueEquivSieve.

Arguments ge_b {_} U El cofc El_cofc {Γ φ A n x} xn b {m} f p.
Arguments ge_a {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w {n x} xn ψ g {m} f p.
Arguments ge_path0 {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w {n x} xn ψ g {m} f p.
Arguments ge_fibre {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w {n x} xn b ψ g gb {m} f p.
Arguments ge_el {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g gb {m} f p.
Arguments ge_path {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g gb {m} f p.
Arguments ge_el_shift {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g gb {m k} g0 f p f' p' q l
  g1.
Arguments ge_path_shift {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g gb {m k} g0 f p f' p' q
  l f2.
