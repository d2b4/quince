(** The equivalence structure of a Glue type applied over the sieve
    where [φ] holds, for a fibre path of [unglue] that need not be
    constant. At a natural generalised element [x] of [Γ], given an
    element [b] of [A], a family [g] of Glue elements on [ψ] and a path
    [ω] on [ψ] from [unglue g] to [b], at each map [f] along which [φ]
    holds the structure is given, over the lift of [x] along [f], [b],
    [g] read in [T] ([GlueEquivSieve.ge_b], [ge_a]) and [ω] read along
    [f] ([tube_lift]); it extends them to an element [ue_el] of [T] and
    a path [ue_path] from its image to [b]. Its outputs at [g0 f] are its
    outputs at [f] along [g0]. [GlueEquivSieve] is the case where [ω] is
    constant.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical
    type theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1,
    section 7.2, proof of Theorem 9, page 16 ("Since Γ, φ ⊢ f : T → A is
    an equivalence and Γ, φ, ψ ⊢ b : T, Γ, φ, ψ ⊢ α : Path A u (f b) we
    get, using Lemma 7, Γ, φ ⊢ t : T [ψ ↦ b], Γ, φ ⊢ β : Path A u (f t)
    [ψ ↦ α]").

    Contents:
    1. The fibre path over the lift
    2. The structure's outputs

    Layer: TypeTheory.
    Dependencies: GlueEquivSieve, GlueEquivLift, GlueEquivCongr,
    GlueEquivStr, GlueInMor, GlueUnglueNat, GlueFamPartial,
    PresheafGlueAction, PresheafGlueFibre, PresheafPartialMap,
    PresheafCofType, KanFill, KanPiApp, KanStructure, KanFamily,
    CubeCofibration, CubeSieve, CartesianCube, PresheafPiData,
    PresheafCwF, PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, RelativeKleisli, Yoneda;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanFill KanPiApp
  PresheafCofType PresheafPartialMap PresheafGlueFibre PresheafGlueAction GlueUnglueNat
  GlueFamPartial GlueEquivStr GlueInMor GlueEquivCongr GlueEquivLift GlueEquivSieve.

Section UnglueEquivSieve.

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

  (** * 1. The fibre path over the lift *)

  (** [f ∘ wk = wk ∘ f↑], as maps into [[n]] from a point of [[m + 1]]. *)
  Lemma lift_wk_path {n : nat} {m l : cart_cube} (f : hom m (cube n))
    (g : hom l (cube (S (rkl_ob m))))
    : cat_comp (cat_comp g (cube_lift f)) (cube_wk n) = cat_comp (cat_comp g (cube_wk _)) f.
  Proof. exact ((assoc g _ _)^ @ ap (cat_comp g) (cube_lift_wk f) @ assoc g _ _). Qed.

  (** [φ] holds along [f↑] at [x ∘ wk] where it holds along [f] at [x]. *)
  Definition cof_lift_wk {Γ : Psh} (φ : NatTrans Γ cof_psh) {n : nat}
    {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x) {m : cart_cube} (f : hom m (cube n))
    (p : ds_holds (cof_sieve φ xn) f)
    : ds_holds (cof_sieve φ (isnaturalel_restrict (cube_wk n) xn)) (cube_lift f).
  Proof.
    exact (transport (fun h => ds_holds (cof_sieve φ xn) h) (cube_lift_wk f)^
             (ds_closed (cof_sieve φ xn) (cube_wk _) f p)).
  Qed.

  Section Problem.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {n : nat} {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
      (ω : Tube A (wk x) ψ) (e : IsFibrePath (ungl w) b g ω).

    (** [ω] read along [f↑], over the lift of [x ∘ wk]. *)
    Definition tube_lift {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      : Tube (psh_ty_mor U El cart_cube (incl Γ φ) A) (wk (cof_lift φ xn f p)) (ds_pull ψ f)
      := pfam_mono (S := ds_pull (ds_pull ψ f) (cube_wk _))
           (fun l g0 (h : ds_holds (ds_pull (ds_pull ψ f) (cube_wk _)) g0)
              => transport (fun k => ds_holds ψ k) (lift_wk_path f g0)^ h
                 : ds_holds (ds_pull (ds_pull ψ (cube_wk n)) (cube_lift f)) g0)
           (pfam_repoint
              (x := cof_lift φ (isnaturalel_restrict (cube_wk n) xn) (cube_lift f)
                      (cof_lift_wk φ xn f p))
              (x' := wk (cof_lift φ xn f p))
              (fun l g0 => path_sigma' _ (ap (x l) (lift_wk_path f g0)) (path_ishprop _ _))
              (pfam_lift U El cofc El_cofc φ (isnaturalel_restrict (cube_wk n) xn) ω
                 (cube_lift f) (cof_lift_wk φ xn f p))).

    Example tube_lift_value {m : cart_cube} (f : hom m (cube n))
      (p : ds_holds (cof_sieve φ xn) f) (l : cart_cube) (f1 : hom l (cube (S (rkl_ob m))))
      (h : ds_holds (ds_pull (ds_pull ψ f) (cube_wk _)) f1)
      : (tube_lift f p).1 l f1 h
        = transport (fun z => El (cpsh_ob (psh_ty_mor U El cart_cube (incl Γ φ) A) (l; z)))
            (path_sigma' _ (ap (x l) (lift_wk_path f f1)) (path_ishprop _ _))
            (ω.1 l (cat_comp f1 (cube_lift f))
               (transport (fun k => ds_holds ψ k) (lift_wk_path f f1)^ h))
      := idpath.

    Lemma elv_tube_lift {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      (l : cart_cube) (f1 : hom l (cube (S (rkl_ob m))))
      (h : ds_holds (ds_pull (ds_pull ψ f) (cube_wk _)) f1)
      (h' : ds_holds (ds_pull ψ (cube_wk n)) (cat_comp f1 (cube_lift f)))
      : elv ((tube_lift f p).1 l f1 h) = elv (ω.1 l (cat_comp f1 (cube_lift f)) h').
    Proof.
      refine (elv_transport (fun z => cpsh_ob (psh_ty_mor U El cart_cube (incl Γ φ) A) (l; z))
                _ _ @ _).
      exact (ap elv (ap (ω.1 l (cat_comp f1 (cube_lift f))) (path_ishprop _ _))).
    Qed.

    (** The lifted inputs form a fibre path of [w]. *)
    Lemma ue_fibre {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      : IsFibrePath (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A))
          (ge_b U El cofc El_cofc xn b f p) (ge_a w xn ψ g f p) (tube_lift f p).
    Proof.
      split; intros l f1 h hc; apply elv_inj;
        refine (elv_tube_lift f p l f1 h
                  (transport (fun k => ds_holds ψ k) (lift_wk_path f f1)^ h) @ _).
      - refine (ap elv (fst e l (cat_comp f1 (cube_lift f)) _ hc) @ _).
        refine (elv_pfam (pfam_map (ungl w) g) (lift_wk_path f f1) _ h @ _).
        exact (unglue_at_true w _ _ idpath _ _).
      - refine (ap elv (snd e l (cat_comp f1 (cube_lift f)) _ hc) @ _).
        exact (elv_pfam b (lift_wk_path f f1) _ _).
    Qed.

    (** * 2. The structure's outputs *)

    Definition ue_el {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      : PFam T (cof_lift φ xn f p) (ds_top m)
      := eqv_el E (cof_lift φ xn f p) (isnaturalel_cof_lift U El cofc El_cofc φ xn f p)
           (ds_pull ψ f) (ge_b U El cofc El_cofc xn b f p) (ge_a w xn ψ g f p) (tube_lift f p)
           (ue_fibre f p).

    (** Where [ψ] holds along [f], the element is [g]'s, read in [T]. *)
    Example ue_el_g {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      (l : cart_cube) (g0 : hom l m) (h : ds_holds (ds_pull ψ f) g0)
      : (ge_a w xn ψ g f p).1 l g0 h = (ue_el f p).1 l g0 idpath
      := eqv_el_agree E _ _ _ _ _ _ _ l g0 h idpath.

    Definition ue_path {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      : Tube (psh_ty_mor U El cart_cube (incl Γ φ) A) (wk (cof_lift φ xn f p)) (ds_top m)
      := eqv_path E (cof_lift φ xn f p) (isnaturalel_cof_lift U El cofc El_cofc φ xn f p)
           (ds_pull ψ f) (ge_b U El cofc El_cofc xn b f p) (ge_a w xn ψ g f p) (tube_lift f p)
           (ue_fibre f p).

    (** Where [ψ] holds along [f], the path is [ω] read along [f]. *)
    Example ue_path_ω {m : cart_cube} (f : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) f)
      (l : cart_cube) (f1 : hom l (cube (S (rkl_ob m))))
      (h : ds_holds (ds_pull (ds_pull ψ f) (cube_wk _)) f1)
      : (tube_lift f p).1 l f1 h = (ue_path f p).1 l f1 idpath
      := eqv_path_agree E _ _ _ _ _ _ _ l f1 h idpath.

    (** [ω] read along [f'] at [f2] is [ω] read along [f] at [f2 ∘ g0↑], for [f' = g0 f]. *)
    Lemma tube_lift_shift {m k : cart_cube} (g0 : hom k m) (f : hom m (cube n))
      (p : ds_holds (cof_sieve φ xn) f) (f' : hom k (cube n))
      (p' : ds_holds (cof_sieve φ xn) f') (q : cat_comp g0 f = f') (l : cart_cube)
      (f2 : hom l (cube (S (rkl_ob k)))) h h'
      : elv ((tube_lift f' p').1 l f2 h')
        = elv ((tube_lift f p).1 l (cat_comp f2 (cube_lift g0)) h).
    Proof.
      refine (elv_tube_lift f' p' l f2 h'
                (transport (fun k0 => ds_holds ψ k0) (lift_wk_path f' f2)^ h') @ _
              @ (elv_tube_lift f p l _ h
                   (transport (fun k0 => ds_holds ψ k0) (lift_wk_path f _)^ h))^).
      exact (elv_pfam (ω : PFam A (wk x) (ds_pull ψ (cube_wk n)))
               (ap (fun z => cat_comp f2 (cube_lift z)) q^ @ ap (cat_comp f2) (cube_lift_comp g0 f)
                @ assoc f2 _ _) _ _).
    Qed.

    (** Its outputs at [f' = g0 f] are those at [f] along [g0]. *)
    Lemma ue_el_shift {m k : cart_cube} (g0 : hom k m) (f : hom m (cube n))
      (p : ds_holds (cof_sieve φ xn) f) (f' : hom k (cube n))
      (p' : ds_holds (cof_sieve φ xn) f') (q : cat_comp g0 f = f') (l : cart_cube)
      (g1 : hom l k)
      : elv ((ue_el f' p').1 l g1 idpath) = elv ((ue_el f p).1 l (cat_comp g1 g0) idpath).
    Proof.
      pose (Q := fun (l0 : cart_cube) (g2 : hom l0 k)
                   => ap (cat_comp g2) q^ @ assoc g2 g0 f
                 : cat_comp g2 f' = cat_comp (cat_comp g2 g0) f).
      refine (eqv_el_shift E g0 (isnaturalel_cof_lift U El cofc El_cofc φ xn f p)
                (ge_b U El cofc El_cofc xn b f p) (ge_a w xn ψ g f p) (tube_lift f p)
                (ue_fibre f p) (isnaturalel_cof_lift U El cofc El_cofc φ xn f' p') _ _
                (ge_b U El cofc El_cofc xn b f' p') (ge_a w xn ψ g f' p') (tube_lift f' p')
                (ue_fibre f' p') _ _ _ l g1 idpath idpath).
      - intros l0 g2. exact (path_sigma' _ (ap (x l0) (Q l0 g2)) (path_ishprop _ _)).
      - apply path_dsieve. intros l0 g2. exact (ap (ds_mem ψ) (Q l0 g2)).
      - intros l0 g2 h0 h0'. exact (elv_pfam b (Q l0 g2) _ _).
      - intros l0 g2 h0 h0'.
        refine (elv_transport_El _ _ @ _ @ (elv_transport_El _ _)^).
        exact (elv_pfam g (Q l0 g2) _ _).
      - intros l0 f3 h0 h0'. exact (tube_lift_shift g0 f p f' p' q l0 f3 h0 h0').
    Qed.

    (** Its paths at [f' = g0 f] are those at [f] along [g0]. *)
    Lemma ue_path_shift {m k : cart_cube} (g0 : hom k m) (f : hom m (cube n))
      (p : ds_holds (cof_sieve φ xn) f) (f' : hom k (cube n))
      (p' : ds_holds (cof_sieve φ xn) f') (q : cat_comp g0 f = f') (l : cart_cube)
      (f2 : hom l (cube (S (rkl_ob k))))
      : elv ((ue_path f' p').1 l f2 idpath)
        = elv ((ue_path f p).1 l (cat_comp f2 (cube_lift g0)) idpath).
    Proof.
      pose (Q := fun (l0 : cart_cube) (g2 : hom l0 k)
                   => ap (cat_comp g2) q^ @ assoc g2 g0 f
                 : cat_comp g2 f' = cat_comp (cat_comp g2 g0) f).
      refine (eqv_path_shift E g0 (isnaturalel_cof_lift U El cofc El_cofc φ xn f p)
                (ge_b U El cofc El_cofc xn b f p) (ge_a w xn ψ g f p) (tube_lift f p)
                (ue_fibre f p) (isnaturalel_cof_lift U El cofc El_cofc φ xn f' p') _ _
                (ge_b U El cofc El_cofc xn b f' p') (ge_a w xn ψ g f' p') (tube_lift f' p')
                (ue_fibre f' p') _ _ _ l f2 idpath idpath).
      - intros l0 g2. exact (path_sigma' _ (ap (x l0) (Q l0 g2)) (path_ishprop _ _)).
      - apply path_dsieve. intros l0 g2. exact (ap (ds_mem ψ) (Q l0 g2)).
      - intros l0 g2 h0 h0'. exact (elv_pfam b (Q l0 g2) _ _).
      - intros l0 g2 h0 h0'.
        refine (elv_transport_El _ _ @ _ @ (elv_transport_El _ _)^).
        exact (elv_pfam g (Q l0 g2) _ _).
      - intros l0 f3 h0 h0'. exact (tube_lift_shift g0 f p f' p' q l0 f3 h0 h0').
    Qed.

  End Problem.

End UnglueEquivSieve.

Arguments lift_wk_path {_ n m l} f g.
Arguments tube_lift {_} U El cofc El_cofc {Γ φ A n x} xn ψ ω {m} f p.
Arguments elv_tube_lift {_} U El cofc El_cofc {Γ φ A n x} xn ψ ω {m} f p l f1 h h'.
Arguments tube_lift_shift {_} U El cofc El_cofc {Γ φ A n x} xn ψ ω {m k} g0 f p f' p' q l f2
  h h'.
Arguments ue_fibre {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w
  {n x} xn b ψ g ω e {m} f p.
Arguments ue_el {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E
  {n x} xn b ψ g ω e {m} f p.
Arguments ue_path {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E
  {n x} xn b ψ g ω e {m} f p.
Arguments ue_el_shift {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E
  {n x} xn b ψ g ω e {m k} g0 f p f' p' q l g1.
Arguments ue_path_shift {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w
  E {n x} xn b ψ g ω e {m k} g0 f p f' p' q l f2.
