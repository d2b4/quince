(** The laws of the equivalence structure of a Glue type applied over
    the sieve where [φ] holds, for a fibre path [ω] of [unglue] on [ψ]
    that need not be constant. The family [ue_t] of Glue elements is [g]
    where both are defined; the tube [ue_tube] runs from [unglue ue_t]
    at [z = 0] to [b] at [z = 1], and is [ω] on [ψ]. Both are uniform:
    inputs at [x h] whose values are those of inputs at [x] at the
    composed maps give outputs with the values of [x]'s at the composed
    maps. [GlueEquivLaws] is the case where [ω] is constant.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical
    type theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1,
    section 7.2, proof of Theorem 9, page 16 ("Γ, φ ⊢ t : T [ψ ↦ b],
    Γ, φ ⊢ β : Path A u (f t) [ψ ↦ α]"): [ue_t_g] is [t]'s side [ψ ↦ b],
    [ue_tube_ω] is [β]'s side [ψ ↦ α], and [ue_fibre_path] gives [β]'s
    ends. Paths here run from [unglue] at [0] to [b] at [1], the reverse
    of the source's.

    Contents:
    1. Agreement with g and with ω
    2. The fibre path
    3. Uniformity

    Layer: TypeTheory.
    Dependencies: UnglueEquivFam, UnglueEquivSieve, KanAdjustFill,
    GlueEquivFam, GlueEquivSieve, GlueEquivLift, GlueEquivCongr,
    GlueEquivStr, GlueInMor, GlueUnglueNat, PresheafGlueAction,
    PresheafGlueFibre, PresheafPartialMap, PresheafCofType, KanPiApp,
    KanStructure, KanFamily, CubeCofibration, CubeSieve, CartesianCube,
    PresheafPiData, PresheafCwF, PresheafTypes, CwF; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements,
    Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanPiApp
  PresheafCofType PresheafPartialMap PresheafGlueFibre PresheafGlueAction GlueUnglueNat
  GlueInMor GlueEquivStr GlueEquivCongr GlueEquivLift GlueEquivSieve
  GlueEquivFam KanAdjustFill UnglueEquivSieve UnglueEquivFam.

Section UnglueEquivLaws.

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

  #[local] Instance ishprop_El_cofc_ulaws (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  Section Problem.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {n : nat} {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
      (ω : Tube A (wk x) ψ) (e : IsFibrePath (ungl w) b g ω).

    Local Notation yn f p := (isnaturalel_cof_lift U El cofc El_cofc φ xn f p).
    Local Notation ge_b f p := (ge_b U El cofc El_cofc xn b f p).
    Local Notation ge_a := (ge_a w xn ψ g).
    Local Notation tube_lift := (tube_lift U El cofc El_cofc xn ψ ω).
    Local Notation ue_fibre := (ue_fibre w xn b ψ g ω e).
    Local Notation ue_el := (ue_el w E xn b ψ g ω e).
    Local Notation ue_path := (ue_path w E xn b ψ g ω e).
    Local Notation ue_t := (ue_t w E xn b ψ g ω e).
    Local Notation ue_tube := (ue_tube w E xn b ψ g ω e).

    (** * 1. Agreement with g and with ω *)

    Lemma ue_t_g : PAgree (A := glue_ty w) g ue_t.
    Proof.
      intros m f h p. apply elv_inj.
      pose (ha := transport (fun z => ds_holds ψ z) (id_left f)^ h
                  : ds_holds (ds_pull ψ f) (cat_id m)).
      refine (_ @ (elv_ue_t_val w E xn b ψ g ω e f p)^).
      refine (elv_pfam g (id_left f)^ h ha @ (elv_transport_El _ _)^ @ _).
      exact (ap elv (eqv_el_agree E (cof_lift φ xn f p) (yn f p) (ds_pull ψ f) (ge_b f p)
                       (ge_a f p) (tube_lift f p) (ue_fibre f p) m (cat_id m) ha idpath)).
    Qed.

    Lemma ue_tube_ω : PAgree (A := A) ω ue_tube.
    Proof.
      intros m f1 h p. apply elv_inj.
      pose (F := cat_comp f1 (cube_wk n)).
      pose (hω := transport (fun z => ds_holds ψ z) (line_at_name_wk f1)^ h
                  : ds_holds (ds_pull (ds_pull ψ F) (cube_wk _)) (line_at_name f1)).
      refine (_ @ (elv_transport (fun r => cpsh_ob A (m; r)) _ _)^).
      refine (_ @ ap elv (eqv_path_agree E (cof_lift φ xn F p) (yn F p) (ds_pull ψ F) (ge_b F p)
                            (ge_a F p) (tube_lift F p) (ue_fibre F p) m (line_at_name f1) hω
                            idpath)).
      refine (_ @ (elv_tube_lift U El cofc El_cofc xn ψ ω F p m (line_at_name f1) hω
                     (transport (fun k => ds_holds ψ k) (lift_wk_path F (line_at_name f1))^ hω))^).
      exact (elv_pfam (ω : PFam A (wk x) (ds_pull ψ (cube_wk n))) (line_at_name_lift f1)^ _ _).
    Qed.

    (** * 2. The fibre path *)

    Lemma ue_fibre_path : IsFibrePath (ungl w) b ue_t ue_tube.
    Proof.
      pose (fib := fun (m : cart_cube) (F : hom m (cube n)) (p : ds_holds (cof_sieve φ xn) F)
                   => eqv_path_fibre E (cof_lift φ xn F p) (yn F p) (ds_pull ψ F) (ge_b F p)
                        (ge_a F p) (tube_lift F p) (ue_fibre F p)).
      split.
      - intros m f1 p hz. apply elv_inj.
        pose (F := cat_comp f1 (cube_wk n)).
        refine (elv_transport (fun r => cpsh_ob A (m; r)) _ _ @ _).
        refine (ap elv (fst (fib m F p) m (line_at_name f1) idpath hz) @ _).
        refine (_ @ (unglue_at_true w _ _ idpath p _)^).
        refine (_ @ ap (fun z => elv (U := U) (El := El) (w.1 _ z))
                      (eisretr (glue_fibre_true w (m; x m F) p) _)^).
        refine (elv_cpshmap U El w (ap (fun r => ((m; r) : elements (Restr Γ φ)))
                                      (ap (cof_lift φ xn F p m) (dim_inst_wk _ _)
                                       @ lift_id_path U El cofc El_cofc φ xn F p))
                  _ @ _).
        + exact (elv_pfam (ue_el F p) (dim_inst_wk _ _) idpath idpath
                 @ (elv_transport (fun r => cpsh_ob T (m; r))
                      (lift_id_path U El cofc El_cofc φ xn F p)
                      ((ue_el F p).1 m (cat_id m) idpath))^).
        + reflexivity.
      - intros m f1 p hz. apply elv_inj.
        pose (F := cat_comp f1 (cube_wk n)).
        refine (elv_transport (fun r => cpsh_ob A (m; r)) _ _ @ _).
        refine (ap elv (snd (fib m F p) m (line_at_name f1) idpath hz) @ _).
        exact (elv_pfam b (line_at_name_wk f1) _ _).
    Qed.

  End Problem.

  (** * 3. Uniformity *)

  Section Uniform.

    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {j n : nat} (h : hom (cube j) (cube n)) {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
      (ω : Tube A (wk x) ψ) (e : IsFibrePath (ungl w) b g ω)
      (b' : PFam A (genel_restrict h x) (ds_top (cube j)))
      (g' : PFam (glue_ty w) (genel_restrict h x) (ds_pull ψ h))
      (ω' : Tube A (wk (genel_restrict h x)) (ds_pull ψ h))
      (e' : IsFibrePath (ungl w) b' g' ω')
      (hb : forall m f p p', b'.1 m f p' = b.1 m (cat_comp f h) p)
      (hg : forall m f p p', g'.1 m f p' = g.1 m (cat_comp f h) p)
      (hω : forall m f1 p p', elv (ω'.1 m f1 p') = elv (ω.1 m (cat_comp f1 (cube_lift h)) p)).

    Local Notation xn' := (isnaturalel_restrict h xn).
    Local Notation yn xn f p := (isnaturalel_cof_lift U El cofc El_cofc φ xn f p).

    (** The inputs over the lifts of [x h] along [f] and of [x] along
        [f'] have the same values where [f'] is [f] then [h]. *)
    Lemma ue_inputs_elv {m : cart_cube} (f : hom m (cube j)) (f' : hom m (cube n))
      (Q : forall (l : cart_cube) (g0 : hom l m),
           cat_comp (cat_comp g0 f) h = cat_comp g0 f')
      (p' : ds_holds (cof_sieve φ xn') f) (p : ds_holds (cof_sieve φ xn) f')
      : (forall l g0, cof_lift φ xn' f p' l g0 = cof_lift φ xn f' p l g0)
        * (ds_pull (ds_pull ψ h) f = ds_pull ψ f')
        * (forall l g0 q q', elv ((ge_b U El cofc El_cofc xn' b' f p').1 l g0 q)
                             = elv ((ge_b U El cofc El_cofc xn b f' p).1 l g0 q'))
        * (forall l g0 q q', elv ((ge_a w xn' (ds_pull ψ h) g' f p').1 l g0 q)
                             = elv ((ge_a w xn ψ g f' p).1 l g0 q'))
        * (forall l f3 q q',
             elv ((tube_lift U El cofc El_cofc xn' (ds_pull ψ h) ω' f p').1 l f3 q)
             = elv ((tube_lift U El cofc El_cofc xn ψ ω f' p).1 l f3 q')).
    Proof.
      refine (_, _, _, _, _).
      - intros l g0. exact (path_sigma' _ (ap (x l) (Q l g0)) (path_ishprop _ _)).
      - apply path_dsieve. intros l g0. exact (ap (ds_mem ψ) (Q l g0)).
      - intros l g0 q q'.
        exact (ap elv (hb l (cat_comp g0 f) idpath idpath) @ elv_pfam b (Q l g0) idpath idpath).
      - intros l g0 q q'.
        refine (elv_transport_El _ _ @ _ @ (elv_transport_El _ _)^).
        refine (ap elv (hg l (cat_comp g0 f) (transport (fun z => ds_holds ψ z) (Q l g0)^ q') q)
                @ _).
        exact (elv_pfam g (Q l g0) _ _).
      - intros l f3 q q'.
        pose (Qm := (ap (fun z => cat_comp z h) (id_left f))^ @ Q m (cat_id m) @ id_left f').
        pose (P3 := (assoc f3 _ _)^ @ ap (cat_comp f3) ((cube_lift_comp f h)^ @ ap cube_lift Qm)
                    : cat_comp (cat_comp f3 (cube_lift f)) (cube_lift h)
                      = cat_comp f3 (cube_lift f')).
        pose (h2 := transport (fun k0 => ds_holds ψ k0) (lift_wk_path f' f3)^ q').
        refine (elv_tube_lift U El cofc El_cofc xn' (ds_pull ψ h) ω' f p' l f3 q
                  (transport (fun k0 => ds_holds (ds_pull ψ h) k0) (lift_wk_path f f3)^ q) @ _
                @ (elv_tube_lift U El cofc El_cofc xn ψ ω f' p l f3 q' h2)^).
        refine (hω l (cat_comp f3 (cube_lift f))
                  (transport (fun k0 => ds_holds (ds_pull ψ (cube_wk n)) k0) P3^ h2) _ @ _).
        exact (elv_pfam (ω : PFam A (wk x) (ds_pull ψ (cube_wk n))) P3 _ _).
    Qed.

    Lemma ue_t_uniform (m : cart_cube) (f : hom m (cube j))
      (p : ds_holds (cof_sieve φ xn) (cat_comp f h)) (p' : ds_holds (cof_sieve φ xn') f)
      : (ue_t w E xn' b' (ds_pull ψ h) g' ω' e').1 m f p'
        = (ue_t w E xn b ψ g ω e).1 m (cat_comp f h) p.
    Proof.
      apply elv_inj.
      refine (elv_ue_t_val w E xn' b' (ds_pull ψ h) g' ω' e' f p' @ _
              @ (elv_ue_t_val w E xn b ψ g ω e (cat_comp f h) p)^).
      destruct (ue_inputs_elv f (cat_comp f h) (fun l g0 => (assoc g0 f h)^) p' p)
        as [[[[PX PS] HB] HA] HΩ].
      exact (eqv_el_elv E (yn xn' f p') (yn xn (cat_comp f h) p) PX PS _ _ _
               (ue_fibre w xn' b' (ds_pull ψ h) g' ω' e' f p') _ _ _ (ue_fibre w xn b ψ g ω e _ p)
               HB HA HΩ m (cat_id m) idpath idpath).
    Qed.

    Lemma ue_tube_uniform (m : cart_cube) (f1 : hom m (cube (S j)))
      (p : ds_holds (ds_pull (cof_sieve φ xn) (cube_wk n)) (cat_comp f1 (cube_lift h)))
      (p' : ds_holds (ds_pull (cof_sieve φ xn') (cube_wk j)) f1)
      : elv ((ue_tube w E xn' b' (ds_pull ψ h) g' ω' e').1 m f1 p')
        = elv ((ue_tube w E xn b ψ g ω e).1 m (cat_comp f1 (cube_lift h)) p).
    Proof.
      pose (Qh := (assoc f1 _ h)^ @ ap (cat_comp f1) (cube_lift_wk h)^ @ assoc f1 _ _
                  : cat_comp (cat_comp f1 (cube_wk j)) h
                    = cat_comp (cat_comp f1 (cube_lift h)) (cube_wk n)).
      refine (elv_transport (fun r => cpsh_ob A (m; r)) _ _ @ _
              @ (elv_transport (fun r => cpsh_ob A (m; r)) _ _)^).
      destruct (ue_inputs_elv (cat_comp f1 (cube_wk j)) (cat_comp (cat_comp f1 (cube_lift h))
                  (cube_wk n)) (fun l g0 => (assoc g0 _ h)^ @ ap (cat_comp g0) Qh) p' p)
        as [[[[PX PS] HB] HA] HΩ].
      refine (eqv_path_elv E (yn xn' _ p') (yn xn _ p) PX PS _ _ _
                (ue_fibre w xn' b' (ds_pull ψ h) g' ω' e' _ p') _ _ _ (ue_fibre w xn b ψ g ω e _ p)
                HB HA HΩ m (line_at_name f1) idpath idpath @ _).
      exact (elv_pfam (C := psh_ty_mor U El cart_cube (incl Γ φ) A) (ue_path w E xn b ψ g ω e _ p)
               (ap (dim_inst _) (dim_subst_comp (dim_last n) f1 (cube_lift h))^) idpath idpath).
    Qed.

  End Uniform.

End UnglueEquivLaws.

Arguments ue_t_g {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g ω e _ _ _ _.
Arguments ue_tube_ω {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g ω e _ _ _ _.
Arguments ue_fibre_path {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {n x} xn b ψ g ω e.
Arguments ue_inputs_elv {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w {j n} h {x} xn b ψ g ω b' g' ω' hb hg hω {m} f f' Q p' p.
Arguments ue_t_uniform {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {j n} h {x} xn b ψ g ω e b' g' ω' e' hb hg hω m f p p'.
Arguments ue_tube_uniform {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w E {j n} h {x} xn b ψ g ω e b' g' ω' e' hb hg hω m f1 p p'.
