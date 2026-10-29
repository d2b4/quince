(** The element of [A] that weak glueing glues to. At a natural
    generalised element [x] of [[n]], take an element [b] of [A], a
    family [g] of Glue elements on a sieve [ψ] whose [unglue] is [b],
    and fibre data where [φ] holds: a family [t] of Glue elements on
    [cof_sieve φ] and a path [ω] from [unglue t] to [b], constant at
    [unglue g] on [ψ]. The composite [com^{1→0}_A [φ ↦ ω, ψ ↦ unglue g] (b)]
    over the degenerate line [x ∘ wk], read back over [x], is a total
    family of [A] equal to [unglue g] on [ψ] and to [unglue t] where [φ]
    holds, and uniform in [[n]].

    The source's [h : HFiber(f, b)] is the pair of [t] and [ω], a Glue
    family on [cof_sieve φ] being a family of [T] there
    ([glue_fam_val]) whose [unglue] is [w] of it.

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.11, page 448 (weak glue introduction:
    [wglue (α ↦ h)(b)(β ↦ g) := glue (α ↦ fst(h))
    (com^{1→0}_B [α ↦ x.snd(h)x, β ↦ _.unglue(g)] (b))], for [b : B]
    with [β ⊢ b = unglue(g)] and [α ⊢ h : HFiber(f, b)] with
    [β ⊢ h = glue_to_fiber(g)]).

    Contents:
    1. The composition problem in A
    2. Its composite over x
    3. Uniformity

    Layer: TypeTheory.
    Dependencies: KanCapRead, GlueEquivStr, GlueUnglueNat,
    PresheafGlueAction, PresheafPartialMap,
    PresheafCofType, KanJoin, KanPiApp, KanFill, KanStructure,
    KanFamily, CubeCofibration, CubeSieve, CartesianCube, PresheafPiData,
    PresheafCwF, PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanFill KanPiApp KanJoin
  PresheafCofType PresheafPartialMap PresheafGlueAction GlueUnglueNat GlueEquivStr KanCapRead.

Section GlueWeakBase.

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
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation ungl := (unglue_map (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).

  (** [x ∘ wk], the line constant in its last name. *)
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  Section Problem.

    (* One [Context] command: declared apart, [w] gets rigid universes and
       each later [glue_ty w] takes about a hundred seconds to elaborate. *)
    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A) (K : KanStr A)
      {n : nat} {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
      (gb : PAgree (A := A) (pfam_map (ungl w) g) b) (t : PFam (glue_ty w) x (cof_sieve φ xn))
      (ω : Tube A (wk x) (cof_sieve φ xn)) (e : IsFibrePath (ungl w) b t ω)
      (gω : PAgree (A := A) (tube_const (pfam_map (ungl w) g)) ω).

    (** * 1. The composition problem in A *)

    (** The tube: [ω] where [φ] holds, [unglue g] constant on [ψ]. *)
    Definition wg_tube : Tube A (wk x) (ds_or (cof_sieve φ xn) ψ)
      := pfam_mono (A := A) (fun m f h => h)
           (pfam_join (A := A) (ω : PFam A (wk x) (ds_pull (cof_sieve φ xn) (cube_wk n)))
              (tube_const (pfam_map (ungl w) g)) (pagree_sym (A := A) gω)).

    Example wg_tube_left (m : cart_cube) (f : hom m (cube (S n)))
      (p : ds_holds (ds_pull (cof_sieve φ xn) (cube_wk n)) f)
      : wg_tube.1 m f (snd (ds_holds_or _ (ds_pull ψ (cube_wk n)) f) (inl p)) = ω.1 m f p.
    Proof.
      exact (pagree_join_l (A := A) (ω : PFam A (wk x) (ds_pull (cof_sieve φ xn) (cube_wk n)))
               _ (pagree_sym (A := A) gω) m f p _)^.
    Qed.

    (** The cap: [b] on the face [z = 1]. *)
    Definition wg_cap : Cap A (wk x) (inr true)
      := pfam_mono (A := A) (S' := ds_pull (ds_top (cube n)) (cube_wk n))
           (fun m f _ => idpath) (tube_const b).

    Example wg_cap_value (m : cart_cube) (f : hom m (cube (S n)))
      (p : ds_holds (cap_sieve n (inr true)) f)
      : wg_cap.1 m f p = b.1 m (cat_comp f (cube_wk n)) idpath
      := idpath.

    Lemma wg_agree : PAgree (A := A) wg_tube wg_cap.
    Proof.
      intros m f h h'.
      refine (pagree_join (A := A)
                (ω : PFam A (wk x) (ds_pull (cof_sieve φ xn) (cube_wk n)))
                (tube_const (pfam_map (ungl w) g)) (pagree_sym (A := A) gω) (u := wg_cap)
                _ _ m f h h').
      - intros m0 f0 p q. exact (snd e m0 f0 p q).
      - intros m0 f0 p q. exact (gb m0 _ p idpath).
    Qed.

    (** * 2. Its composite over x *)

    Definition wg_comp : Cap A (wk x) (inr false)
      := kan_comp K (wk x) (isnaturalel_restrict _ xn) (inr true) (inr false)
           (ds_or (cof_sieve φ xn) ψ) wg_tube wg_cap wg_agree.

    Example wg_comp_tube : PAgree (A := A) wg_tube wg_comp
      := kan_comp_tube K _ _ _ _ _ wg_tube wg_cap wg_agree.

    (** [com^{1→0}_A [φ ↦ ω, ψ ↦ unglue g] (b)], read over [x]. *)
    (* [kan_comp]'s [Cap] and [cap_read]'s argument differ in universes;
       the identity [pfam_mono] retypes the composite. *)
    Definition wg_base : PFam A x (ds_top (cube n))
      := cap_read (A := A) x (inr false) (pfam_mono (A := A) (fun _ _ p => p) wg_comp).

    Example wg_base_value (m : cart_cube) (f : hom m (cube n))
      (u : ds_holds (ds_top (cube n)) f)
      : wg_base.1 m f u
        = transport (fun r => El (cpsh_ob A (m; r))) (ap (x m) (cap_read_map (inr false) f))
            (wg_comp.1 m (cat_comp f (dim_inst n (inr false))) (cap_read_holds (inr false) f))
      := idpath.

    (** On [ψ] it is [unglue g]. *)
    Lemma wg_base_g : PAgree (A := A) (pfam_map (ungl w) g) wg_base.
    Proof.
      apply cap_read_agree. intros m f h h'.
      pose (hor := snd (ds_holds_or (ds_pull (cof_sieve φ xn) (cube_wk n))
                          (ds_pull ψ (cube_wk n)) f) (inr h)
                   : ds_holds (ds_pull (ds_or (cof_sieve φ xn) ψ) (cube_wk n)) f).
      refine (pagree_join_r (A := A)
                (ω : PFam A (wk x) (ds_pull (cof_sieve φ xn) (cube_wk n)))
                _ (pagree_sym (A := A) gω) m f h hor @ _).
      exact (kan_comp_tube K _ _ _ _ _ wg_tube wg_cap wg_agree m f hor h').
    Qed.

    (** Where [φ] holds it is [unglue t]. *)
    Lemma wg_base_t : PAgree (A := A) (pfam_map (ungl w) t) wg_base.
    Proof.
      apply cap_read_agree. intros m f h h'.
      pose (hor := snd (ds_holds_or _ (ds_pull ψ (cube_wk n)) f) (inl h)
                   : ds_holds (ds_pull (ds_or (cof_sieve φ xn) ψ) (cube_wk n)) f).
      refine ((fst e m f h h')^ @ _).
      refine (pagree_join_l (A := A)
                (ω : PFam A (wk x) (ds_pull (cof_sieve φ xn) (cube_wk n)))
                _ (pagree_sym (A := A) gω) m f h hor @ _).
      exact (kan_comp_tube K _ _ _ _ _ wg_tube wg_cap wg_agree m f hor h').
    Qed.

  End Problem.

  (** * 3. Uniformity *)

  (** Inputs at [x h] whose values are those of inputs at [x] at the
      composed maps give the values of the composite at the composed maps. *)
  Lemma wg_base_uniform {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (K : KanStr A) {j n : nat} (h : hom (cube j) (cube n))
    {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
    (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
    (gb : PAgree (A := A) (pfam_map (ungl w) g) b) (t : PFam (glue_ty w) x (cof_sieve φ xn))
    (ω : Tube A (wk x) (cof_sieve φ xn)) (e : IsFibrePath (ungl w) b t ω)
    (gω : PAgree (A := A) (tube_const (pfam_map (ungl w) g)) ω)
    (b' : PFam A (genel_restrict h x) (ds_top (cube j)))
    (g' : PFam (glue_ty w) (genel_restrict h x) (ds_pull ψ h))
    (gb' : PAgree (A := A) (pfam_map (ungl w) g') b')
    (t' : PFam (glue_ty w) (genel_restrict h x) (cof_sieve φ (isnaturalel_restrict h xn)))
    (ω' : Tube A (wk (genel_restrict h x)) (cof_sieve φ (isnaturalel_restrict h xn)))
    (e' : IsFibrePath (ungl w) b' t' ω')
    (gω' : PAgree (A := A) (tube_const (pfam_map (ungl w) g')) ω')
    (hb : forall m f p p', b'.1 m f p' = b.1 m (cat_comp f h) p)
    (hg : forall m f p p', g'.1 m f p' = g.1 m (cat_comp f h) p)
    (hω : forall m f p p', elv (ω'.1 m f p') = elv (ω.1 m (cat_comp f (cube_lift h)) p))
    (m : cart_cube) (f : hom m (cube j)) (u : ds_holds (ds_top (cube n)) (cat_comp f h))
    (u' : ds_holds (ds_top (cube j)) f)
    : elv ((wg_base w K (isnaturalel_restrict h xn) b' (ds_pull ψ h) g' gb' t' ω' e' gω').1 m f u')
      = elv ((wg_base w K xn b ψ g gb t ω e gω).1 m (cat_comp f h) u).
  Proof.
    apply (cap_read_uniform h x (inr false)). intros m0 f0 p p'.
    pose (Q := fun (k : cart_cube) (f1 : hom k (cube (S j)))
                 => (assoc f1 _ _)^ @ ap (cat_comp f1) (cube_lift_wk h) @ assoc f1 _ _
               : cat_comp (cat_comp f1 (cube_lift h)) (cube_wk n)
                 = cat_comp (cat_comp f1 (cube_wk j)) h).
    pose (U1 := kan_comp_uniform K h (wk x) (isnaturalel_restrict _ xn) (inr true) (inr false)
                  (ds_or (cof_sieve φ xn) ψ) (wg_tube w xn ψ g ω gω) (wg_cap b)
                  (wg_agree w xn b ψ g gb t ω e gω)).
    refine (_ @ ap elv (pfam_ap_value (A := A) U1 m0 f0 p')
              @ ap (fun z => elv ((wg_comp w K xn b ψ g gb t ω e gω).1 m0 _ z))
                  (path_ishprop _ _)).
    refine (kan_comp_elv K _ _ (fun k f1 => ap (x k) (Q k f1)) idpath idpath _ _ _ _ _ _ _
              _ _ m0 f0 p' p').
    - apply path_dsieve. intros d f1. reflexivity.
    - intros k f1 hh hh'.
      cbn [tube_restrict pfam_mono pfam_restrict pr1 wg_tube].
      refine (pfam_join_elv (A := A)
                (ω' : PFam A (wk (genel_restrict h x))
                        (ds_pull (cof_sieve φ (isnaturalel_restrict h xn)) (cube_wk j)))
                (tube_const (pfam_map (ungl w) g')) (pagree_sym (A := A) gω')
                (ω : PFam A (wk x) (ds_pull (cof_sieve φ xn) (cube_wk n)))
                (tube_const (pfam_map (ungl w) g)) (pagree_sym (A := A) gω)
                f1 (cat_comp f1 (cube_lift h)) _ _ _ _ hh' _).
      + intro q. exact (transport (fun z => ds_holds (cof_sieve φ xn) z) (Q k f1)^ q).
      + intro q. exact (transport (fun z => ds_holds ψ z) (Q k f1)^ q).
      + intros q q'. exact (hω k f1 q' q).
      + intros q q'.
        refine (ap (fun z => elv ((ungl w).1 _ z)) (hg k _ q q) @ _).
        exact (elv_pfam (C := A) (pfam_map (ungl w) g) (Q k f1)^ _ _).
    - intros k f1 hh hh'.
      refine (ap elv (hb k _ idpath idpath) @ _).
      exact (elv_pfam (C := A) b (Q k f1)^ _ _).
  Qed.

End GlueWeakBase.

Arguments wg_tube {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w
  {n x} xn ψ g ω gω.
Arguments wg_cap {_ U El Γ A n x} b.
Arguments wg_agree {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w
  {n x} xn b ψ g gb t ω e gω _ _ _ _.
Arguments wg_comp {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K
  {n x} xn b ψ g gb t ω e gω.
Arguments wg_base {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K
  {n x} xn b ψ g gb t ω e gω.
Arguments wg_base_g {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K
  {n x} xn b ψ g gb t ω e gω _ _ _ _.
Arguments wg_base_t {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K
  {n x} xn b ψ g gb t ω e gω _ _ _ _.
Arguments wg_base_uniform {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w K {j n} h {x} xn b ψ g gb t ω e gω b' g' gb' t' ω' e' gω' hb hg hω m f u u'.
