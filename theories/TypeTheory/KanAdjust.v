(** [adjust_com]: a Kan structure on a type [A] over [Γ] from one on [A]
    and one, [KP], on [A] restricted to [Γ, φ]. The composite of a
    problem over a line [x] is [A]'s, with the tube extended on [∀z. φ]
    by the partial filler of [KanAdjustFill], [KP]'s composites to each
    name. The filler commutes with restriction, so the composite is
    uniform; where the line lies in [φ] the tube is the filler
    everywhere, and the composite is [KP]'s: the new structure
    restricted to [Γ, φ] is [KP].

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.7, page 443: [adjust_com^{z:r→r'}(α ↦ z.t)(b)
    := com^{z:r→r'}[α ↦ z.t, β ↦ z'.pcom^{z:r→z'}(α ↦ z.t)(b)](b)],
    which "agrees with pcom_A on β". Uniformity and the agreement,
    implicit there in the internal language, are proved here.

    Contents:
    1. The filler under restriction
    2. The adjusted composite
    3. The Kan structure and its restriction to [Γ, φ]

    Layer: TypeTheory.
    Dependencies: KanAdjustFill, GlueEquivFam, GlueEquivLift,
    GlueUnglueNat, PresheafCofType, KanCapRead, KanJoin, KanPiApp,
    KanCoe, KanSubst, KanStructure, KanFamily, CubeCofibration,
    CubeSieve, CartesianCube, PresheafCwF, PresheafTypes, CwF;
    Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF CartesianCube CubeSieve
  CubeCofibration KanFamily KanStructure KanSubst KanPiApp KanCoe KanJoin KanCapRead
  PresheafCofType GlueUnglueNat GlueEquivLift GlueEquivFam KanAdjustFill.

Section KanAdjust.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true)).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation M := (psh_cwf U El cart_cube).
  Local Notation Ty := (cwf_ty M).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation pfill_val := (pfill_val U El cofc El_cofc).
  Local Notation adj_comp := (adj_comp U El cofc El_cofc).

  #[local] Instance ishprop_El_cofc_kadj (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 1. The filler under restriction *)

  (** The filler of the problem restricted along [h], at [g], is the
      filler at [g ∘ lift h]. *)
  Lemma pfill_uniform {Γ : Psh} (φ : NatTrans Γ cof_psh) {A : Ty Γ}
    (KP : KanStr (psh_ty_mor U El cart_cube (incl Γ φ) A)) {j n : nat}
    (h : hom (cube j) (cube n)) {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    (r : dim_term n) (β : DSieve (cube n)) (t : Tube A x β) (b : Cap A x r)
    (a : PAgree (A := A) t b) {l : cart_cube} (g : hom l (cube (S j)))
    (u : ds_holds (ds_pull (ds_forall (cof_sieve φ (isnaturalel_restrict (cube_lift h) xn)))
                     (cube_wk j)) g)
    (u' : ds_holds (ds_pull (ds_forall (cof_sieve φ xn)) (cube_wk n)) (cat_comp g (cube_lift h)))
    : elv (pfill_val φ KP (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (ds_pull β h)
             (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a) g u)
      = elv (pfill_val φ KP xn r β t b a (cat_comp g (cube_lift h)) u').
  Proof.
    refine (elv_transport (fun w => cpsh_ob A (l; w)) _ _ @ _
            @ (elv_transport (fun w => cpsh_ob A (l; w)) _ _)^).
    pose (F := cat_comp g (cube_wk j)).
    pose (G := cat_comp (cat_comp g (cube_lift h)) (cube_wk n)).
    assert (eG : cat_comp F h = G).
    { exact ((assoc g _ _)^ @ ap (cat_comp g) (cube_lift_wk h)^ @ assoc g _ _). }
    assert (QL : forall (l0 : cart_cube) (f0 : hom l0 (cube (S (rkl_ob l)))),
               cat_comp f0 (cube_lift G) = cat_comp (cat_comp f0 (cube_lift F)) (cube_lift h)).
    { intros l0 f0. refine (_ @ assoc f0 _ _). apply (ap (cat_comp f0)).
      exact ((ap cube_lift eG)^ @ cube_lift_comp F h). }
    change (line_at_name (cat_comp g (cube_lift h))) with (line_at_name g).
    change (dim_subst (dim_last n) (cat_comp g (cube_lift h))) with (dim_subst (dim_last j) g).
    unfold KanAdjustFill.adj_comp.
    unshelve refine (kan_comp_elv (C := psh_ty_mor U El cart_cube (incl Γ φ) A)
                       (x := adj_line U El cofc El_cofc φ xn G u')
                       (x' := adj_line U El cofc El_cofc φ (isnaturalel_restrict (cube_lift h) xn)
                                F u)
                       KP _ _ _ _ _ _ _ _ _ _ _ _ _ _ l (line_at_name g) _ _).
    - intros l0 f0. apply path_sigma_hprop. exact (ap (x l0) (QL l0 f0)).
    - exact ((ap (dim_subst r) eG)^ @ dim_subst_comp r F h).
    - reflexivity.
    - exact ((ap (ds_pull β) eG)^ @ ap10 (ds_pull_comp _ _ _ h F) β).
    - intros l0 f0 v v'. exact (elv_pfam (t : PFam A x (ds_pull β (cube_wk n))) (QL l0 f0)^ _ _).
    - intros l0 f0 v v'. exact (elv_pfam (b : PFam A x (cap_sieve n r)) (QL l0 f0)^ _ _).
  Qed.

  (** * 2. The adjusted composite *)

  Section Problem.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ : Psh} (φ : NatTrans Γ cof_psh) {A : Ty Γ} (K : KanStr A)
      (KP : KanStr (psh_ty_mor U El cart_cube (incl Γ φ) A))
      {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
      (r r' : dim_term n) (β : DSieve (cube n)) (t : Tube A x β) (b : Cap A x r)
      (a : PAgree (A := A) t b).

    Local Notation Sx := (ds_forall (cof_sieve φ xn)).
    Local Notation pf := (pfill U El cofc El_cofc φ KP xn r β t b a).
    Local Notation pft := (pfill_tube U El cofc El_cofc φ KP xn r β t b a).

    (** The tube extended on [∀z. φ] by the partial filler. *)
    Definition kadj_tube : Tube A x (ds_or β Sx) := pfam_join (A := A) t pf pft.

    Lemma kadj_agree : PAgree (A := A) kadj_tube b.
    Proof.
      exact (pagree_join (A := A) t pf pft a
               (pagree_sym (A := A) (pfill_cap U El cofc El_cofc φ KP xn r β t b a))).
    Qed.

    (** [K]'s composite of the extended problem. *)
    Definition kadj_comp : Cap A x r'
      := kan_comp K x xn r r' (ds_or β Sx) kadj_tube b kadj_agree.

    (** On [∀z. φ] the extended tube is the filler. *)
    Example kadj_tube_forall {m : cart_cube} (f : hom m (cube (S n)))
      (p : ds_holds (ds_pull Sx (cube_wk n)) f)
      (hj : ds_holds (ds_pull (ds_or β Sx) (cube_wk n)) f)
      : kadj_tube.1 m f hj = pf.1 m f p.
    Proof. exact (pagree_join_r (A := A) t pf pft m f p hj)^. Qed.

    Lemma kadj_comp_tube : PAgree (A := A) t kadj_comp.
    Proof.
      intros m f h h'.
      pose (hj := snd (ds_holds_or (ds_pull β (cube_wk n)) (ds_pull Sx (cube_wk n)) f) (inl h)
                  : ds_holds (ds_pull (ds_or β Sx) (cube_wk n)) f).
      exact (pagree_join_l (A := A) t pf pft m f h hj
             @ kan_comp_tube K x xn r r' _ kadj_tube b kadj_agree m f hj h').
    Qed.

    Lemma kadj_comp_cap : PAgree (A := A) b kadj_comp.
    Proof. exact (kan_comp_cap K x xn r r' _ kadj_tube b kadj_agree). Qed.

  End Problem.

  (** The adjusted composite of the restricted problem is the restricted
      composite. *)
  Lemma kadj_uniform {Γ : Psh} (φ : NatTrans Γ cof_psh) {A : Ty Γ} (K : KanStr A)
    (KP : KanStr (psh_ty_mor U El cart_cube (incl Γ φ) A)) {j n : nat}
    (h : hom (cube j) (cube n)) {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    (r r' : dim_term n) (β : DSieve (cube n)) (t : Tube A x β) (b : Cap A x r)
    (a : PAgree (A := A) t b)
    : kadj_comp φ K KP (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
        (ds_pull β h) (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a)
      = cap_restrict h (kadj_comp φ K KP xn r r' β t b a).
  Proof.
    apply path_pfam. intros m f p.
    refine (_ @ ap (fun c => c.1 m f p)
                  (kan_comp_uniform K h x xn r r' _ (kadj_tube φ KP xn r β t b a) b
                     (kadj_agree φ KP xn r β t b a))).
    apply elv_inj. unfold KanAdjust.kadj_comp.
    unshelve refine (kan_comp_elv K (x := genel_restrict (cube_lift h) x)
                       (x' := genel_restrict (cube_lift h) x) _ _ _ _ _ _ _ _ _ _ _ _ _ _ m f _ _).
    - intros m0 f0. reflexivity.
    - reflexivity.
    - reflexivity.
    - apply path_dsieve. intros d g. cbn.
      exact (ap (fun z => orb (ds_mem β (cat_comp g h)) (ds_mem (cof_sieve φ xn) z))
               (cube_lift_comp g h)).
    - intros m0 f0 h0 h'. unfold KanAdjust.kadj_tube.
      refine (pfam_join_elv _ _ _ _ _ _ f0 (cat_comp f0 (cube_lift h)) _ _ _ _ _ _).
      + exact (pfill_tube U El cofc El_cofc φ KP xn r β t b a).
      + intro q. change (ds_mem β (cat_comp (cat_comp f0 (cube_wk j)) h) = true) in q.
        change (ds_mem β (cat_comp (cat_comp f0 (cube_lift h)) (cube_wk n)) = true).
        refine (transport (fun z => ds_mem β z = true) _ q).
        exact ((assoc f0 _ _)^ @ ap (cat_comp f0) (cube_lift_wk h)^ @ assoc f0 _ _).
      + intro q.
        change (ds_mem (cof_sieve φ xn)
                  (cat_comp (cube_lift (cat_comp f0 (cube_wk j))) (cube_lift h)) = true) in q.
        change (ds_mem (cof_sieve φ xn)
                  (cube_lift (cat_comp (cat_comp f0 (cube_lift h)) (cube_wk n))) = true).
        refine (transport (fun z => ds_mem (cof_sieve φ xn) z = true) _ q).
        exact ((cube_lift_comp _ h)^ @ ap cube_lift ((assoc f0 _ _)^
                 @ ap (cat_comp f0) (cube_lift_wk h)^ @ assoc f0 _ _)).
      + intros p0 q. exact (elv_pfam (t : PFam A x (ds_pull β (cube_wk n))) idpath _ _).
      + intros p0 q. exact (pfill_uniform φ KP h xn r β t b a f0 p0 q).
    - intros m0 f0 h0 h'.
      exact (elv_pfam (cap_restrict h b : PFam A _ (cap_sieve j _)) idpath _ _).
  Qed.

  (** * 3. The Kan structure and its restriction to [Γ, φ] *)

  Definition kan_adjust {Γ : Psh} (φ : NatTrans Γ cof_psh) {A : Ty Γ} (K : KanStr A)
    (KP : KanStr (psh_ty_mor U El cart_cube (incl Γ φ) A)) : KanStr A.
  Proof.
    snapply Build_KanStr.
    - intros n x xn r r' β t b a. exact (kadj_comp φ K KP xn r r' β t b a).
    - intros n x xn r r' β t b a. exact (kadj_comp_tube φ K KP xn r r' β t b a).
    - intros n x xn r r' β t b a. exact (kadj_comp_cap φ K KP xn r r' β t b a).
    - intros j n h x xn r r' β t b a. exact (kadj_uniform φ K KP h xn r r' β t b a).
  Defined. (* data: the adjusted composite is computed with *)

  Example kan_adjust_comp {Γ : Psh} (φ : NatTrans Γ cof_psh) {A : Ty Γ} (K : KanStr A)
    (KP : KanStr (psh_ty_mor U El cart_cube (incl Γ φ) A)) {n : nat}
    {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x) (r r' : dim_term n)
    (β : DSieve (cube n)) (t : Tube A x β) (b : Cap A x r) (a : PAgree (A := A) t b)
    : kan_comp (kan_adjust φ K KP) x xn r r' β t b a
      = kan_comp K x xn r r' (ds_or β (ds_forall (cof_sieve φ xn))) (kadj_tube φ KP xn r β t b a)
          b (kadj_agree φ KP xn r β t b a)
    := idpath.

  (** Restricted to [Γ, φ], the adjusted structure is [KP]: along a
      line of [Γ, φ] the tube is the partial filler everywhere, and the
      filler at the end is [KP]'s composite. *)
  Theorem kan_adjust_subst {Γ : Psh} (φ : NatTrans Γ cof_psh) {A : Ty Γ} (K : KanStr A)
    (KP : KanStr (psh_ty_mor U El cart_cube (incl Γ φ) A))
    : kan_subst (incl Γ φ) A (kan_adjust φ K KP) = KP.
  Proof.
    apply path_kanstr. intros n y yn r r' β t b a m f h.
    pose (Xn := isnaturalel_push (incl Γ φ) yn).
    pose (AP := psh_ty_mor U El cart_cube (incl Γ φ) A).
    pose (tP := pfam_push (incl Γ φ) A yn t). pose (bP := pfam_push (incl Γ φ) A yn b).
    change ((kadj_comp φ K KP Xn r r' β tP bP a).1 m f h = (kan_comp KP y yn r r' β t b a).1 m f h).
    apply elv_inj. unfold KanAdjust.kadj_comp.
    (* The line lies in [φ], so [∀z. φ] holds at [f ∘ wk]. *)
    assert (p : ds_holds (ds_pull (ds_forall (cof_sieve φ Xn)) (cube_wk n)) f)
      by exact (El_cofc _ (y _ (cube_lift (cat_comp f (cube_wk n)))).2).
    pose (hj := snd (ds_holds_or (ds_pull β (cube_wk n))
                       (ds_pull (ds_forall (cof_sieve φ Xn)) (cube_wk n)) f) (inr p)
                : ds_holds (ds_pull (ds_or β (ds_forall (cof_sieve φ Xn))) (cube_wk n)) f).
    refine ((ap elv (kan_comp_tube K _ Xn r r' _ (kadj_tube φ KP Xn r β tP bP a) _
                       (kadj_agree φ KP Xn r β tP bP a) m f hj h))^ @ _).
    refine ((ap elv (pagree_join_r _ _ (pfill_tube U El cofc El_cofc φ KP Xn r β tP bP a)
                       m f p hj))^ @ _).
    refine (elv_transport (fun w => cpsh_ob A (m; w)) _ _ @ _).
    pose (F := cat_comp f (cube_wk n)).
    assert (hc : ds_holds (cap_sieve _ (dim_subst r' F)) (line_at_name f)).
    { apply (snd (ds_holds_eq _ _ _)). refine (fst (ds_holds_eq _ _ _) h @ _).
      destruct r' as [i|c]; [|reflexivity]. cbn. destruct (f (inl i)); reflexivity. }
    refine (_ @ elv_pfam (kan_comp KP y yn r r' β t b a : PFam AP y (cap_sieve n r'))
                  (line_at_name_lift f) _ h).
    refine (_ @ ap (fun c : Cap AP (genel_restrict (cube_lift F) y) (dim_subst r' F)
                    => elv (c.1 m (line_at_name f) hc))
                  (kan_comp_uniform KP F y yn r r' β t b a)).
    unfold KanAdjustFill.adj_comp.
    unshelve refine (kan_comp_elv KP (x := genel_restrict (cube_lift F) y)
                       (x' := adj_line U El cofc El_cofc φ Xn F p)
                       _ _ _ _ _ _ _ _ _ _ _ _ _ _ m (line_at_name f) _ _).
    - intros m0 f0. apply path_sigma_hprop. reflexivity.
    - reflexivity.
    - exact (dim_subst_comp r' f (cube_wk n) @ (fst (ds_holds_eq _ _ f) h)^).
    - reflexivity.
    - intros m0 f0 h0 h'. exact (elv_pfam (t : PFam AP y (ds_pull β (cube_wk n))) idpath _ _).
    - intros m0 f0 h0 h'. exact (elv_pfam (b : PFam AP y (cap_sieve n r)) idpath _ _).
  Qed.

End KanAdjust.
