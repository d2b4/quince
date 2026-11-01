(** Joining equivalence structures over a disjunction. Over the
    restriction [y c, S ∨ S'] of a cube to the union of two sieves, a
    map [w : T → Y] whose restrictions to [y c, S] and to [y c, S']
    carry equivalence structures ([GlueEquivStr.EquivStr]) that give
    the same extension and path wherever both sieves hold
    ([EquivStrSides.StrsAgree]) has one itself: at a natural [x], the
    first where [S] holds at [x id] and the second elsewhere. Its
    uniformity, along a map from a point where [S] fails to one where
    it holds, is the agreement.

    Original over EquivStrSides and EquivStrSubst. The join of
    equivalence structures on [φ] and on [ψ] that agree on [φ ∧ ψ] is
    used, without being stated, by Angiuli, Brunerie, Coquand, Harper,
    Hou and Licata, "Syntax and models of Cartesian cubical type
    theory", MSCS 31(4) (2021), section 2.12, page 450, where the
    composite in the universe glues [(λx.coe, e)] on [α] and
    [(λx.x, e')] on [r = r'].

    Contents:
    1. The fields of the join
    2. The joined structure

    Layer: TypeTheory.
    Dependencies: EquivStrSides, EquivStrSubst, CpshMapJoin, UnivPartial,
    KanJoin, FibDecodeComp, GlueEquivStr, KanFamily, PresheafPartialMap,
    PresheafCofType, PresheafTypes, CubeCofibration, CubeSieve,
    CartesianCube; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements, Yoneda; Hierarchy Lattice; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Lattice.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCwF PresheafCofType KanFamily KanStructure KanSubst KanPiApp KanJoin FibDecodeComp
  PresheafPartialMap GlueEquivStr UnivPartial UnivCompType CpshMapJoin EquivStrSubst
  EquivStrSides.

Section EquivStrJoin.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true)).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation elv := (elv (U := U0) (El := El0)).
  Local Notation wk x := (genel_restrict (cube_wk _) x).
  Local Notation subw σ w := (cpshmap_pre U0 El0 (elements_on_nattrans σ) w).
  Local Notation y := (yoneda_obj cart_cube).
  Local Notation Restr := (psh_restrict U0 El0 cofc El_cofc).
  Local Notation cof_point := (cof_point U0 El0 cofc El_cofc).
  Local Notation cof_holds := (cof_holds U0 El0 cofc El_cofc).

  #[local] Instance ishprop_El0_cofc' (b : Bool) : IsHProp (El0 (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** The sieves are binders of each declaration, not a section
      [Context]: with [S S'] in a [Context], a type mentioning both
      [restr_l] and [restr_r] took 7 s to elaborate, and 0.02 s with them
      as binders. *)
  Local Notation Th c S S' := (Restr (y c) (ds_cof (ds_or S S'))).
  Local Notation rl S S' := (restr_l U0 El0 cofc El_cofc (S := S) (S' := S')).
  Local Notation rr S S' := (restr_r U0 El0 cofc El_cofc (S := S) (S' := S')).

  Local Notation elv_tube_line := (elv_tube_line U0 El0).
  Local Notation eqv_el_uniform_elv := (eqv_el_uniform_elv U0 El0).
  Local Notation eqv_path_uniform_elv := (eqv_path_uniform_elv U0 El0).
  Local Notation fibre_pull := (fibre_pull U0 El0).
  Local Notation sub_el := (sub_el U0 El0).
  Local Notation sub_path := (sub_path U0 El0).
  Local Notation elv_sub_el := (elv_sub_el U0 El0).
  Local Notation elv_sub_path := (elv_sub_path U0 El0).
  Local Notation sub_el_agree := (sub_el_agree U0 El0).
  Local Notation sub_path_agree := (sub_path_agree U0 El0).
  Local Notation sub_fibre := (sub_fibre U0 El0).
  Local Notation holds_at := (holds_at U0 El0 cofc El_cofc).
  Local Notation genel_l := (genel_l U0 El0 cofc El_cofc).
  Local Notation genel_r := (genel_r U0 El0 cofc El_cofc).
  Local Notation isnaturalel_l := (isnaturalel_l U0 El0 cofc El_cofc).
  Local Notation isnaturalel_r := (isnaturalel_r U0 El0 cofc El_cofc).
  Local Notation genel_l_path := (genel_l_path U0 El0 cofc El_cofc).
  Local Notation genel_r_path := (genel_r_path U0 El0 cofc El_cofc).
  Local Notation genel_l_restrict := (genel_l_restrict U0 El0 cofc El_cofc).
  Local Notation genel_r_restrict := (genel_r_restrict U0 El0 cofc El_cofc).
  Local Notation jl_el := (jl_el U0 El0 cofc El_cofc).
  Local Notation jl_path := (jl_path U0 El0 cofc El_cofc).
  Local Notation jr_el := (jr_el U0 El0 cofc El_cofc).
  Local Notation jr_path := (jr_path U0 El0 cofc El_cofc).
  Local Notation StrsAgree := (StrsAgree U0 El0 cofc El_cofc).
  Local Notation join_el := (join_el U0 El0 cofc El_cofc).
  Local Notation join_path := (join_path U0 El0 cofc El_cofc).
  Local Notation join_el_l := (join_el_l U0 El0 cofc El_cofc).
  Local Notation join_el_r := (join_el_r U0 El0 cofc El_cofc).
  Local Notation join_path_l := (join_path_l U0 El0 cofc El_cofc).
  Local Notation join_path_r := (join_path_r U0 El0 cofc El_cofc).

  (** * 1. The fields of the join *)

  Lemma join_el_agree {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))}
    {w : CpshMap U0 El0 T Y}
    (E1 : EquivStr (subw (rl S S') w)) (E2 : EquivStr (subw (rr S S') w)) {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω)
    : PAgree (A := T) a (join_el E1 E2 x xn ψ b a ω e).
  Proof.
    unfold join_el. destruct (orb_case _ _ (cof_holds _ (x (cube n) (cat_id _))));
      apply sub_el_agree.
  Qed.

  Lemma join_path_agree {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))}
    {w : CpshMap U0 El0 T Y}
    (E1 : EquivStr (subw (rl S S') w)) (E2 : EquivStr (subw (rr S S') w)) {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω)
    : PAgree (A := Y) ω (join_path E1 E2 x xn ψ b a ω e).
  Proof.
    unfold join_path. destruct (orb_case _ _ (cof_holds _ (x (cube n) (cat_id _))));
      apply sub_path_agree.
  Qed.

  Lemma join_fibre {c : cart_cube} {S S' : DSieve c} {T Y : CodePsh U0 El0 (elements (Th c S S'))}
    {w : CpshMap U0 El0 T Y}
    (E1 : EquivStr (subw (rl S S') w)) (E2 : EquivStr (subw (rr S S') w)) {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω)
    : IsFibrePath w b (join_el E1 E2 x xn ψ b a ω e) (join_path E1 E2 x xn ψ b a ω e).
  Proof.
    unfold join_el, join_path. destruct (orb_case _ _ (cof_holds _ (x (cube n) (cat_id _))));
      apply sub_fibre.
  Qed.

  Lemma join_el_uniform {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))}
    {w : CpshMap U0 El0 T Y}
    {E1 : EquivStr (subw (rl S S') w)} {E2 : EquivStr (subw (rr S S') w)} (ag : StrsAgree E1 E2)
    {j n : nat} (h : hom (cube j) (cube n)) (x : GenEl (Γ := Th c S S') (cube n))
    (xn : IsNaturalEl x) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω)
    (b' : PFam Y (genel_restrict h x) (ds_top (cube j)))
    (a' : PFam T (genel_restrict h x) (ds_pull ψ h))
    (ω' : Tube Y (wk (genel_restrict h x)) (ds_pull ψ h)) (e' : IsFibrePath w b' a' ω')
    (pb : forall m f hb hb', b'.1 m f hb' = b.1 m (cat_comp f h) hb)
    (pa : forall m f ha ha', a'.1 m f ha' = a.1 m (cat_comp f h) ha)
    (pω : forall m f hw hw', elv (ω'.1 m f hw') = elv (ω.1 m (cat_comp f (cube_lift h)) hw))
    (m : cart_cube) (f : hom m (cube j)) (hb : ds_holds (ds_top (cube n)) (cat_comp f h))
    (hb' : ds_holds (ds_top (cube j)) f)
    : (join_el E1 E2 (genel_restrict h x) (isnaturalel_restrict h xn) (ds_pull ψ h) b' a' ω' e').1
        m f hb'
      = (join_el E1 E2 x xn ψ b a ω e).1 m (cat_comp f h) hb.
  Proof.
    apply elv_inj. destruct (orb_case _ _ (cof_holds _ (x (cube n) (cat_id _)))) as [p|p].
    - pose (p2 := holds_at xn p (cube j) (cat_comp (cat_id _) h)
                  : ds_holds S (genel_restrict h x (cube j) (cat_id _)).1).
      refine (ap (fun t => elv (t.1 m f hb')) (join_el_l ag _ _ p2 _ b' a' ω' e') @ _).
      refine (_ @ ap (fun t => elv (t.1 m (cat_comp f h) hb)) (join_el_l ag x xn p ψ b a ω e)^).
      refine (elv_sub_el _ _ _ _ _ _ _ _ _ _ m f hb' @ _
              @ (elv_sub_el _ _ _ _ _ _ _ _ _ _ m (cat_comp f h) hb)^).
      refine (eqv_el_uniform_elv _ h _ _ ψ _ _ _ _ _
        (genel_l_restrict h xn p p2) _ _ _ _ _ _ _ _ m f hb hb').
      + intros m0 f0 h0 h0'.
        exact (elv_pfam_line U0 El0 _ _ m0 f0 h0' @ ap elv (pb m0 f0 h0 h0')
               @ (elv_pfam_line U0 El0 _ _ m0 (cat_comp f0 h) h0)^).
      + intros m0 f0 h0 h0'.
        exact (elv_pfam_line U0 El0 _ _ m0 f0 h0' @ ap elv (pa m0 f0 h0 h0')
               @ (elv_pfam_line U0 El0 _ _ m0 (cat_comp f0 h) h0)^).
      + intros m0 f0 h0 h0'.
        exact (elv_tube_line _ _ m0 f0 h0' @ pω m0 f0 h0 h0'
               @ (elv_tube_line _ _ m0 (cat_comp f0 (cube_lift h)) h0)^).
    - pose (p2 := holds_at xn p (cube j) (cat_comp (cat_id _) h)
                  : ds_holds S' (genel_restrict h x (cube j) (cat_id _)).1).
      refine (ap (fun t => elv (t.1 m f hb')) (join_el_r ag _ _ p2 _ b' a' ω' e') @ _).
      refine (_ @ ap (fun t => elv (t.1 m (cat_comp f h) hb)) (join_el_r ag x xn p ψ b a ω e)^).
      refine (elv_sub_el _ _ _ _ _ _ _ _ _ _ m f hb' @ _
              @ (elv_sub_el _ _ _ _ _ _ _ _ _ _ m (cat_comp f h) hb)^).
      refine (eqv_el_uniform_elv _ h _ _ ψ _ _ _ _ _
        (genel_r_restrict h xn p p2) _ _ _ _ _ _ _ _ m f hb hb').
      + intros m0 f0 h0 h0'.
        exact (elv_pfam_line U0 El0 _ _ m0 f0 h0' @ ap elv (pb m0 f0 h0 h0')
               @ (elv_pfam_line U0 El0 _ _ m0 (cat_comp f0 h) h0)^).
      + intros m0 f0 h0 h0'.
        exact (elv_pfam_line U0 El0 _ _ m0 f0 h0' @ ap elv (pa m0 f0 h0 h0')
               @ (elv_pfam_line U0 El0 _ _ m0 (cat_comp f0 h) h0)^).
      + intros m0 f0 h0 h0'.
        exact (elv_tube_line _ _ m0 f0 h0' @ pω m0 f0 h0 h0'
               @ (elv_tube_line _ _ m0 (cat_comp f0 (cube_lift h)) h0)^).
  Qed.

  Lemma join_path_uniform {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))}
    {w : CpshMap U0 El0 T Y}
    {E1 : EquivStr (subw (rl S S') w)} {E2 : EquivStr (subw (rr S S') w)} (ag : StrsAgree E1 E2)
    {j n : nat} (h : hom (cube j) (cube n)) (x : GenEl (Γ := Th c S S') (cube n))
    (xn : IsNaturalEl x) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω)
    (b' : PFam Y (genel_restrict h x) (ds_top (cube j)))
    (a' : PFam T (genel_restrict h x) (ds_pull ψ h))
    (ω' : Tube Y (wk (genel_restrict h x)) (ds_pull ψ h)) (e' : IsFibrePath w b' a' ω')
    (pb : forall m f hb hb', b'.1 m f hb' = b.1 m (cat_comp f h) hb)
    (pa : forall m f ha ha', a'.1 m f ha' = a.1 m (cat_comp f h) ha)
    (pω : forall m f hw hw', elv (ω'.1 m f hw') = elv (ω.1 m (cat_comp f (cube_lift h)) hw))
    (m : cart_cube) (f : hom m (cube j.+1))
    (hw : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) (cat_comp f (cube_lift h)))
    (hw' : ds_holds (ds_pull (ds_top (cube j)) (cube_wk j)) f)
    : elv ((join_path E1 E2 (genel_restrict h x) (isnaturalel_restrict h xn)
      (ds_pull ψ h) b' a' ω' e').1
        m f hw')
      = elv ((join_path E1 E2 x xn ψ b a ω e).1 m (cat_comp f (cube_lift h)) hw).
  Proof.
    destruct (orb_case _ _ (cof_holds _ (x (cube n) (cat_id _)))) as [p|p].
    - pose (p2 := holds_at xn p (cube j) (cat_comp (cat_id _) h)
                  : ds_holds S (genel_restrict h x (cube j) (cat_id _)).1).
      refine (ap (fun t => elv (t.1 m f hw')) (join_path_l ag _ _ p2 _ b' a' ω' e') @ _).
      refine (_ @ ap (fun t => elv (t.1 m (cat_comp f (cube_lift h)) hw))
        (join_path_l ag x xn p ψ b a ω e)^).
      refine (elv_sub_path _ _ _ _ _ _ _ _ _ _ m f hw' @ _
              @ (elv_sub_path _ _ _ _ _ _ _ _ _ _ m (cat_comp f (cube_lift h)) hw)^).
      refine (eqv_path_uniform_elv _ h _ _ ψ _ _ _ _ _
        (genel_l_restrict h xn p p2) _ _ _ _ _ _ _ _ m f hw hw').
      + intros m0 f0 h0 h0'.
        exact (elv_pfam_line U0 El0 _ _ m0 f0 h0' @ ap elv (pb m0 f0 h0 h0')
               @ (elv_pfam_line U0 El0 _ _ m0 (cat_comp f0 h) h0)^).
      + intros m0 f0 h0 h0'.
        exact (elv_pfam_line U0 El0 _ _ m0 f0 h0' @ ap elv (pa m0 f0 h0 h0')
               @ (elv_pfam_line U0 El0 _ _ m0 (cat_comp f0 h) h0)^).
      + intros m0 f0 h0 h0'.
        exact (elv_tube_line _ _ m0 f0 h0' @ pω m0 f0 h0 h0'
               @ (elv_tube_line _ _ m0 (cat_comp f0 (cube_lift h)) h0)^).
    - pose (p2 := holds_at xn p (cube j) (cat_comp (cat_id _) h)
                  : ds_holds S' (genel_restrict h x (cube j) (cat_id _)).1).
      refine (ap (fun t => elv (t.1 m f hw')) (join_path_r ag _ _ p2 _ b' a' ω' e') @ _).
      refine (_ @ ap (fun t => elv (t.1 m (cat_comp f (cube_lift h)) hw))
        (join_path_r ag x xn p ψ b a ω e)^).
      refine (elv_sub_path _ _ _ _ _ _ _ _ _ _ m f hw' @ _
              @ (elv_sub_path _ _ _ _ _ _ _ _ _ _ m (cat_comp f (cube_lift h)) hw)^).
      refine (eqv_path_uniform_elv _ h _ _ ψ _ _ _ _ _
        (genel_r_restrict h xn p p2) _ _ _ _ _ _ _ _ m f hw hw').
      + intros m0 f0 h0 h0'.
        exact (elv_pfam_line U0 El0 _ _ m0 f0 h0' @ ap elv (pb m0 f0 h0 h0')
               @ (elv_pfam_line U0 El0 _ _ m0 (cat_comp f0 h) h0)^).
      + intros m0 f0 h0 h0'.
        exact (elv_pfam_line U0 El0 _ _ m0 f0 h0' @ ap elv (pa m0 f0 h0 h0')
               @ (elv_pfam_line U0 El0 _ _ m0 (cat_comp f0 h) h0)^).
      + intros m0 f0 h0 h0'.
        exact (elv_tube_line _ _ m0 f0 h0' @ pω m0 f0 h0 h0'
               @ (elv_tube_line _ _ m0 (cat_comp f0 (cube_lift h)) h0)^).
  Qed.

  (** * 2. The joined structure *)

  (** The joined equivalence structure of [w] over [y c, S ∨ S']. *)
  Definition equivstr_join {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))}
    {w : CpshMap U0 El0 T Y}
    (E1 : EquivStr (subw (rl S S') w)) (E2 : EquivStr (subw (rr S S') w))
    (ag : StrsAgree E1 E2) : EquivStr w
    := {| eqv_el := fun n x xn ψ b a ω e => join_el E1 E2 x xn ψ b a ω e ;
          eqv_path := fun n x xn ψ b a ω e => join_path E1 E2 x xn ψ b a ω e ;
          eqv_el_agree := fun n x xn ψ b a ω e => join_el_agree E1 E2 x xn ψ b a ω e ;
          eqv_path_agree := fun n x xn ψ b a ω e => join_path_agree E1 E2 x xn ψ b a ω e ;
          eqv_path_fibre := fun n x xn ψ b a ω e => join_fibre E1 E2 x xn ψ b a ω e ;
          eqv_el_uniform := fun j n h x xn ψ b a ω e b' a' ω' e' pb pa pω
            => join_el_uniform ag h x xn ψ b a ω e b' a' ω' e' pb pa pω ;
          eqv_path_uniform := fun j n h x xn ψ b a ω e b' a' ω' e' pb pa pω
            => join_path_uniform ag h x xn ψ b a ω e b' a' ω' e' pb pa pω |}.

  (** Where [S] holds at the centre of [x], its extension is that of
      [E1], read over [x]. *)
  Example equivstr_join_el_l {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))}
    {w : CpshMap U0 El0 T Y}
    (E1 : EquivStr (subw (rl S S') w)) (E2 : EquivStr (subw (rr S S') w))
    (ag : StrsAgree E1 E2) {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x)
    (p : ds_holds S (x (cube n) (cat_id _)).1) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω)
    : eqv_el (equivstr_join E1 E2 ag) x xn ψ b a ω e = jl_el E1 x xn p ψ b a ω e
    := join_el_l ag x xn p ψ b a ω e.

  Example equivstr_join_path_r {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))}
    {w : CpshMap U0 El0 T Y}
    (E1 : EquivStr (subw (rl S S') w)) (E2 : EquivStr (subw (rr S S') w))
    (ag : StrsAgree E1 E2) {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x)
    (p : ds_holds S' (x (cube n) (cat_id _)).1) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω)
    : eqv_path (equivstr_join E1 E2 ag) x xn ψ b a ω e = jr_path E2 x xn p ψ b a ω e
    := join_path_r ag x xn p ψ b a ω e.

End EquivStrJoin.
