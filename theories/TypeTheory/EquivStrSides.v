(** The two sides of a disjunction of sieves. Over the restriction
    [y c, S ∨ S'] of a cube, a natural generalised element [x] at whose
    centre [S] holds is, at every point, a point of [y c, S]
    ([genel_l]), and likewise for [S']. An equivalence structure of a
    map [w] restricted to [y c, S] is read over such an [x] through it
    ([jl_el], [jl_path]), and one restricted to [y c, S'] likewise; the
    join takes the first where [S] holds at the centre, else the second
    ([join_el], [join_path]). Where the two agree on both sieves
    ([StrsAgree]), the join is either of them wherever it holds.

    Original over EquivStrSubst and CpshMapJoin, for the composite of
    the universe of Angiuli, Brunerie, Coquand, Harper, Hou and Licata,
    "Syntax and models of Cartesian cubical type theory", MSCS 31(4)
    (2021), section 2.12, page 450, which glues on [α] and on [r = r'].

    Contents:
    1. Points of a disjunction
    2. The two structures and their join

    Layer: TypeTheory.
    Dependencies: EquivStrSubst, CpshMapJoin, UnivCompType, UnivPartial,
    KanJoin, KanSubst, GlueEquivStr, KanFamily, PresheafPartialMap,
    PresheafCofType, PresheafTypes, CubeCofibration, CubeSieve,
    CartesianCube; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements, Yoneda; Hierarchy Lattice; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Lattice.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCwF PresheafCofType KanFamily KanStructure KanSubst KanPiApp KanJoin
  PresheafPartialMap GlueEquivStr UnivPartial UnivCompType CpshMapJoin EquivStrSubst.

Section EquivStrSides.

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

  (** * 1. Points of a disjunction *)

  (** Where a sieve holds at the centre of a natural [x], it holds at
      every point of [x]. *)
  Lemma holds_at {c : cart_cube} {S S' : DSieve c} {R : DSieve c} {k : cart_cube}
    {x : GenEl (Γ := Th c S S') k} (xn : IsNaturalEl x)
    (p : ds_holds R (x k (cat_id k)).1) (m : cart_cube) (f : hom m k) : ds_holds R (x m f).1.
  Proof.
    exact (holds_mor U0 El0 cofc El_cofc f (xn k m f (cat_id k) @ ap (x m) (id_right f)) p).
  Qed.

  (** [x] as a generalised element of [y c, S], where [S] holds at its
      centre. *)
  Definition genel_l {c : cart_cube} {S S' : DSieve c} {k : cart_cube}
    {x : GenEl (Γ := Th c S S') k} (xn : IsNaturalEl x)
    (p : ds_holds S (x k (cat_id k)).1) : GenEl (Γ := Restr (y c) (ds_cof S)) k
    := fun m f => cof_point S (x m f).1 (holds_at xn p m f).

  Definition genel_r {c : cart_cube} {S S' : DSieve c} {k : cart_cube}
    {x : GenEl (Γ := Th c S S') k} (xn : IsNaturalEl x)
    (p : ds_holds S' (x k (cat_id k)).1) : GenEl (Γ := Restr (y c) (ds_cof S')) k
    := fun m f => cof_point S' (x m f).1 (holds_at xn p m f).

  Example genel_l_map {c : cart_cube} {S S' : DSieve c} {k : cart_cube}
    {x : GenEl (Γ := Th c S S') k} (xn : IsNaturalEl x)
    (p : ds_holds S (x k (cat_id k)).1) (m : cart_cube) (f : hom m k)
    : (genel_l xn p m f).1 = (x m f).1 := idpath.

  Lemma isnaturalel_l {c : cart_cube} {S S' : DSieve c} {k : cart_cube}
    {x : GenEl (Γ := Th c S S') k} (xn : IsNaturalEl x)
    (p : ds_holds S (x k (cat_id k)).1) : IsNaturalEl (genel_l xn p).
  Proof. intros m k0 g f. apply path_sigma_hprop. exact (ap pr1 (xn m k0 g f)). Qed.

  Lemma isnaturalel_r {c : cart_cube} {S S' : DSieve c} {k : cart_cube}
    {x : GenEl (Γ := Th c S S') k} (xn : IsNaturalEl x)
    (p : ds_holds S' (x k (cat_id k)).1) : IsNaturalEl (genel_r xn p).
  Proof. intros m k0 g f. apply path_sigma_hprop. exact (ap pr1 (xn m k0 g f)). Qed.

  Lemma genel_l_path {c : cart_cube} {S S' : DSieve c} {k : cart_cube}
    {x : GenEl (Γ := Th c S S') k} (xn : IsNaturalEl x)
    (p : ds_holds S (x k (cat_id k)).1) : genel_push (rl S S') (genel_l xn p) = x.
  Proof.
    apply path_forall; intro m. apply path_forall; intro f.
    exact (path_sigma_hprop (genel_push (rl S S') (genel_l xn p) m f) (x m f) idpath).
  Qed.

  Lemma genel_r_path {c : cart_cube} {S S' : DSieve c} {k : cart_cube}
    {x : GenEl (Γ := Th c S S') k} (xn : IsNaturalEl x)
    (p : ds_holds S' (x k (cat_id k)).1) : genel_push (rr S S') (genel_r xn p) = x.
  Proof.
    apply path_forall; intro m. apply path_forall; intro f.
    exact (path_sigma_hprop (genel_push (rr S S') (genel_r xn p) m f) (x m f) idpath).
  Qed.

  Lemma genel_l_restrict {c : cart_cube} {S S' : DSieve c} {j k : cart_cube} (h : hom j k)
    {x : GenEl (Γ := Th c S S') k}
    (xn : IsNaturalEl x) (p : ds_holds S (x k (cat_id k)).1)
    (p2 : ds_holds S (genel_restrict h x j (cat_id j)).1)
    : genel_restrict h (genel_l xn p) = genel_l (isnaturalel_restrict h xn) p2.
  Proof.
    apply path_forall; intro m. apply path_forall; intro f.
    exact (path_sigma_hprop (genel_restrict h (genel_l xn p) m f)
             (genel_l (isnaturalel_restrict h xn) p2 m f) idpath).
  Qed.

  Lemma genel_r_restrict {c : cart_cube} {S S' : DSieve c} {j k : cart_cube} (h : hom j k)
    {x : GenEl (Γ := Th c S S') k}
    (xn : IsNaturalEl x) (p : ds_holds S' (x k (cat_id k)).1)
    (p2 : ds_holds S' (genel_restrict h x j (cat_id j)).1)
    : genel_restrict h (genel_r xn p) = genel_r (isnaturalel_restrict h xn) p2.
  Proof.
    apply path_forall; intro m. apply path_forall; intro f.
    exact (path_sigma_hprop (genel_restrict h (genel_r xn p) m f)
             (genel_r (isnaturalel_restrict h xn) p2 m f) idpath).
  Qed.

  (** * 2. The two structures and their join *)

  (** The first structure, read over [x] where [S] holds at its centre. *)
  Definition jl_el {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))} {w : CpshMap U0 El0 T Y}
    (E1 : EquivStr (subw (rl S S') w)) {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x)
    (p : ds_holds S (x (cube n) (cat_id _)).1) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω) : PFam T x (ds_top (cube n))
    := sub_el (rl S S') E1 (genel_l xn p) (isnaturalel_l xn p) (genel_l_path xn p) ψ b a ω e.

  Definition jl_path {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))} {w : CpshMap U0 El0 T Y}
    (E1 : EquivStr (subw (rl S S') w)) {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x)
    (p : ds_holds S (x (cube n) (cat_id _)).1) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω) : Tube Y (wk x) (ds_top (cube n))
    := sub_path (rl S S') E1 (genel_l xn p) (isnaturalel_l xn p) (genel_l_path xn p) ψ b a ω e.

  Example jl_el_value {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))} {w : CpshMap U0 El0 T Y}
    (E1 : EquivStr (subw (rl S S') w)) {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x)
    (p : ds_holds S (x (cube n) (cat_id _)).1) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω)
    : jl_el E1 x xn p ψ b a ω e
      = sub_el (rl S S') E1 (genel_l xn p) (isnaturalel_l xn p) (genel_l_path xn p) ψ b a ω e
    := idpath.

  (** The second, where [S'] holds. *)
  Definition jr_el {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))} {w : CpshMap U0 El0 T Y}
    (E2 : EquivStr (subw (rr S S') w)) {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x)
    (p : ds_holds S' (x (cube n) (cat_id _)).1) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω) : PFam T x (ds_top (cube n))
    := sub_el (rr S S') E2 (genel_r xn p) (isnaturalel_r xn p) (genel_r_path xn p) ψ b a ω e.

  Definition jr_path {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))} {w : CpshMap U0 El0 T Y}
    (E2 : EquivStr (subw (rr S S') w)) {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x)
    (p : ds_holds S' (x (cube n) (cat_id _)).1) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω) : Tube Y (wk x) (ds_top (cube n))
    := sub_path (rr S S') E2 (genel_r xn p) (isnaturalel_r xn p) (genel_r_path xn p) ψ b a ω e.

  (** The two structures give the same extension and path where both
      sieves hold. *)
  Definition StrsAgree {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))} {w : CpshMap U0 El0 T Y}
    (E1 : EquivStr (subw (rl S S') w)) (E2 : EquivStr (subw (rr S S') w)) : Type
    := forall (n : nat) (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x)
         (p : ds_holds S (x (cube n) (cat_id _)).1) (p' : ds_holds S' (x (cube n) (cat_id _)).1)
         (ψ : DSieve (cube n)) (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ)
         (ω : Tube Y (wk x) ψ) (e : IsFibrePath w b a ω),
       (jl_el E1 x xn p ψ b a ω e = jr_el E2 x xn p' ψ b a ω e)
       * (jl_path E1 x xn p ψ b a ω e = jr_path E2 x xn p' ψ b a ω e).

  (** The first where [S] holds at the centre of [x], else the second. *)
  Definition join_el {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))} {w : CpshMap U0 El0 T Y}
    (E1 : EquivStr (subw (rl S S') w)) (E2 : EquivStr (subw (rr S S') w)) {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω) : PFam T x (ds_top (cube n))
    := match orb_case _ _ (cof_holds _ (x (cube n) (cat_id _))) with
       | inl p => jl_el E1 x xn p ψ b a ω e
       | inr p => jr_el E2 x xn p ψ b a ω e
       end.

  Definition join_path {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))} {w : CpshMap U0 El0 T Y}
    (E1 : EquivStr (subw (rl S S') w)) (E2 : EquivStr (subw (rr S S') w)) {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω) : Tube Y (wk x) (ds_top (cube n))
    := match orb_case _ _ (cof_holds _ (x (cube n) (cat_id _))) with
       | inl p => jl_path E1 x xn p ψ b a ω e
       | inr p => jr_path E2 x xn p ψ b a ω e
       end.

  Lemma join_el_l {c : cart_cube} {S S' : DSieve c} {T Y : CodePsh U0 El0 (elements (Th c S S'))}
    {w : CpshMap U0 El0 T Y}
    {E1 : EquivStr (subw (rl S S') w)} {E2 : EquivStr (subw (rr S S') w)} (ag : StrsAgree E1 E2)
      {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x)
    (p : ds_holds S (x (cube n) (cat_id _)).1) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω)
    : join_el E1 E2 x xn ψ b a ω e = jl_el E1 x xn p ψ b a ω e.
  Proof.
    unfold join_el. destruct (orb_case _ _ (cof_holds _ (x (cube n) (cat_id _)))) as [p0|p0].
    - destruct (path_ishprop p0 p). reflexivity.
    - exact (fst (ag n x xn p p0 ψ b a ω e))^.
  Qed.

  Lemma join_el_r {c : cart_cube} {S S' : DSieve c} {T Y : CodePsh U0 El0 (elements (Th c S S'))}
    {w : CpshMap U0 El0 T Y}
    {E1 : EquivStr (subw (rl S S') w)} {E2 : EquivStr (subw (rr S S') w)} (ag : StrsAgree E1 E2)
      {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x)
    (p : ds_holds S' (x (cube n) (cat_id _)).1) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω)
    : join_el E1 E2 x xn ψ b a ω e = jr_el E2 x xn p ψ b a ω e.
  Proof.
    unfold join_el. destruct (orb_case _ _ (cof_holds _ (x (cube n) (cat_id _)))) as [p0|p0].
    - exact (fst (ag n x xn p0 p ψ b a ω e)).
    - destruct (path_ishprop p0 p). reflexivity.
  Qed.

  Lemma join_path_l {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))} {w : CpshMap U0 El0 T Y}
    {E1 : EquivStr (subw (rl S S') w)} {E2 : EquivStr (subw (rr S S') w)} (ag : StrsAgree E1 E2)
      {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x)
    (p : ds_holds S (x (cube n) (cat_id _)).1) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω)
    : join_path E1 E2 x xn ψ b a ω e = jl_path E1 x xn p ψ b a ω e.
  Proof.
    unfold join_path. destruct (orb_case _ _ (cof_holds _ (x (cube n) (cat_id _)))) as [p0|p0].
    - destruct (path_ishprop p0 p). reflexivity.
    - exact (snd (ag n x xn p p0 ψ b a ω e))^.
  Qed.

  Lemma join_path_r {c : cart_cube} {S S' : DSieve c}
    {T Y : CodePsh U0 El0 (elements (Th c S S'))} {w : CpshMap U0 El0 T Y}
    {E1 : EquivStr (subw (rl S S') w)} {E2 : EquivStr (subw (rr S S') w)} (ag : StrsAgree E1 E2)
      {n : nat}
    (x : GenEl (Γ := Th c S S') (cube n)) (xn : IsNaturalEl x)
    (p : ds_holds S' (x (cube n) (cat_id _)).1) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam T x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω)
    : join_path E1 E2 x xn ψ b a ω e = jr_path E2 x xn p ψ b a ω e.
  Proof.
    unfold join_path. destruct (orb_case _ _ (cof_holds _ (x (cube n) (cat_id _)))) as [p0|p0].
    - exact (snd (ag n x xn p0 p ψ b a ω e)).
    - destruct (path_ishprop p0 p). reflexivity.
  Qed.

End EquivStrSides.
