(** Equivalence structures read along a substitution. An equivalence
    structure of [w] restricted along [σ : Δ' → Δ] gives, over any
    generalised element [x] of [Δ] that is [σ ∘ x'] up to a path, an
    extension and a fibre path for [w] itself, with the same values as
    those of the structure at [x']. Its values are compared as pairs of
    a code and an element ([KanPiApp.elv]), so the uniformity of a
    structure holds also for inputs over an element equal, not
    identical, to a restriction.

    Original over GlueEquivStr and KanSubst, for the join of equivalence
    structures over a disjunction ([EquivStrJoin]), which Angiuli,
    Brunerie, Coquand, Harper, Hou and Licata, "Syntax and models of
    Cartesian cubical type theory", MSCS 31(4) (2021), section 2.12,
    page 450, use without stating it.

    Contents:
    1. Uniformity by values
    2. A structure read along a substitution

    Layer: TypeTheory.
    Dependencies: GlueEquivStr, KanSubst, FibDecodeComp, KanPiApp,
    KanStructure, KanFamily, PresheafPartialMap, PresheafTypes,
    CubeCofibration, CubeSieve, CartesianCube; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanSubst KanPiApp FibDecodeComp PresheafPartialMap GlueEquivStr.

Section EquivStrSubst.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation elv := (elv (U := U0) (El := El0)).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (** * 1. Uniformity by values *)

  (** A tube carried along a path of generalised elements keeps its
      values. *)
  Lemma elv_tube_line {Θ : Psh} {C : CodePsh U0 El0 (elements Θ)} {n : nat}
    {x x' : GenEl (Γ := Θ) (cube n)} (P : x = x') {ψ : DSieve (cube n)} (t : Tube C (wk x) ψ)
    (m : cart_cube) (f : hom m (cube (S n))) (h : ds_holds (ds_pull ψ (cube_wk n)) f)
    : elv ((transport (fun z => Tube C (wk z) ψ) P t).1 m f h) = elv (t.1 m f h).
  Proof. destruct P. reflexivity. Qed.

  (** [eqv_el_uniform] for inputs over any [x2] equal to [x ∘ h], with
      their values related as values. *)
  Lemma eqv_el_uniform_elv {Δ : Psh} {X Y : CodePsh U0 El0 (elements Δ)} {w : CpshMap U0 El0 X Y}
    (E : EquivStr w) {j n : nat} (h : hom (cube j) (cube n)) (x : GenEl (cube n))
    (xn : IsNaturalEl x) (ψ : DSieve (cube n)) (b : PFam Y x (ds_top (cube n)))
    (a : PFam X x ψ) (ω : Tube Y (wk x) ψ) (e : IsFibrePath w b a ω)
    (x2 : GenEl (cube j)) (Q : genel_restrict h x = x2) (x2n : IsNaturalEl x2)
    (b2 : PFam Y x2 (ds_top (cube j))) (a2 : PFam X x2 (ds_pull ψ h))
    (ω2 : Tube Y (wk x2) (ds_pull ψ h)) (e2 : IsFibrePath w b2 a2 ω2)
    (pb : forall m f hb hb', elv (b2.1 m f hb') = elv (b.1 m (cat_comp f h) hb))
    (pa : forall m f ha ha', elv (a2.1 m f ha') = elv (a.1 m (cat_comp f h) ha))
    (pω : forall m f hw hw', elv (ω2.1 m f hw') = elv (ω.1 m (cat_comp f (cube_lift h)) hw))
    (m : cart_cube) (f : hom m (cube j)) (hb : ds_holds (ds_top (cube n)) (cat_comp f h))
    (hb' : ds_holds (ds_top (cube j)) f)
    : elv ((eqv_el E x2 x2n (ds_pull ψ h) b2 a2 ω2 e2).1 m f hb')
      = elv ((eqv_el E x xn ψ b a ω e).1 m (cat_comp f h) hb).
  Proof.
    destruct Q. refine (ap (fun t => elv (t.1 m f hb'))
                          (eqv_el_congr E _ x2n (isnaturalel_restrict h xn) _ b2 a2 ω2 e2) @ _).
    apply ap. refine (eqv_el_uniform E h x xn ψ b a ω e b2 a2 ω2 e2 _ _ pω m f hb hb').
    - intros m0 f0 h0 h0'. exact (elv_inj (pb m0 f0 h0 h0')).
    - intros m0 f0 h0 h0'. exact (elv_inj (pa m0 f0 h0 h0')).
  Qed.

  Lemma eqv_path_uniform_elv {Δ : Psh} {X Y : CodePsh U0 El0 (elements Δ)}
    {w : CpshMap U0 El0 X Y} (E : EquivStr w) {j n : nat} (h : hom (cube j) (cube n))
    (x : GenEl (cube n)) (xn : IsNaturalEl x) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam X x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω)
    (x2 : GenEl (cube j)) (Q : genel_restrict h x = x2) (x2n : IsNaturalEl x2)
    (b2 : PFam Y x2 (ds_top (cube j))) (a2 : PFam X x2 (ds_pull ψ h))
    (ω2 : Tube Y (wk x2) (ds_pull ψ h)) (e2 : IsFibrePath w b2 a2 ω2)
    (pb : forall m f hb hb', elv (b2.1 m f hb') = elv (b.1 m (cat_comp f h) hb))
    (pa : forall m f ha ha', elv (a2.1 m f ha') = elv (a.1 m (cat_comp f h) ha))
    (pω : forall m f hw hw', elv (ω2.1 m f hw') = elv (ω.1 m (cat_comp f (cube_lift h)) hw))
    (m : cart_cube) (f : hom m (cube (S j)))
    (hw : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) (cat_comp f (cube_lift h)))
    (hw' : ds_holds (ds_pull (ds_top (cube j)) (cube_wk j)) f)
    : elv ((eqv_path E x2 x2n (ds_pull ψ h) b2 a2 ω2 e2).1 m f hw')
      = elv ((eqv_path E x xn ψ b a ω e).1 m (cat_comp f (cube_lift h)) hw).
  Proof.
    destruct Q. refine (ap (fun t => elv (t.1 m f hw'))
                          (eqv_path_congr E _ x2n (isnaturalel_restrict h xn) _ b2 a2 ω2 e2) @ _).
    refine (eqv_path_uniform E h x xn ψ b a ω e b2 a2 ω2 e2 _ _ pω m f hw hw').
    - intros m0 f0 h0 h0'. exact (elv_inj (pb m0 f0 h0 h0')).
    - intros m0 f0 h0 h0'. exact (elv_inj (pa m0 f0 h0 h0')).
  Qed.

  (** * 2. A structure read along a substitution *)

  Local Notation sub σ A := (psh_ty_mor U0 El0 cart_cube σ A).
  Local Notation subw σ w := (cpshmap_pre U0 El0 (elements_on_nattrans σ) w).

  (** Inputs over [x] read over [x'], where [σ ∘ x' = x]. *)
  Lemma fibre_pull {Δ Δ' : Psh} (σ : NatTrans Δ' Δ) {X Y : CodePsh U0 El0 (elements Δ)}
    (w : CpshMap U0 El0 X Y) {n : nat} {x' : GenEl (Γ := Δ') (cube n)} {x : GenEl (cube n)}
    (P : genel_push σ x' = x) {ψ : DSieve (cube n)} (b : PFam Y x (ds_top (cube n)))
    (a : PFam X x ψ) (ω : Tube Y (wk x) ψ) (e : IsFibrePath w b a ω)
    : IsFibrePath (subw σ w) (pfam_pull σ Y (transport (fun z => PFam Y z _) P^ b))
        (pfam_pull σ X (transport (fun z => PFam X z ψ) P^ a))
        (pfam_pull σ Y (transport (fun z => Tube Y (wk z) ψ) P^ ω)).
  Proof. destruct P. exact e. Qed.

  (** The extension of [E'], over [x'], read over [x]. *)
  Definition sub_el {Δ Δ' : Psh} (σ : NatTrans Δ' Δ) {X Y : CodePsh U0 El0 (elements Δ)}
    {w : CpshMap U0 El0 X Y} (E' : EquivStr (subw σ w)) {n : nat}
    (x' : GenEl (Γ := Δ') (cube n)) (x'n : IsNaturalEl x') {x : GenEl (cube n)}
    (P : genel_push σ x' = x) (ψ : DSieve (cube n)) (b : PFam Y x (ds_top (cube n)))
    (a : PFam X x ψ) (ω : Tube Y (wk x) ψ) (e : IsFibrePath w b a ω)
    : PFam X x (ds_top (cube n))
    := transport (fun z => PFam X z _) P
         (pfam_push σ X x'n
            (eqv_el E' x' x'n ψ _ _ _ (fibre_pull σ w P b a ω e))).

  Definition sub_path {Δ Δ' : Psh} (σ : NatTrans Δ' Δ) {X Y : CodePsh U0 El0 (elements Δ)}
    {w : CpshMap U0 El0 X Y} (E' : EquivStr (subw σ w)) {n : nat}
    (x' : GenEl (Γ := Δ') (cube n)) (x'n : IsNaturalEl x') {x : GenEl (cube n)}
    (P : genel_push σ x' = x) (ψ : DSieve (cube n)) (b : PFam Y x (ds_top (cube n)))
    (a : PFam X x ψ) (ω : Tube Y (wk x) ψ) (e : IsFibrePath w b a ω)
    : Tube Y (wk x) (ds_top (cube n))
    := transport (fun z => Tube Y (wk z) _) P
         (pfam_push σ Y (isnaturalel_restrict (cube_wk n) x'n)
            (eqv_path E' x' x'n ψ _ _ _ (fibre_pull σ w P b a ω e))).

  (** Along the identity path, the extension is that of [E'] at [x']. *)
  Example sub_el_idpath {Δ Δ' : Psh} (σ : NatTrans Δ' Δ) {X Y : CodePsh U0 El0 (elements Δ)}
    {w : CpshMap U0 El0 X Y} (E' : EquivStr (subw σ w)) {n : nat}
    (x' : GenEl (Γ := Δ') (cube n)) (x'n : IsNaturalEl x') (ψ : DSieve (cube n))
    (b : PFam Y (genel_push σ x') (ds_top (cube n))) (a : PFam X (genel_push σ x') ψ)
    (ω : Tube Y (wk (genel_push σ x')) ψ) (e : IsFibrePath w b a ω)
    : sub_el σ E' x' x'n idpath ψ b a ω e
      = pfam_push σ X x'n (eqv_el E' x' x'n ψ _ _ _ (fibre_pull σ w idpath b a ω e))
    := idpath.

  Lemma elv_sub_el {Δ Δ' : Psh} (σ : NatTrans Δ' Δ) {X Y : CodePsh U0 El0 (elements Δ)}
    {w : CpshMap U0 El0 X Y} (E' : EquivStr (subw σ w)) {n : nat}
    (x' : GenEl (Γ := Δ') (cube n)) (x'n : IsNaturalEl x') {x : GenEl (cube n)}
    (P : genel_push σ x' = x) (ψ : DSieve (cube n)) (b : PFam Y x (ds_top (cube n)))
    (a : PFam X x ψ) (ω : Tube Y (wk x) ψ) (e : IsFibrePath w b a ω)
    (m : cart_cube) (f : hom m (cube n)) (u : ds_holds (ds_top (cube n)) f)
    : elv ((sub_el σ E' x' x'n P ψ b a ω e).1 m f u)
      = elv ((eqv_el E' x' x'n ψ _ _ _ (fibre_pull σ w P b a ω e)).1 m f u).
  Proof. exact (elv_pfam_line U0 El0 P _ m f u). Qed.

  Lemma elv_sub_path {Δ Δ' : Psh} (σ : NatTrans Δ' Δ) {X Y : CodePsh U0 El0 (elements Δ)}
    {w : CpshMap U0 El0 X Y} (E' : EquivStr (subw σ w)) {n : nat}
    (x' : GenEl (Γ := Δ') (cube n)) (x'n : IsNaturalEl x') {x : GenEl (cube n)}
    (P : genel_push σ x' = x) (ψ : DSieve (cube n)) (b : PFam Y x (ds_top (cube n)))
    (a : PFam X x ψ) (ω : Tube Y (wk x) ψ) (e : IsFibrePath w b a ω)
    (m : cart_cube) (f : hom m (cube (S n)))
    (u : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) f)
    : elv ((sub_path σ E' x' x'n P ψ b a ω e).1 m f u)
      = elv ((eqv_path E' x' x'n ψ _ _ _ (fibre_pull σ w P b a ω e)).1 m f u).
  Proof. exact (elv_tube_line P _ m f u). Qed.

  Lemma sub_el_agree {Δ Δ' : Psh} (σ : NatTrans Δ' Δ) {X Y : CodePsh U0 El0 (elements Δ)}
    {w : CpshMap U0 El0 X Y} (E' : EquivStr (subw σ w)) {n : nat}
    (x' : GenEl (Γ := Δ') (cube n)) (x'n : IsNaturalEl x') {x : GenEl (cube n)}
    (P : genel_push σ x' = x) (ψ : DSieve (cube n)) (b : PFam Y x (ds_top (cube n)))
    (a : PFam X x ψ) (ω : Tube Y (wk x) ψ) (e : IsFibrePath w b a ω)
    : PAgree (A := X) a (sub_el σ E' x' x'n P ψ b a ω e).
  Proof.
    destruct P. intros m f h h'. exact (eqv_el_agree E' x' x'n ψ _ _ _
      (fibre_pull σ w idpath b a ω e) m f h h').
  Qed.

  Lemma sub_path_agree {Δ Δ' : Psh} (σ : NatTrans Δ' Δ) {X Y : CodePsh U0 El0 (elements Δ)}
    {w : CpshMap U0 El0 X Y} (E' : EquivStr (subw σ w)) {n : nat}
    (x' : GenEl (Γ := Δ') (cube n)) (x'n : IsNaturalEl x') {x : GenEl (cube n)}
    (P : genel_push σ x' = x) (ψ : DSieve (cube n)) (b : PFam Y x (ds_top (cube n)))
    (a : PFam X x ψ) (ω : Tube Y (wk x) ψ) (e : IsFibrePath w b a ω)
    : PAgree (A := Y) ω (sub_path σ E' x' x'n P ψ b a ω e).
  Proof.
    destruct P. intros m f h h'. exact (eqv_path_agree E' x' x'n ψ _ _ _
      (fibre_pull σ w idpath b a ω e) m f h h').
  Qed.

  Lemma sub_fibre {Δ Δ' : Psh} (σ : NatTrans Δ' Δ) {X Y : CodePsh U0 El0 (elements Δ)}
    {w : CpshMap U0 El0 X Y} (E' : EquivStr (subw σ w)) {n : nat}
    (x' : GenEl (Γ := Δ') (cube n)) (x'n : IsNaturalEl x') {x : GenEl (cube n)}
    (P : genel_push σ x' = x) (ψ : DSieve (cube n)) (b : PFam Y x (ds_top (cube n)))
    (a : PFam X x ψ) (ω : Tube Y (wk x) ψ) (e : IsFibrePath w b a ω)
    : IsFibrePath w b (sub_el σ E' x' x'n P ψ b a ω e) (sub_path σ E' x' x'n P ψ b a ω e).
  Proof.
    destruct P. pose (e' := eqv_path_fibre E' x' x'n ψ _ _ _ (fibre_pull σ w idpath b a ω e)).
    exact (fun m f h q => fst e' m f h q, fun m f h q => snd e' m f h q).
  Qed.

End EquivStrSubst.
