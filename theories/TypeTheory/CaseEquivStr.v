(** The equivalence structure of a map by cases. Equivalence structures
    [E b] on the maps [W b] of [TypeTheory/CaseMap] give one on
    [case_map] ([case_equivstr]): along a natural line, which lies on
    the side of its generic point ([KanCase.side_line]), the extension
    and the path are those of that side's structure, the partial
    element moved to the side and the extension moved back
    ([case_eqv_el_value], [case_eqv_path_value]).

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    proof of Theorem 7.3, page 24, where [eq' x i ≜ (λu : [i = 0] →
    eq) ∪ (λu : [i = 1] → idEq)]; [TypeTheory/IntervalSidesMap] is that
    instance. Their [eq] and [idEq] prove [Equiv], contractible fibres
    (Definition 6.7, page 19); here [E b] are equivalence structures
    (Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Definition
    16, pages 20–21), and Quince does not yet relate the two (concept
    map, section 17, Glue types and a univalent universe (c1b)).

    Contents:
    1. The extension and the path
    2. The equivalence structure

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanPiApp PresheafPartialMap GlueEquivStr KanCase CaseMap.

Section CaseEquivStr.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  Context {Δ : Psh} (s : forall c : cart_cube, Δ c -> Bool)
    (s_mor : forall (c d : cart_cube) (u : hom d c) (z : Δ c),
        s d (@fmor _ _ Δ c d u z) = s c z)
    (A B Y : CodePsh U El (elements Δ))
    (W : forall b : Bool, CpshMap U El (side_ty U El A B b) Y)
    (E : forall b : Bool, EquivStr (W b)).

  Local Notation side_ty := (side_ty U El A B).
  Local Notation case_ty := (case_ty U El s s_mor A B).
  Local Notation case_map := (case_map U El s s_mor A B Y W).
  Local Notation to_side := (to_side U El s s_mor A B).
  Local Notation of_side := (of_side U El s s_mor A B).
  Local Notation pfam_to_side := (pfam_to_side U El s s_mor A B).
  Local Notation pfam_of_side := (pfam_of_side U El s s_mor A B).
  Local Notation side_line := (side_line s s_mor).

  (** * 1. The extension and the path *)

  Definition case_eqv_el {n : nat} (x : GenEl (cube n)) (xn : IsNaturalEl x)
    (ψ : DSieve (cube n)) (y : PFam Y x (ds_top (cube n))) (a : PFam case_ty x ψ)
    (ω : Tube Y (wk x) ψ) (e : IsFibrePath case_map y a ω) : PFam case_ty x (ds_top (cube n))
    := pfam_of_side (side_line xn)
         (eqv_el (E _) x xn ψ y (pfam_to_side (side_line xn) a) ω
            (isfibrepath_to_side U El s s_mor A B Y W (side_line xn) y ω e)).

  Definition case_eqv_path {n : nat} (x : GenEl (cube n)) (xn : IsNaturalEl x)
    (ψ : DSieve (cube n)) (y : PFam Y x (ds_top (cube n))) (a : PFam case_ty x ψ)
    (ω : Tube Y (wk x) ψ) (e : IsFibrePath case_map y a ω) : Tube Y (wk x) (ds_top (cube n))
    := eqv_path (E _) x xn ψ y (pfam_to_side (side_line xn) a) ω
         (isfibrepath_to_side U El s s_mor A B Y W (side_line xn) y ω e).

  Example case_eqv_path_def {n : nat} (x : GenEl (cube n)) (xn : IsNaturalEl x)
    (ψ : DSieve (cube n)) (y : PFam Y x (ds_top (cube n))) (a : PFam case_ty x ψ)
    (ω : Tube Y (wk x) ψ) (e : IsFibrePath case_map y a ω)
    : case_eqv_path x xn ψ y a ω e
      = eqv_path (E (s (cube n) (x (cube n) (cat_id _)))) x xn ψ y
          (pfam_to_side (side_line xn) a) ω
          (isfibrepath_to_side U El s s_mor A B Y W (side_line xn) y ω e)
    := idpath.

  (** Along a line on the side [b], by any proof [P] of it. *)
  Lemma case_eqv_value {n : nat} (x : GenEl (cube n)) (xn : IsNaturalEl x)
    (ψ : DSieve (cube n)) (y : PFam Y x (ds_top (cube n))) (a : PFam case_ty x ψ)
    (ω : Tube Y (wk x) ψ) (e : IsFibrePath case_map y a ω) {b : Bool}
    (P : forall (m : cart_cube) (f : hom m (cube n)), s m (x m f) = b)
    : (forall m f h, (case_eqv_el x xn ψ y a ω e).1 m f h
                     = of_side (m; x m f) (P m f)
                         ((eqv_el (E b) x xn ψ y (pfam_to_side P a) ω
                             (isfibrepath_to_side U El s s_mor A B Y W P y ω e)).1 m f h))
      * (case_eqv_path x xn ψ y a ω e
         = eqv_path (E b) x xn ψ y (pfam_to_side P a) ω
             (isfibrepath_to_side U El s s_mor A B Y W P y ω e)).
  Proof.
    pose proof (P _ (cat_id _)) as q. revert P. destruct q. intro P.
    destruct (path_ishprop (side_line xn) P). exact (fun _ _ _ => idpath, idpath).
  Qed.

  (** * 2. The equivalence structure *)

  Definition case_equivstr : EquivStr case_map.
  Proof.
    snapply Build_EquivStr.
    - exact (@case_eqv_el).
    - exact (@case_eqv_path).
    - intros n x xn ψ y a ω e. apply pagree_of_side. exact (eqv_el_agree (E _) x xn ψ y _ ω _).
    - intros n x xn ψ y a ω e. exact (eqv_path_agree (E _) x xn ψ y _ ω _).
    - intros n x xn ψ y a ω e. apply isfibrepath_of_side.
      exact (eqv_path_fibre (E _) x xn ψ y _ ω _).
    - intros j n h x xn ψ y a ω e y' a' ω' e' hy ha hω m f hb hb'.
      refine (fst (case_eqv_value _ _ _ _ _ _ _ (fun m f => side_line xn m (cat_comp f h)))
                m f hb' @ _).
      apply (ap (of_side _ _)).
      refine (eqv_el_uniform (E _) h x xn ψ y _ ω _ y' _ ω' _ hy _ hω m f hb hb').
      intros m' f' h0 h0'. exact (ap (to_side _ _) (ha m' f' h0 h0')).
    - intros j n h x xn ψ y a ω e y' a' ω' e' hy ha hω m f hw hw'.
      refine (ap (fun t => elv (U := U) (El := El) (t.1 m f hw'))
                (snd (case_eqv_value _ _ _ _ _ _ _
                        (fun m f => side_line xn m (cat_comp f h)))) @ _).
      refine (eqv_path_uniform (E _) h x xn ψ y _ ω _ y' _ ω' _ hy _ hω m f hw hw').
      intros m' f' h0 h0'. exact (ap (to_side _ _) (ha m' f' h0 h0')).
  Defined. (* data: the Glue type's Kan structure is computed with it *)

  Example case_equivstr_el {n : nat} (x : GenEl (cube n)) (xn : IsNaturalEl x)
    (ψ : DSieve (cube n)) (y : PFam Y x (ds_top (cube n))) (a : PFam case_ty x ψ)
    (ω : Tube Y (wk x) ψ) (e : IsFibrePath case_map y a ω)
    : eqv_el case_equivstr x xn ψ y a ω e = case_eqv_el x xn ψ y a ω e := idpath.

End CaseEquivStr.
