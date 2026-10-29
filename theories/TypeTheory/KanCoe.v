(** Coercion along a line, for a uniform Kan composition structure on a
    presheaf of codes over a cubical set. A point [v] of [A] over the end
    [z = s] of a line [x] gives a cap on the face [z = s], whose value at a
    map [f] in the face is [v] moved along [f] followed by the projection
    to [[n]], since [f] factors through the end. Filling from that cap
    with the empty tube moves [v] to a family over the whole line: it is
    [v] at the end, it is the cap on the face, and it commutes with
    restriction along every map of cubes, the restricted point being [v]
    moved along the map.

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Theorem 5.12, (5.21), page 13: the composite in [Π] first fills from
    the point [a1] with the empty partial element,
    [f1 := fill e α1 p ⊥ elim∅ a1]; Angiuli, Brunerie, Coquand, Harper,
    Hou and Licata, "Syntax and models of Cartesian cubical type theory",
    MSCS 31(4) (2021), Definition 1, page 431, where the ends are any
    dimension terms.

    Contents:
    1. Empty families
    2. The cap of a point
    3. Coercion

    Layer: TypeTheory.
    Dependencies: KanFill, KanSubst, KanStructure, KanFamily,
    CubeCofibration, CubeSieve, CartesianCube, PresheafTypes; Categories
    Category, Functor, Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanSubst KanFill.

Section KanCoe.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Context {Γ : Psh} (A : CodePsh U El (elements Γ)).

  (** * 1. Empty families *)

  (** The family on a sieve with no members. *)
  Definition pfam_empty {c : cart_cube} (x : GenEl c) {S : DSieve c}
    (hS : forall (m : cart_cube) (f : hom m c), ds_holds S f -> Empty) : PFam A x S
    := (fun m f h => Empty_rec (hS m f h); fun m k g f f' h h' e q => Empty_rec (hS m f h)).

  Lemma pagree_empty {c : cart_cube} {x : GenEl c} {S S' : DSieve c}
    (hS : forall (m : cart_cube) (f : hom m c), ds_holds S f -> Empty) (t : PFam A x S')
    : PAgree (A := A) (pfam_empty x hS) t.
  Proof. intros m f h. destruct (hS m f h). Qed.

  (** The tube on the empty cofibration. *)
  Definition tube_empty {n : nat} (x : GenEl (cube (S n))) : Tube A x (ds_bot (cube n))
    := pfam_empty x (S := ds_pull (ds_bot (cube n)) (cube_wk n))
         (fun m f (h : ds_holds (ds_pull (ds_bot (cube n)) (cube_wk n)) f) => false_ne_true h).

  (** Its sieve has no members. *)
  Example tube_empty_none {n : nat} (m : cart_cube) (f : hom m (cube (S n))) : ds_mem (ds_pull (ds_bot (cube n)) (cube_wk n)) f = false
    := idpath.

  (** * 2. The cap of a point *)

  (** The end [z = s] lies in the face [z = s]. *)
  Lemma cap_inst_holds {n : nat} (s : dim_term n) : ds_holds (cap_sieve n s) (dim_inst n s).
  Proof. apply (snd (ds_holds_eq _ _ _)). destruct s; reflexivity. Qed.

  (** A map in the face [z = s] factors through the end. *)
  Lemma cap_face_factor {n : nat} (s : dim_term n) {m : cart_cube} (f : hom m (cube (S n)))
    (p : ds_holds (cap_sieve n s) f)
    : cat_comp (cat_comp f (cube_wk n)) (dim_inst n s) = f.
  Proof.
    apply path_forall. intros [i|[]]; [reflexivity |].
    exact (dim_subst_comp s f (cube_wk n) @ (fst (ds_holds_eq _ _ f) p)^).
  Qed.

  Section PointCap.

    Context {n : nat} (x : GenEl (Γ := Γ) (cube (S n))) (xn : IsNaturalEl x) (s : dim_term n).

    Definition pt_point {m : cart_cube} (f : hom m (cube (S n))) (p : ds_holds (cap_sieve n s) f)
      : @fmor _ _ Γ (cube n) m (cat_comp f (cube_wk n)) (x (cube n) (dim_inst n s)) = x m f
      := xn _ _ _ _ @ ap (x m) (cap_face_factor s f p).

    (** [f ↦ A (f · wk) v] on the face [z = s]. *)
    Definition pt_cap (v : El (cpsh_ob A (cube n; x (cube n) (dim_inst n s)))) : Cap A x s.
    Proof.
      exists (fun m f p => cpsh_mor A (a := (cube n; x (cube n) (dim_inst n s))) (b := (m; x m f))
                             (cat_comp f (cube_wk n); pt_point f p) v).
      intros m k g f f' h h' e q.
      refine ((cpsh_comp A _ _ v)^ @ _). apply (ap (fun w => cpsh_mor A w v)).
      apply path_elem_mor. exact (assoc g f _ @ ap (fun z => cat_comp z (cube_wk n)) q).
    Defined. (* data: the values are computed with *)

    Example pt_cap_value (v : El (cpsh_ob A (cube n; x (cube n) (dim_inst n s))))
      (m : cart_cube) (f : hom m (cube (S n))) (p : ds_holds (cap_sieve n s) f)
      : (pt_cap v).1 m f p
        = cpsh_mor A (a := (cube n; x (cube n) (dim_inst n s))) (b := (m; x m f))
            (cat_comp f (cube_wk n); pt_point f p) v
      := idpath.

    Lemma pt_cap_end (v : El (cpsh_ob A (cube n; x (cube n) (dim_inst n s))))
      (p : ds_holds (cap_sieve n s) (dim_inst n s))
      : (pt_cap v).1 (cube n) (dim_inst n s) p = v.
    Proof.
      refine (_ @ cpsh_id A _ v). apply (ap (fun w => cpsh_mor A w v)).
      apply path_elem_mor. exact (dim_inst_wk n s).
    Qed.

  End PointCap.

  (** The restricted cap of [v] is the cap of [v] moved along [h]. *)
  Lemma pt_cap_restrict {j n : nat} (h : hom (cube j) (cube n)) (x : GenEl (cube (S n)))
    (xn : IsNaturalEl x) (s : dim_term n) (v : El (cpsh_ob A (cube n; x (cube n) (dim_inst n s))))
    (v' : El (cpsh_ob A (cube j; x (cube j)
                                  (cat_comp (dim_inst j (dim_subst s h)) (cube_lift h)))))
    (e : @fmor _ _ Γ (cube n) (cube j) h (x (cube n) (dim_inst n s))
         = x (cube j) (cat_comp (dim_inst j (dim_subst s h)) (cube_lift h)))
    (pv : cpsh_mor A (a := (cube n; _)) (b := (cube j; _)) (h; e) v = v')
    : cap_restrict (A := A) h (pt_cap x xn s v)
      = pt_cap (genel_restrict (cube_lift h) x) (isnaturalel_restrict _ xn) (dim_subst s h) v'.
  Proof.
    apply path_pfam. intros m f p. destruct pv. cbn.
    refine (_ @ cpsh_comp A _ _ v). apply (ap (fun w => cpsh_mor A w v)).
    apply path_elem_mor. cbn.
    exact ((assoc f _ _)^ @ ap (cat_comp f) (cube_lift_wk h) @ assoc f _ _).
  Qed.

  (** * 3. Coercion *)

  (** The filler depends on the tube's values and the cap, along a path
      of cofibrations. *)
  Lemma kan_fill_congr_cof (K : KanStr A) {n : nat} (x : GenEl (cube (S n)))
    (xn xn' : IsNaturalEl x) (r : dim_term n) {φ φ' : DSieve (cube n)} (eφ : φ = φ')
    (t : Tube A x φ) (t' : Tube A x φ') (pt : forall m f h h', t.1 m f h = t'.1 m f h')
    {b b' : Cap A x r} (pb : b = b') (a : PAgree (A := A) t b) (a' : PAgree (A := A) t' b')
    : kan_fill K x xn r φ t b a = kan_fill K x xn' r φ' t' b' a'.
  Proof.
    destruct eφ. apply kan_fill_congr; [apply path_pfam; intros; apply pt | exact pb].
  Qed.

  Section Coe.

    Context (K : KanStr A) {n : nat} (x : GenEl (Γ := Γ) (cube (S n))) (xn : IsNaturalEl x)
      (s : dim_term n) (v : El (cpsh_ob A (cube n; x (cube n) (dim_inst n s)))).

    (** [v] moved over the whole line. *)
    Definition kan_coe_fill : PFam A x (ds_top (cube (S n)))
      := kan_fill K x xn s (ds_bot (cube n)) (tube_empty x) (pt_cap x xn s v)
           (pagree_empty _ _).

    Lemma kan_coe_fill_face {m : cart_cube} (f : hom m (cube (S n)))
      (p : ds_holds (cap_sieve n s) f) (u : ds_holds (ds_top (cube (S n))) f)
      : kan_coe_fill.1 m f u = (pt_cap x xn s v).1 m f p.
    Proof. exact (kan_fill_cap K x xn s _ (tube_empty x) (pt_cap x xn s v) _ m f p u)^. Qed.

    Lemma kan_coe_fill_end (u : ds_holds (ds_top (cube (S n))) (dim_inst n s))
      : kan_coe_fill.1 (cube n) (dim_inst n s) u = v.
    Proof. exact (kan_coe_fill_face _ (cap_inst_holds s) u @ pt_cap_end x xn s v _). Qed.

    (** [v] moved to the end [z = s']. *)
    Definition kan_coe (s' : dim_term n) : El (cpsh_ob A (cube n; x (cube n) (dim_inst n s')))
      := kan_coe_fill.1 (cube n) (dim_inst n s') idpath.

    Example kan_coe_same : kan_coe s = v := kan_coe_fill_end idpath.

  End Coe.

  (** Coercion along the restricted line, from [v] moved along [h], is the
      restricted coercion. *)
  Lemma kan_coe_fill_uniform (K : KanStr A) {j n : nat} (h : hom (cube j) (cube n))
    (x : GenEl (cube (S n))) (xn : IsNaturalEl x) (s : dim_term n)
    (v : El (cpsh_ob A (cube n; x (cube n) (dim_inst n s))))
    (v' : El (cpsh_ob A (cube j; x (cube j)
                                  (cat_comp (dim_inst j (dim_subst s h)) (cube_lift h)))))
    (e : @fmor _ _ Γ (cube n) (cube j) h (x (cube n) (dim_inst n s))
         = x (cube j) (cat_comp (dim_inst j (dim_subst s h)) (cube_lift h)))
    (pv : cpsh_mor A (a := (cube n; _)) (b := (cube j; _)) (h; e) v = v')
    (m : cart_cube) (f : hom m (cube (S j))) (u : ds_holds (ds_top (cube (S j))) f)
    (u' : ds_holds (ds_top (cube (S n))) (cat_comp f (cube_lift h)))
    : (kan_coe_fill K (genel_restrict (cube_lift h) x) (isnaturalel_restrict _ xn)
         (dim_subst s h) v').1 m f u
      = (kan_coe_fill K x xn s v).1 m (cat_comp f (cube_lift h)) u'.
  Proof.
    refine (_ @ kan_fill_uniform K h x xn s (ds_bot _) (tube_empty x) (pt_cap x xn s v)
                  (pagree_empty _ _) m f u u').
    apply pfam_ap_value. apply kan_fill_congr_cof.
    - exact (ds_pull_bot h)^.
    - intros m0 f0 h0. destruct (false_ne_true h0).
    - exact (pt_cap_restrict h x xn s v v' e pv)^.
  Qed.

End KanCoe.

Arguments pfam_empty {_ U El Γ A c} x {S} hS.
Arguments pagree_empty {_ U El Γ A c x S S'} hS t _ _ _ _.
Arguments tube_empty {_ U El Γ A n} x.
Arguments pt_point {_ Γ n x} xn s {m} f p.
Arguments pt_cap {_ U El Γ A n} x xn s v.
Arguments pt_cap_end {_ U El Γ A n} x xn s v p.
Arguments pt_cap_restrict {_ U El Γ A j n} h x xn s v v' e pv.
Arguments kan_fill_congr_cof {_ U El Γ A} K {n} x xn xn' r {φ φ'} eφ t t' pt {b b'} pb a a'.
Arguments kan_coe_fill {_ U El Γ A} K {n} x xn s v.
Arguments kan_coe_fill_face {_ U El Γ A} K {n} x xn s v {m} f p u.
Arguments kan_coe_fill_end {_ U El Γ A} K {n} x xn s v u.
Arguments kan_coe {_ U El Γ A} K {n} x xn s v s'.
Arguments kan_coe_fill_uniform {_ U El Γ A} K {j n} h x xn s v v' e pv m f u u'.
