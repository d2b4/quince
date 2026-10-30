(** A type by cases on a side. Over a context [Δ] with a side
    [s : Δ → Bool] that restriction keeps, two types [A] and [B] give
    the type [case_ty] that is [A] at the points on the side [false]
    and [B] at those on [true] ([side_ty]). A natural line in [Δ] lies
    on one side ([side_line]), so Kan structures on [A] and on [B] give
    one on [case_ty] ([kan_case]), whose composite along a line on the
    side [b] is that of the type on [b] ([case_comp_value]).
    [TypeTheory/KanCaseSubst] substitutes it along a map onto one side.

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Theorem 7.3, page 24, where the partial type over [(Γ × I)|Φ] is
    [A] where [i = 0] and [B] where [i = 1], fibrant because a line in
    [(Γ × I)|Φ] lies on one side; [TypeTheory/IntervalSides] is that
    instance.

    Contents:
    1. The type by cases
    2. Moving to a side
    3. The Kan structure

    Layer: TypeTheory.
    Dependencies: KanSubst, KanStructure, KanFamily, CubeCofibration,
    PresheafTypes, CubeSieve, CartesianCube; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanSubst.

Section KanCase.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Context {Δ : Psh} (s : forall c : cart_cube, Δ c -> Bool)
    (s_mor : forall (c d : cart_cube) (u : hom d c) (z : Δ c),
        s d (@fmor _ _ Δ c d u z) = s c z)
    (A B : CodePsh U El (elements Δ)).

  (** * 1. The type by cases *)

  (** The type on the side [b]. *)
  Definition side_ty (b : Bool) : CodePsh U El (elements Δ)
    := match b with false => A | true => B end.

  Example side_ty_false : side_ty false = A := idpath.

  (** A map of elements keeps the side. *)
  Definition side_hom {a a' : elements Δ} (f : hom a a') : s a.1 a.2 = s a'.1 a'.2
    := (s_mor a.1 a'.1 f.1 a.2)^ @ ap (s a'.1) f.2.

  Definition case_ty : CodePsh U El (elements Δ).
  Proof.
    snapply (Build_CodePsh U El (elements Δ) (fun a => cpsh_ob (side_ty (s a.1 a.2)) a)
               (fun a a' f x => transport (fun b => El (cpsh_ob (side_ty b) a')) (side_hom f)
                                  (cpsh_mor (side_ty (s a.1 a.2)) f x))).
    - intros a x. cbn beta.
      refine (ap (fun p => transport (fun b => El (cpsh_ob (side_ty b) a)) p _)
                (path_ishprop (side_hom (cat_id a)) idpath) @ _).
      exact (cpsh_id (side_ty (s a.1 a.2)) a x).
    - intros a a' a'' f g x. cbn beta.
      refine (ap (fun y => transport (fun b => El (cpsh_ob (side_ty b) a'')) _ y)
                (cpsh_comp _ f g x) @ _).
      generalize (side_hom (cat_comp f g)) (side_hom g) (side_hom f).
      generalize (cpsh_mor (side_ty (s a.1 a.2)) f x).
      generalize (s a''.1 a''.2) (s a'.1 a'.2).
      intros b'' b' y p13 p23 p12. destruct p23, p12.
      destruct (path_ishprop idpath p13). reflexivity.
  Defined. (* data: the composites below are computed with *)

  Example case_ty_ob (a : elements Δ) : cpsh_ob case_ty a = cpsh_ob (side_ty (s a.1 a.2)) a
    := idpath.

  Example case_ty_mor {a a' : elements Δ} (f : hom a a') (x : El (cpsh_ob case_ty a))
    : cpsh_mor case_ty f x
      = transport (fun b => El (cpsh_ob (side_ty b) a')) (side_hom f)
          (cpsh_mor (side_ty (s a.1 a.2)) f x)
    := idpath.

  (** * 2. Moving to a side *)

  (** A natural line lies on the side of its generic point. *)
  Lemma side_line {c : cart_cube} {x : GenEl (Γ := Δ) c} (xn : IsNaturalEl x)
    (m : cart_cube) (f : hom m c)
    : s m (x m f) = s c (x c (cat_id c)).
  Proof.
    refine (ap (fun g => s m (x m g)) (id_right f)^ @ _).
    refine (ap (s m) (xn c m f (cat_id c))^ @ _).
    apply s_mor.
  Qed.

  Definition to_side (a : elements Δ) {b : Bool} (p : s a.1 a.2 = b)
    : El (cpsh_ob case_ty a) -> El (cpsh_ob (side_ty b) a)
    := transport (fun b => El (cpsh_ob (side_ty b) a)) p.

  Definition of_side (a : elements Δ) {b : Bool} (p : s a.1 a.2 = b)
    : El (cpsh_ob (side_ty b) a) -> El (cpsh_ob case_ty a)
    := transport (fun b => El (cpsh_ob (side_ty b) a)) p^.

  Example to_side_idpath (a : elements Δ) (y : El (cpsh_ob case_ty a))
    : to_side a idpath y = y := idpath.

  Example of_side_idpath (a : elements Δ) (y : El (cpsh_ob (side_ty (s a.1 a.2)) a))
    : of_side a idpath y = y := idpath.

  Lemma to_side_mor {a a' : elements Δ} (f : hom a a') {b : Bool} (p : s a.1 a.2 = b)
    (p' : s a'.1 a'.2 = b) (x : El (cpsh_ob case_ty a))
    : cpsh_mor (side_ty b) f (to_side a p x) = to_side a' p' (cpsh_mor case_ty f x).
  Proof.
    destruct p. unfold to_side. cbn.
    refine (_ @ transport_pp _ (side_hom f) p' _).
    destruct (path_ishprop idpath (side_hom f @ p')). reflexivity.
  Qed.

  Lemma of_side_mor {a a' : elements Δ} (f : hom a a') {b : Bool} (p : s a.1 a.2 = b)
    (p' : s a'.1 a'.2 = b) (y : El (cpsh_ob (side_ty b) a))
    : cpsh_mor case_ty f (of_side a p y) = of_side a' p' (cpsh_mor (side_ty b) f y).
  Proof.
    refine ((transport_Vp _ p' _)^ @ ap (of_side a' p') _).
    refine ((to_side_mor f p p' _)^ @ _). unfold to_side, of_side.
    exact (ap (cpsh_mor (side_ty b) f) (transport_pV _ p y)).
  Qed.

  Section Families.

    Context {c : cart_cube} {x : GenEl (Γ := Δ) c} {b : Bool}
      (P : forall (m : cart_cube) (f : hom m c), s m (x m f) = b).

    Definition pfam_to_side {S : DSieve c} (t : PFam case_ty x S) : PFam (side_ty b) x S.
    Proof.
      exists (fun m f h => to_side (m; x m f) (P m f) (t.1 m f h)).
      intros m k g f f' h h' e q.
      exact (to_side_mor (a := (m; x m f)) (a' := (k; x k f')) (g; e) (P m f) (P k f') _
             @ ap (to_side (k; x k f') (P k f')) (t.2 m k g f f' h h' e q)).
    Defined. (* data: the composites by cases are computed with *)

    Definition pfam_of_side {S : DSieve c} (t : PFam (side_ty b) x S) : PFam case_ty x S.
    Proof.
      exists (fun m f h => of_side (m; x m f) (P m f) (t.1 m f h)).
      intros m k g f f' h h' e q.
      exact (of_side_mor (a := (m; x m f)) (a' := (k; x k f')) (g; e) (P m f) (P k f') _
             @ ap (of_side (k; x k f') (P k f')) (t.2 m k g f f' h h' e q)).
    Defined. (* data: the composites by cases are computed with *)

    Example pfam_to_side_value {S : DSieve c} (t : PFam case_ty x S) (m : cart_cube)
      (f : hom m c) (h : ds_holds S f)
      : (pfam_to_side t).1 m f h = to_side (m; x m f) (P m f) (t.1 m f h) := idpath.

    Example pfam_of_side_value {S : DSieve c} (t : PFam (side_ty b) x S) (m : cart_cube)
      (f : hom m c) (h : ds_holds S f)
      : (pfam_of_side t).1 m f h = of_side (m; x m f) (P m f) (t.1 m f h) := idpath.

    Lemma pagree_to_side {S S' : DSieve c} {t : PFam case_ty x S} {t' : PFam case_ty x S'}
      (a : PAgree (A := case_ty) t t')
      : PAgree (A := side_ty b) (pfam_to_side t) (pfam_to_side t').
    Proof. intros m f h h'. exact (ap _ (a m f h h')). Qed.

    Lemma pagree_of_side {S S' : DSieve c} {t : PFam case_ty x S} {u : PFam (side_ty b) x S'}
      (a : PAgree (A := side_ty b) (pfam_to_side t) u)
      : PAgree (A := case_ty) t (pfam_of_side u).
    Proof.
      intros m f h h'.
      refine ((transport_Vp (fun b => El (cpsh_ob (side_ty b) (m; x m f))) (P m f) _)^ @ _).
      exact (ap (of_side (m; x m f) (P m f)) (a m f h h')).
    Qed.

  End Families.

  (** * 3. The Kan structure *)

  Context (K : forall b : Bool, KanStr (side_ty b)).

  (** The composite along a line on the side [b] is [K b]'s. *)
  Definition case_comp {n : nat} (x : GenEl (cube (S n))) (xn : IsNaturalEl x)
    (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube case_ty x φ) (b : Cap case_ty x r)
    (a : PAgree (A := case_ty) t b) : Cap case_ty x r'
    := pfam_of_side (side_line xn)
         (kan_comp (K _) x xn r r' φ (pfam_to_side (side_line xn) t)
            (pfam_to_side (side_line xn) b) (pagree_to_side (side_line xn) a)).

  Lemma case_comp_value {n : nat} (x : GenEl (cube (S n))) (xn : IsNaturalEl x)
    (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube case_ty x φ) (b0 : Cap case_ty x r)
    (a : PAgree (A := case_ty) t b0) {b : Bool}
    (P : forall (m : cart_cube) (f : hom m (cube (S n))), s m (x m f) = b)
    (m : cart_cube) (f : hom m (cube (S n))) (h : ds_holds (cap_sieve n r') f)
    : (case_comp x xn r r' φ t b0 a).1 m f h
      = of_side (m; x m f) (P m f)
          ((kan_comp (K b) x xn r r' φ (pfam_to_side P t) (pfam_to_side P b0)
              (pagree_to_side P a)).1 m f h).
  Proof.
    pose proof (P _ (cat_id _)) as q. revert P. destruct q. intro P.
    destruct (path_ishprop (side_line xn) P). reflexivity.
  Qed.

  Definition kan_case : KanStr case_ty.
  Proof.
    snapply Build_KanStr.
    - exact (@case_comp).
    - intros n x xn r r' φ t b a. apply pagree_of_side.
      exact (kan_comp_tube (K _) x xn r r' φ _ _ _).
    - intros n x xn r r' φ t b a. apply pagree_of_side.
      exact (kan_comp_cap (K _) x xn r r' φ _ _ _).
    - intros j n h x xn r r' φ t b a. apply path_pfam. intros m f p.
      refine (case_comp_value _ _ _ _ _ _ _ _
                (fun m f => side_line xn m (cat_comp f (cube_lift h))) m f p @ _).
      apply (ap (of_side _ _)).
      refine (ap (fun c => c.1 m f p) _
              @ ap (fun c => c.1 m f p)
                  (kan_comp_uniform (K _) h x xn r r' φ _ _ (pagree_to_side (side_line xn) a))).
      apply kan_comp_congr; apply path_pfam; reflexivity.
  Defined. (* data: the composite by cases is computed with *)

  Example kan_case_comp {n : nat} (x : GenEl (cube (S n))) (xn : IsNaturalEl x)
    (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube case_ty x φ) (b : Cap case_ty x r)
    (a : PAgree (A := case_ty) t b)
    : kan_comp kan_case x xn r r' φ t b a = case_comp x xn r r' φ t b a := idpath.

End KanCase.
