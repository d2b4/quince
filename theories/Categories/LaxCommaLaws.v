(** The lax comma precategory of two pseudofunctors [S] on [A] and [T]
    on [B]: the objects and morphisms of [LaxComma], whose composition
    is associative and unital. Each law is checked on components, where
    it comes down to cancelling the comparison isomorphisms of [S] and
    [T] that the paths of the bases bring in, and to the naturality of
    [T]'s comparisons and of the squares. The oplax comma precategory
    is its opposite. Over the constant pseudofunctor at a precategory
    [a] on the unit precategory, the lax comma precategory is the lax
    slice of [S] over [a] or the lax coslice under it; over the
    identity pseudofunctor on a precategory of precategories, the lax
    slices and coslices of precategories and the lax arrow
    precategory. The lax comma precategory is strict when [A] and [B]
    are and the functors [S a -> T b] form sets.

    Re-proved from Coq-HoTT Categories.LaxComma.CoreLaws
    ([associativity], [left_identity], [right_identity]) and
    Categories.LaxComma.Core ([lax_comma_category],
    [oplax_comma_category], [isstrict_lax_comma_category],
    [isstrict_oplax_comma_category], [lax_slice_category],
    [lax_coslice_category], [oplax_slice_category],
    [oplax_coslice_category], the [_over] forms and
    [lax_arrow_category], [oplax_arrow_category]); Jason Gross.
    Coq-HoTT proves each law by generalising over every functor and
    isomorphism in it and moving isomorphisms with its tactics; here
    each is a short chain of cancellations and naturality squares on
    components. Coq-HoTT assumes that the functors [S a -> T b] form
    sets for the precategory; only strictness needs it here. The
    notations of Categories.LaxComma.Notations and .Utf8, which choose
    among these precategories by typeclass search, are left out.

    Contents:
    1. Cancelling and exchanging in a right-bracketed composite
    2. The laws
    3. The lax and oplax comma precategories
    4. Slices, coslices and arrows

    Layer: Categories.
    Dependencies: Category, Functor, NaturalTransformation,
    FunctorCategory, Iso, StrictCategory, CatPrecategory, Pseudofunctor,
    PseudofunctorCat, LaxComma; HoTT Basics, Types.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  Iso StrictCategory CatPrecategory Pseudofunctor PseudofunctorCat LaxComma.

(** * 1. Cancelling and exchanging in a right-bracketed composite *)

Local Lemma comp_cancel {X : PreCategory} {a b c : X} (u : hom a b) (v : hom b a) (r : hom a c)
  : cat_comp u v = cat_id a -> cat_comp u (cat_comp v r) = r.
Proof. intro e. exact (assoc _ _ _ @ ap (fun t => cat_comp t r) e @ id_left r). Qed.

Local Lemma comp_swap {X : PreCategory} {a b b' c d : X} (u : hom a b) (v : hom b c)
  (u' : hom a b') (v' : hom b' c) (r : hom c d)
  : cat_comp u v = cat_comp u' v' -> cat_comp u (cat_comp v r) = cat_comp u' (cat_comp v' r).
Proof.
  intro e. exact (assoc _ _ _ @ ap (fun t => cat_comp t r) e @ (assoc _ _ _)^).
Qed.

Local Lemma fmor_cancel {X Y : PreCategory} (K : Functor X Y) {a b : X} (u : hom a b) (v : hom b a)
  : cat_comp u v = cat_id a -> cat_comp (fmor K u) (fmor K v) = cat_id (K a).
Proof. intro e. exact ((fmor_comp K u v)^ @ ap (fmor K) e @ fmor_id K a). Qed.

Section Components.

  Context `{Funext} {X Y : PreCategory} {F G : Functor X Y}.

  Local Lemma iso_retr_at (e : @Iso (functor_precategory X Y) F G) (a : X)
    : cat_comp (nt_component (iso_inv (iso_is_iso e)) a) (nt_component (iso_mor e) a)
      = cat_id (G a).
  Proof. exact (ap (fun t => nt_component t a) (iso_retr (iso_is_iso e))). Qed.

  Local Lemma iso_sect_at (e : @Iso (functor_precategory X Y) F G) (a : X)
    : cat_comp (nt_component (iso_mor e) a) (nt_component (iso_inv (iso_is_iso e)) a)
      = cat_id (F a).
  Proof. exact (ap (fun t => nt_component t a) (iso_sect (iso_is_iso e))). Qed.

End Components.

(** * 2. The laws *)

(** Split the morphisms of functors, drop identities, and bracket to
    the right, in the precategory [X]. *)
Local Ltac lc_normalise X :=
  repeat first [rewrite fmor_comp | rewrite fmor_id | rewrite (id_left (A := X))
               | rewrite (id_right (A := X)) | rewrite id_left | rewrite id_right];
  repeat rewrite (assoc' (A := X)).

Section Laws.

  Context `{Funext} {A B : PreCategory} (S : Pseudofunctor A) (T : Pseudofunctor B).

  (** Pasting is associative. *)
  Lemma lc_comp_assoc {w x y z : LaxCommaOb S T} (m1 : LaxCommaMor S T w x)
    (m2 : LaxCommaMor S T x y) (m3 : LaxCommaMor S T y z)
    : lc_comp m1 (lc_comp m2 m3) = lc_comp (lc_comp m1 m2) m3.
  Proof.
    refine (path_laxcommamor S T _ _ (assoc _ _ _) (assoc _ _ _) _).
    rewrite !pf_idtomor_assoc.
    apply path_nattrans; intro s; cbn.
    lc_normalise (T (lc_b z)).
    rewrite (comp_cancel (X := T (lc_b z)) _ _ _ (fmor_cancel (lc_f z) _ _
               (iso_retr_at (pf_comp S (lc_g m1) (cat_comp (lc_g m2) (lc_g m3))) s))).
    rewrite (comp_cancel (X := T (lc_b z)) _ _ _ (fmor_cancel (lc_f z) _ _
               (iso_retr_at (pf_comp S (lc_g m2) (lc_g m3)) _))).
    rewrite (comp_cancel (X := T (lc_b z)) _ _ _
               (iso_retr_at (pf_comp T (cat_comp (lc_h m1) (lc_h m2)) (lc_h m3)) _)).
    rewrite (comp_cancel (X := T (lc_b z)) _ _ _ (fmor_cancel (pf_mor T (lc_h m3)) _ _
               (iso_retr_at (pf_comp T (lc_h m1) (lc_h m2)) _))).
    apply ap.
    rewrite (comp_swap _ _ _ _ _ (nt_natural (iso_mor (pf_comp T (lc_h m2) (lc_h m3))) (lc_p m1 s))).
    do 3 apply ap.
    rewrite (comp_swap _ _ _ _ _ (nt_natural (lc_p m3)
               (iso_inv (iso_is_iso (pf_comp S (lc_g m1) (lc_g m2))) s))).
    reflexivity.
  Qed.

  (** The square of the units is a left and a right unit. *)
  Lemma lc_comp_id_left {x y : LaxCommaOb S T} (m : LaxCommaMor S T x y)
    : lc_comp (lc_id x) m = m.
  Proof.
    refine (path_laxcommamor S T _ _ (id_left _) (id_left _) _).
    rewrite !pf_idtomor_id_left.
    apply path_nattrans; intro s; cbn.
    lc_normalise (T (lc_b y)).
    rewrite (comp_cancel (X := T (lc_b y)) _ _ _ (fmor_cancel (lc_f y) _ _
               (iso_retr_at (pf_comp S (cat_id (lc_a x)) (lc_g m)) s))).
    do 2 apply ap.
    rewrite (comp_swap _ _ _ _ _ (nt_natural (lc_p m) (iso_inv (iso_is_iso (pf_id S (lc_a x))) s))).
    exact (ap _ (fmor_cancel (lc_f y) _ _ (fmor_cancel (pf_mor S (lc_g m)) _ _
                                            (iso_retr_at (pf_id S (lc_a x)) s)))
           @ id_right _).
  Qed.

  Lemma lc_comp_id_right {x y : LaxCommaOb S T} (m : LaxCommaMor S T x y)
    : lc_comp m (lc_id y) = m.
  Proof.
    refine (path_laxcommamor S T _ _ (id_right _) (id_right _) _).
    rewrite !pf_idtomor_id_right.
    apply path_nattrans; intro s; cbn.
    lc_normalise (T (lc_b y)).
    rewrite (comp_cancel (X := T (lc_b y)) _ _ _ (fmor_cancel (lc_f y) _ _
               (iso_retr_at (pf_comp S (lc_g m) (cat_id (lc_a y))) s))).
    apply ap.
    rewrite (fmor_cancel (lc_f y) _ _ (iso_retr_at (pf_id S (lc_a y)) _)), id_right.
    exact (nt_natural (iso_mor (pf_id T (lc_b y))) (lc_p m s)).
  Qed.

  (** * 3. The lax and oplax comma precategories *)

  Definition lax_comma_precategory : PreCategory.
  Proof.
    refine {| cat_ob := LaxCommaOb S T ; cat_hom := LaxCommaMor S T ;
              cat_idm := lc_id ; cat_compm := fun _ _ _ => lc_comp |}.
    snapply Build_IsPreCategory.
    - exact _.
    - intros x y m. exact (lc_comp_id_left m).
    - intros x y m. exact (lc_comp_id_right m).
    - intros w x y z m1 m2 m3. exact (lc_comp_assoc m1 m2 m3).
  Defined. (* data: its value is computed with *)

  Example lax_comma_precategory_comp (x y z : lax_comma_precategory) (m : hom x y) (n : hom y z)
    : cat_comp m n = lc_comp m n := idpath.

  Definition oplax_comma_precategory : PreCategory := opposite lax_comma_precategory.

  Example oplax_comma_precategory_hom (x y : oplax_comma_precategory)
    : hom x y = LaxCommaMor S T y x := idpath.

  Global Instance isstrict_lax_comma `{IsStrictCategory A, IsStrictCategory B}
    `{forall a b, IsHSet (Functor (S a) (T b))}
    : IsStrictCategory lax_comma_precategory
    := istrunc_laxcommaob S T 0.

  Global Instance isstrict_oplax_comma `{IsStrictCategory A, IsStrictCategory B}
    `{forall a b, IsHSet (Functor (S a) (T b))}
    : IsStrictCategory oplax_comma_precategory
    := istrunc_laxcommaob S T 0.

End Laws.

(** * 4. Slices, coslices and arrows *)

Section Slices.

  Context `{Funext} {A : PreCategory} (S : Pseudofunctor A) (a : PreCategory).

  (** A precategory [a] is the constant pseudofunctor at [a] on the
      unit precategory. *)
  Definition lax_slice : PreCategory := lax_comma_precategory S (pseudofunctor_const_unit a).
  Definition lax_coslice : PreCategory := lax_comma_precategory (pseudofunctor_const_unit a) S.
  Definition oplax_slice : PreCategory := oplax_comma_precategory S (pseudofunctor_const_unit a).
  Definition oplax_coslice : PreCategory
    := oplax_comma_precategory (pseudofunctor_const_unit a) S.

  (** An object of the lax slice is a functor from a fibre of [S] to
      [a]. *)
  Example lax_slice_functor (x : lax_slice) : Functor (S (lc_a x)) a := lc_f x.

  Example lax_coslice_functor (x : lax_coslice) : Functor a (S (lc_b x)) := lc_f x.

  Example oplax_slice_ob : cat_ob oplax_slice = cat_ob lax_slice := idpath.

  Example oplax_coslice_ob : cat_ob oplax_coslice = cat_ob lax_coslice := idpath.

End Slices.

Section Over.

  Context `{Funext} (P : PreCategory -> Type)
    (HF : forall C D : PreCategory, P C -> P D -> IsHSet (Functor C D)) (a : PreCategory).

  Local Notation Id := (pseudofunctor_identity P HF).

  (** Over the precategory of the precategories satisfying [P]. *)
  Definition lax_slice_over : PreCategory := lax_slice Id a.
  Definition lax_coslice_over : PreCategory := lax_coslice Id a.
  Definition oplax_slice_over : PreCategory := oplax_slice Id a.
  Definition oplax_coslice_over : PreCategory := oplax_coslice Id a.

  Example lax_slice_over_functor (x : lax_slice_over) : Functor (lc_a x).1 a := lc_f x.

  Example lax_coslice_over_functor (x : lax_coslice_over) : Functor a (lc_b x).1 := lc_f x.

  Example oplax_slice_over_ob : cat_ob oplax_slice_over = cat_ob lax_slice_over := idpath.

  Example oplax_coslice_over_ob : cat_ob oplax_coslice_over = cat_ob lax_coslice_over := idpath.

  (** Functors between precategories satisfying [P], and squares
      commuting up to a natural transformation. *)
  Definition lax_arrow : PreCategory := lax_comma_precategory Id Id.
  Definition oplax_arrow : PreCategory := oplax_comma_precategory Id Id.

  Example lax_arrow_functor (x : lax_arrow) : Functor (lc_a x).1 (lc_b x).1 := lc_f x.

  Example oplax_arrow_ob : cat_ob oplax_arrow = cat_ob lax_arrow := idpath.

End Over.
