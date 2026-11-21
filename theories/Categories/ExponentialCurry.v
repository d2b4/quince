(** The exponential law [(C^B)^A ≅ C^(A × B)]: a functor
    [A → [B, C]] is a functor of two variables [A × B → C], by
    uncurrying and currying, which are functors inverse to each other up
    to paths of functors, an isomorphism in the precategory of
    precategories.

    Re-proved from Coq-HoTT Categories.ExponentialLaws.Law4.Functors
    ([functor], [inverse]) and .Law4.Law ([law]); Jason Gross. The
    variables are in the order [A], then [B], where Coq-HoTT curries in
    the order [C1 × C2]; the uncurried action on [(f, g)] is [F a g]
    followed by [F f] at the target, and currying is
    [ProdCategory.functor_fix_fst] with [nattrans_fix_fst]. The paths
    are built by [FunctorPath.path_functor], where Coq-HoTT simplifies
    transports with [exp_laws_t].

    Contents:
    1. Uncurrying
    2. Currying
    3. The law

    Layer: Categories.

    Provenance: Coq-HoTT; module
    HoTT.Categories.ExponentialLaws.Law4.Functors, Law4.Law, Tactics; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 318 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  FunctorPath ProdCategory.

Section Curry.

  Context `{Funext} (A B C : PreCategory).

  Local Notation "[ X , Y ]" := (functor_precategory X Y).

(** * 1. Uncurrying *)

  Section Uncurry.

    Context (F : Functor A [B, C]).

    Local Definition uncurry_fmor (x y : prod_precategory A B) (h : hom x y)
      : hom (F (fst x) (snd x)) (F (fst y) (snd y))
      := cat_comp (fmor (F (fst x)) (snd h)) (nt_component (fmor F (fst h)) (snd y)).

    Local Lemma uncurry_fmor_id (x : prod_precategory A B)
      : uncurry_fmor x x (cat_id x) = cat_id _.
    Proof.
      unfold uncurry_fmor; cbn.
      rewrite (fmor_id (F (fst x))), (ap (fun T => nt_component T (snd x)) (fmor_id F (fst x))).
      exact (id_left _).
    Qed.

    Local Lemma uncurry_fmor_comp (x y z : prod_precategory A B) (h : hom x y) (k : hom y z)
      : uncurry_fmor x z (cat_comp h k) = cat_comp (uncurry_fmor x y h) (uncurry_fmor y z k).
    Proof.
      unfold uncurry_fmor; cbn.
      rewrite (fmor_comp (F (fst x))), (ap (fun T => nt_component T (snd z)) (fmor_comp F _ _)).
      cbn. rewrite !assoc'. apply ap.
      rewrite !assoc. apply (ap (fun w => cat_comp w _)).
      exact (nt_natural (fmor F (fst h)) (snd k)).
    Qed.

    (** [F] as a functor of two variables. *)
    Definition exp_uncurry_ob : Functor (prod_precategory A B) C
      := Build_Functor (prod_precategory A B) C (fun x => F (fst x) (snd x)) uncurry_fmor
           uncurry_fmor_id uncurry_fmor_comp.

  End Uncurry.

  Definition exp_uncurry : Functor [A, [B, C]] [prod_precategory A B, C].
  Proof.
    srefine (Build_Functor [A, [B, C]] [prod_precategory A B, C] exp_uncurry_ob _ _ _).
    - intros F G T. snapply Build_NatTrans.
      + intro x. exact (nt_component (T (fst x)) (snd x)).
      + intros x y h. unfold exp_uncurry_ob, uncurry_fmor; cbn.
        refine (assoc' _ _ _ @ _).
        refine (ap (cat_comp _) (ap (fun U => nt_component U (snd y)) (nt_natural T (fst h)))
                @ _); cbn.
        refine (assoc _ _ _ @ _ @ assoc' _ _ _). apply (ap (fun w => cat_comp w _)).
        exact (nt_natural (T (fst x)) (snd h)).
    - intro F. apply path_nattrans. intro x. reflexivity.
    - intros F G K T U. apply path_nattrans. intro x. reflexivity.
  Defined. (* data: its value is computed with *)

  Example exp_uncurry_fobj (F : Functor A [B, C]) (a : A) (b : B)
    : exp_uncurry F (a, b) = F a b := idpath.

(** * 2. Currying *)

  Section CurryOb.

    Context (G : Functor (prod_precategory A B) C).

    (** [G] as a functor of its first variable into functors of the second. *)
    Definition exp_curry_ob : Functor A [B, C].
    Proof.
      srefine (Build_Functor A [B, C] (functor_fix_fst G) (fun a a' f => nattrans_fix_fst G f)
                 _ _).
      - intro a. apply path_nattrans. intro b. exact (fmor_id G (a, b)).
      - intros a a' a'' f f'. apply path_nattrans. intro b. cbn.
        refine (_ @ fmor_comp G (a := (a, b)) (b := (a', b)) (c := (a'', b)) _ _).
        apply (ap (@fmor _ _ G (a, b) (a'', b))). exact (path_prod' idpath (id_left _)^).
    Defined. (* data: its value is computed with *)

  End CurryOb.

  Definition exp_curry : Functor [prod_precategory A B, C] [A, [B, C]].
  Proof.
    srefine (Build_Functor [prod_precategory A B, C] [A, [B, C]] exp_curry_ob _ _ _).
    - intros G G' U. snapply Build_NatTrans.
      + intro a. snapply Build_NatTrans.
        * intro b. exact (U (a, b)).
        * intros b b' g. exact (nt_natural U (a := (a, b)) (b := (a, b')) (cat_id a, g)).
      + intros a a' f. apply path_nattrans. intro b.
        exact (nt_natural U (a := (a, b)) (b := (a', b)) (f, cat_id b)).
    - intro G. apply path_nattrans. intro a. apply path_nattrans. intro b. reflexivity.
    - intros G G' G'' U V. apply path_nattrans. intro a. apply path_nattrans. intro b.
      reflexivity.
  Defined. (* data: its value is computed with *)

  Example exp_curry_fobj (G : Functor (prod_precategory A B) C) (a : A) (b : B)
    : exp_curry G a b = G (a, b) := idpath.

(** * 3. The law *)

  (** Currying the uncurried [F] at [a] gives [F a] back. *)
  Local Definition curry_uncurry_at (F : Functor A [B, C]) (a : A)
    : functor_fix_fst (exp_uncurry_ob F) a = F a.
  Proof.
    refine (path_functor (functor_fix_fst (exp_uncurry_ob F) a) (F a) (fun _ => idpath) _). intros b b' g. cbn.
    refine (ap (fun w => cat_comp w _) _ @ id_right _ @ (id_left _)^).
    unfold uncurry_fmor; cbn.
    rewrite (ap (fun T => nt_component T b') (fmor_id F a)). exact (id_right _).
  Defined. (* data: [exp_curry_law] computes its idtomor components *)

  Local Definition curry_uncurry (F : Functor A [B, C])
    : exp_curry_ob (exp_uncurry_ob F) = F.
  Proof.
    refine (path_functor (exp_curry_ob (exp_uncurry_ob F)) F (curry_uncurry_at F) _). intros a a' f.
    apply path_nattrans. intro b. cbn. unfold curry_uncurry_at.
    rewrite !idtomor_path_functor. cbn. refine (id_right _ @ _ @ (id_left _)^).
    unfold uncurry_fmor; cbn. rewrite (fmor_id (F a)). exact (id_left _).
  Defined. (* data: [exp_curry_law] computes its idtomor components *)

  Local Definition uncurry_curry (G : Functor (prod_precategory A B) C)
    : exp_uncurry_ob (exp_curry_ob G) = G.
  Proof.
    refine (path_functor (exp_uncurry_ob (exp_curry_ob G)) G (fun _ => idpath) _). intros x y h.
    refine (id_right _ @ _ @ (id_left _)^). unfold uncurry_fmor; cbn.
    refine ((fmor_comp G (a := (fst x, snd x)) (b := (fst x, snd y)) (c := (fst y, snd y))
               _ _)^ @ _).
    apply (ap (@fmor _ _ G x y)). exact (path_prod' (id_left _) (id_right _)).
  Defined. (* data: [exp_curry_law] computes its idtomor components *)

  Lemma exp_curry_law
    : functor_compose exp_uncurry exp_curry = functor_identity _
      /\ functor_compose exp_curry exp_uncurry = functor_identity _.
  Proof.
    split.
    - path_functor_by curry_uncurry.
      intros F G T. apply path_nattrans. intro a. apply path_nattrans. intro b. cbn.
      unfold curry_uncurry. rewrite !idtomor_path_functor.
      exact (id_right _ @ (id_left _)^).
    - path_functor_by uncurry_curry.
      intros G G' U. apply path_nattrans. intro x. cbn.
      unfold uncurry_curry. rewrite !idtomor_path_functor.
      exact (id_right _ @ (id_left _)^).
  Qed.

End Curry.
