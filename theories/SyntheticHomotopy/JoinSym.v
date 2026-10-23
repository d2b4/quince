(** Symmetry of the join. Maps [JoinT A B -> P] are, as a 0-groupoid,
    the recursion data [JoinRecData A B P], which are visibly symmetric
    in [A] and [B]; the symmetry is natural in [P], so the Yoneda lemma
    for 0-groupoid valued functors gives [JoinT A B <~> JoinT B A]
    ([equiv_join_sym']). It is homotopic to the evident map
    [join_sym], swapping [joinl] and [joinr] and inverting [jglue],
    which is therefore an equivalence ([equiv_join_sym]), its own
    inverse ([join_sym_inv]) and natural ([join_sym_nat]).

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.Core (lines 677-820); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md) and imports Coq-HoTT's WildCat, above
    the kernel line, so it is re-proved here onto Quince's wild
    categories, with upstream's proofs. Composition is diagrammatic, as
    in [WildCore]: Coq-HoTT's [g $o f] is [cat_comp f g], and its
    [natequiv_compose beta alpha] is [natequiv_compose alpha beta].

    Contents:
    1. Symmetry of recursion data
    2. Symmetry of the join by the Yoneda lemma
    3. The evident symmetry

    Layer: SyntheticHomotopy.
    Dependencies: Quince Categories Category, WildCore, WildStrong,
    WildUniverse, WildEquiv, WildEquivInstances, WildNatTrans,
    WildFunctorCat, WildZeroGpd, WildYonedaZeroGpd, WildNatEquiv;
    SyntheticHomotopy JoinCore, JoinRecData, JoinRecGpd, JoinFunctor;
    HoTT Basics, Types.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildStrong
  WildUniverse WildEquiv WildEquivInstances WildNatTrans WildFunctorCat
  WildZeroGpd WildYonedaZeroGpd WildNatEquiv.
From Quince.SyntheticHomotopy Require Import JoinCore JoinRecData
  JoinRecGpd JoinFunctor.

Local Open Scope path_scope.
Local Open Scope wild_scope.

(** * 1. Symmetry of recursion data *)

Definition joinrecdata_sym (A B P : Type)
  : joinrecdata_0gpd A B P $-> joinrecdata_0gpd B A P.
Proof.
  snapply Build_Fun01'.
  (* The map of types [JoinRecData A B P -> JoinRecData B A P]: *)
  - intros [fl fr fg].
    snapply (Build_JoinRecData fr fl).
    intros b a; exact (fg a b)^.
  (* It respects the paths. *)
  - intros f g h; simpl.
    snapply Build_JoinRecPath; simpl.
    1, 2: intros; apply h.
    intros b a.
    square_ind g h a b.
    by interval_ind f a b.
Defined. (* computes: a 0-functor, its map read off *)

Example joinrecdata_sym_jl (A B P : Type) (f : JoinRecData A B P) (b : B)
  : jl (joinrecdata_sym A B P f) b = jr f b
  := idpath.

(** This map is its own inverse in the 1-category of 0-groupoids. *)
Definition joinrecdata_sym_inv (A B P : Type)
  : cat_comp (joinrecdata_sym A B P) (joinrecdata_sym B A P) $== cat_id _.
Proof.
  intro f; simpl.
  bundle_joinrecpath.
  intros a b; simpl.
  apply inv_V.
Defined. (* data: a wild-category structure or cell *)

(** We get the symmetry natural equivalence on [JoinRecData]. *)
Definition joinrecdata_sym_natequiv (A B : Type)
  : NatEquiv (joinrecdata_0gpd_fun A B) (joinrecdata_0gpd_fun B A).
Proof.
  snapply Build_NatEquiv.
  (* An equivalence of 0-groupoids for each [P]: *)
  - intro P.
    snapply cate_adjointify.
    1, 2: apply joinrecdata_sym.
    1, 2: apply joinrecdata_sym_inv.
  (* Naturality: *)
  - snapply Build_Is1Natural.
    intros P Q g f; simpl.
    bundle_joinrecpath.
    intros b a; simpl.
    symmetry; apply ap_V.
Defined. (* data: a natural equivalence *)

(** * 2. Symmetry of the join by the Yoneda lemma *)

(** Combining with the recursion equivalence [join_rec_inv_natequiv]
    and its inverse gives the symmetry natural equivalence between the
    representable functors. *)
Definition joinrecdata_fun_sym (A B : Type)
  : NatEquiv (opyon_0gpd (JoinT A B)) (opyon_0gpd (JoinT B A))
  := natequiv_compose (join_rec_inv_natequiv A B)
       (natequiv_compose (joinrecdata_sym_natequiv A B)
         (join_rec_natequiv B A)).

(** The Yoneda lemma for 0-groupoid valued functors therefore gives us
    an equivalence between the representing objects. We mark this with
    a prime, since we'll use a homotopic map with a slightly simpler
    definition. *)
Definition equiv_join_sym' (A B : Type)
  : JoinT A B <~> JoinT B A.
Proof.
  tapply (opyon_equiv_0gpd (A:=Type)).
  apply joinrecdata_fun_sym.
Defined. (* computes: its map is checked below *)

(** It has the nice property that the underlying function of the
    inverse is again [equiv_join_sym'], with arguments permuted. *)
Example equiv_join_sym_check1 (A B : Type)
  : (equiv_join_sym' A B)^-1 = equiv_fun (equiv_join_sym' B A)
  := idpath.

(** The definition we end up with is almost the same as the obvious
    one, but has an extra [ap idmap] in it. *)
Example equiv_join_sym_check2 (A B : Type)
  : equiv_fun (equiv_join_sym' A B)
    = Join_rec (fun a : A => joinr a) (fun b : B => joinl b)
        (fun (a : A) (b : B) => (ap idmap (jglue b a))^)
  := idpath.

(** * 3. The evident symmetry *)

(** The next two give the obvious definition. *)
Definition join_sym_recdata (A B : Type)
  : JoinRecData A B (JoinT B A)
  := Build_JoinRecData joinr joinl (fun a b => (jglue b a)^).

Definition join_sym (A B : Type)
  : JoinT A B -> JoinT B A
  := join_rec (join_sym_recdata A B).

Example join_sym_joinl {A B : Type} (a : A)
  : join_sym A B (joinl a) = joinr a
  := idpath.

Definition join_sym_beta_jglue {A B} (a : A) (b : B)
  : ap (join_sym A B) (jglue a b) = (jglue b a)^
  := Join_rec_beta_jglue _ _ _ _ _.

(** The obvious definition is homotopic to the definition via the
    Yoneda lemma. *)
Definition join_sym_homotopic (A B : Type)
  : join_sym A B == equiv_join_sym' A B.
Proof.
  symmetry.
  (* Both sides are [join_rec] applied to [JoinRecData]: *)
  change (join_rec (Build_JoinRecData (fun a => joinr a) (fun b => joinl b)
      (fun a b => (ap idmap (jglue b a))^))
    == join_rec (join_sym_recdata A B)).
  apply (fmap (B := hom (JoinT A B) (JoinT B A)) join_rec).
  bundle_joinrecpath; intros; cbn.
  refine (ap inverse _).
  apply ap_idmap.
Defined. (* data: a homotopy, composed by later proofs *)

(** Therefore the obvious definition is also an equivalence, and the
    inverse function can also be chosen to be [join_sym]. *)
Definition equiv_join_sym (A B : Type) : JoinT A B <~> JoinT B A
  := equiv_homotopic_inverse (equiv_join_sym' A B)
       (join_sym_homotopic A B)
       (join_sym_homotopic B A).

Global Instance isequiv_join_sym A B : IsEquiv (join_sym A B)
  := equiv_isequiv (equiv_join_sym A B).

(** It's also straightforward to directly prove that [join_sym] is an
    equivalence. The above approach is meant to illustrate the Yoneda
    lemma. *)
Definition join_sym_inv A B : join_sym A B o join_sym B A == idmap.
Proof.
  snapply (Join_ind_FFlr (join_sym B A)).
  - reflexivity.
  - reflexivity.
  - intros a b; cbn beta.
    apply equiv_p1_1q.
    refine (ap _ (join_rec_beta_jg _ a b) @ _); cbn.
    refine (ap_V _ (jglue b a) @ _).
    refine (ap inverse (join_rec_beta_jg _ b a) @ _).
    apply inv_V.
Defined. (* data: a homotopy, composed by later proofs *)

(** One can also prove that the join is symmetric using [pushout_sym]
    and [equiv_prod_symm], but this results in an equivalence whose
    inverse isn't of the same form. *)

(** We give a direct proof that [join_sym] is natural. *)
Definition join_sym_nat {A B A' B'} (f : A -> A') (g : B -> B')
  : join_sym A' B' o functor_join f g == functor_join g f o join_sym A B.
Proof.
  snapply Join_ind_FFlFFr.
  1, 2: reflexivity.
  intros a b; cbn beta.
  apply equiv_p1_1q.
  lhs nrefine (ap _ (functor_join_beta_jglue _ _ _ _)).
  lhs napply join_sym_beta_jglue.
  symmetry.
  lhs nrefine (ap _ (join_sym_beta_jglue a b)).
  refine (ap_V _ (jglue b a) @ ap inverse _).
  apply functor_join_beta_jglue.
Defined. (* data: a homotopy, composed by later proofs *)
