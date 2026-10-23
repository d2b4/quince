(** The twist equivalence [TriJoin A B C <~> TriJoin B A C]. Maps
    [TriJoin A B C -> P] are, as a 0-groupoid, the recursion data
    [TriJoinRecData A B C P], which are visibly symmetric in [A] and
    [B]; the symmetry is natural in [P], so the Yoneda lemma for
    0-groupoid valued functors gives [equiv_trijoin_twist']. It is
    homotopic to the evident map [trijoin_twist], which is therefore an
    equivalence whose inverse is again [trijoin_twist]
    ([equiv_trijoin_twist]). Precomposing [trijoin_rec f] with
    [trijoin_twist] is [trijoin_rec] of the twisted data
    ([trijoin_rec_trijoin_twist]), and the twist is natural
    ([trijoin_twist_nat]). [JoinAssoc] builds the associativity of the
    join from it.

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.JoinAssoc (lines 1-148, 176-216); the Coq-HoTT
    contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md) and imports Coq-HoTT's WildCat, above
    the kernel line, so it is re-proved here onto Quince's wild
    categories, with upstream's proofs. Composition is diagrammatic, as
    in [WildCore]: Coq-HoTT's [g $o f] is [cat_comp f g], and its
    [natequiv_compose beta alpha] is [natequiv_compose alpha beta].

    Contents:
    1. The twist of recursion data
    2. The twist by the Yoneda lemma
    3. The evident twist
    4. Naturality of the twist

    Layer: SyntheticHomotopy.
    Dependencies: Quince Categories Category, WildCore, WildStrong,
    WildUniverse, WildEquiv, WildEquivInstances, WildNatTrans,
    WildFunctorCat, WildZeroGpd, WildYonedaZeroGpd, WildNatEquiv;
    SyntheticHomotopy JoinCore, JoinFunctor, TriJoinInd, TriJoinRec,
    TriJoinRecPath, TriJoinPrism, TriJoinRecGpd, TriJoinRecNat,
    TriJoinFunctor, TriJoinFunctorJoin; HoTT Basics, Types.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildStrong
  WildUniverse WildEquiv WildEquivInstances WildNatTrans WildFunctorCat
  WildZeroGpd WildYonedaZeroGpd WildNatEquiv.
From Quince.SyntheticHomotopy Require Import JoinCore JoinFunctor
  TriJoinInd TriJoinRec TriJoinRecPath TriJoinPrism TriJoinRecGpd
  TriJoinRecNat TriJoinFunctor TriJoinFunctorJoin.

Local Open Scope path_scope.
Local Open Scope wild_scope.

(** * 1. The twist of recursion data *)

(** First we define a map of 0-groupoids that will underlie the natural
    equivalence. *)
Definition trijoinrecdata_twist (A B C P : Type)
  : trijoinrecdata_0gpd A B C P $-> trijoinrecdata_0gpd B A C P.
Proof.
  snapply Build_Fun01'.
  (* The map of types [TriJoinRecData A B C P -> TriJoinRecData B A C P]: *)
  - cbn.
    intros [f1 f2 f3 f12 f13 f23 f123].
    snapply (Build_TriJoinRecData f2 f1 f3).
    + intros b a; exact (f12 a b)^.
    + exact f23.
    + exact f13.
    + intros a b c; cbn beta.
      apply moveR_Vp.
      symmetry; apply f123.
  (* It respects the paths. *)
  - intros f g h; cbn in *.
    snapply Build_TriJoinRecPath; intros; simpl.
    1, 2, 3, 5, 6: apply h.
    + cbn zeta.
      prism_ind_two g h b a _X_; cbn beta.
      apply concat_p1_1p.
    + cbn beta zeta.
      prism_ind g h b a c; cbn beta.
      by triangle_ind f b a c.
Defined. (* computes: the Example below reads its map *)

Example trijoinrecdata_twist_j1 (A B C P : Type)
  (f : TriJoinRecData A B C P) (b : B)
  : j1 (trijoinrecdata_twist A B C P f) b = j2 f b
  := idpath.

(** This map is its own inverse in the 1-category of 0-groupoids. *)
Definition trijoinrecdata_twist_inv (A B C P : Type)
  : cat_comp (trijoinrecdata_twist A B C P) (trijoinrecdata_twist B A C P)
    $== cat_id _.
Proof.
  intro f; simpl.
  bundle_trijoinrecpath.
  all: intros; cbn.
  - apply inv_V.
  - reflexivity.
  - reflexivity.
  - by triangle_ind f a b c.
Defined. (* data: a wild-category structure or cell *)

(** We get the twist natural equivalence on [TriJoinRecData]. *)
Definition trijoinrecdata_twist_natequiv (A B C : Type)
  : NatEquiv (trijoinrecdata_0gpd_fun A B C) (trijoinrecdata_0gpd_fun B A C).
Proof.
  snapply Build_NatEquiv.
  (* An equivalence of 0-groupoids for each [P]: *)
  - intro P.
    snapply cate_adjointify.
    1, 2: apply trijoinrecdata_twist.
    1, 2: apply trijoinrecdata_twist_inv.
  (* Naturality: *)
  - snapply Build_Is1Natural.
    intros P Q g f; simpl.
    bundle_trijoinrecpath.
    all: intros; cbn.
    + symmetry; apply ap_V.
    + reflexivity.
    + reflexivity.
    + by triangle_ind f b a c.
Defined. (* data: a natural equivalence *)

(** * 2. The twist by the Yoneda lemma *)

(** Combining with the recursion equivalence [trijoin_rec_inv_natequiv]
    and its inverse gives the twist natural equivalence between the
    representable functors. *)
Definition trijoinrecdata_fun_twist (A B C : Type)
  : NatEquiv (opyon_0gpd (TriJoin A B C)) (opyon_0gpd (TriJoin B A C))
  := natequiv_compose (trijoin_rec_inv_natequiv A B C)
       (natequiv_compose (trijoinrecdata_twist_natequiv A B C)
         (trijoin_rec_natequiv B A C)).

(** The Yoneda lemma for 0-groupoid valued functors therefore gives us
    an equivalence between the representing objects. We mark this with
    a prime, since we'll use a homotopic map with a slightly simpler
    definition. *)
Definition equiv_trijoin_twist' (A B C : Type)
  : TriJoin A B C <~> TriJoin B A C.
Proof.
  tapply (opyon_equiv_0gpd (A:=Type)).
  apply trijoinrecdata_fun_twist.
Defined. (* computes: its map is checked below *)

(** It has the nice property that the underlying function of the
    inverse is again [equiv_trijoin_twist'], with arguments permuted. *)
Example trijoin_twist_check1 (A B C : Type)
  : (equiv_trijoin_twist' A B C)^-1 = equiv_fun (equiv_trijoin_twist' B A C)
  := idpath.

(** The definition we end up with is almost the same as the obvious
    one, but has some extra [ap idmap]s in it. *)
Example trijoin_twist_check2 (A B C : Type)
  : equiv_fun (equiv_trijoin_twist' A B C)
    = trijoin_rec {| j1 := join2; j2 := join1; j3 := join3;
      j12 := fun (b : A) (a : B) => (ap idmap (join12 a b))^;
      j13 := fun (b : A) (c : C) => ap idmap (join23 b c);
      j23 := fun (a : B) (c : C) => ap idmap (join13 a c);
      j123 := fun (a : A) (b : B) (c : C) =>
               moveR_Vp _ _ _ (ap_triangle idmap (join123 b a c))^ |}
  := idpath.

(** * 3. The evident twist *)

(** The next two give the obvious definition. *)
Definition trijoin_twist_recdata (A B C : Type)
  : TriJoinRecData A B C (TriJoin B A C)
  := Build_TriJoinRecData join2 join1 join3
       (fun a b => (join12 b a)^) join23 join13
       (fun a b c => moveR_Vp _ _ _ (join123 b a c)^).

Definition trijoin_twist (A B C : Type)
  : TriJoin A B C -> TriJoin B A C
  := trijoin_rec (trijoin_twist_recdata A B C).

(** [trijoin_twist] computes nicely on [joinr]. *)
Example trijoin_twist_joinr (A B C : Type)
  : trijoin_twist A B C o joinr = functor_join idmap joinr
  := idpath.

(** The obvious definition is homotopic to the definition via the
    Yoneda lemma. *)
Definition trijoin_twist_homotopic (A B C : Type)
  : trijoin_twist A B C == equiv_trijoin_twist' A B C.
Proof.
  symmetry.
  (* Both sides are [trijoin_rec] applied to [TriJoinRecData]: *)
  apply (fmap (B := hom (TriJoin A B C) (TriJoin B A C)) trijoin_rec).
  bundle_trijoinrecpath; intros; cbn.
  1: refine (ap inverse _).
  1, 2, 3: apply ap_idmap.
  generalize (join123 b a c).
  generalize (join23 (A:=B) a c).
  generalize (join13 (B:=A) b c).
  generalize (join12 (C:=C) b a).
  generalize (join3 (A:=B) (B:=A) c).
  generalize (join2 (A:=B) (C:=C) a).
  generalize (join1 (B:=A) (C:=C) b).
  intros k1 k2 k3 k12 k13 k23 k123.
  induction k12, k23, k123.
  reflexivity.
Defined. (* data: a homotopy, composed by later proofs *)

(** Therefore the obvious definition is also an equivalence, and the
    inverse function can also be chosen to be [trijoin_twist]. *)
Definition equiv_trijoin_twist (A B C : Type)
  : TriJoin A B C <~> TriJoin B A C
  := equiv_homotopic_inverse (equiv_trijoin_twist' A B C)
       (trijoin_twist_homotopic A B C)
       (trijoin_twist_homotopic B A C).

(** * 4. Naturality of the twist *)

(** Anything of the form [trijoin_rec f o trijoin_twist A B C] is
    [trijoin_rec] applied to some [TriJoinRecData]. *)
Definition trijoin_rec_trijoin_twist {A B C P} (f : TriJoinRecData B A C P)
  : trijoin_rec f o trijoin_twist A B C
    == trijoin_rec (trijoinrecdata_twist _ _ _ _ f).
Proof.
  (* We first replace [trijoin_twist] with [equiv_trijoin_twist']. *)
  transitivity (trijoin_rec f o equiv_trijoin_twist' A B C).
  1: exact (fun x => ap (trijoin_rec f) (trijoin_twist_homotopic A B C x)).
  (* The left side is the twist natural transformation applied to the
     identity, followed by postcomposition; naturality says that is the
     natural transformation applied to [trijoin_rec f]. *)
  refine ((isnat_natequiv (trijoinrecdata_fun_twist B A C)
             (trijoin_rec f : hom (TriJoin B A C) P) _)^$ $@ _).
  change (?L $== ?R) with
    ((trijoin_rec (trijoinrecdata_twist B A C P
       (trijoin_rec_inv (trijoin_rec f))) : hom (TriJoin A B C) P) $== R).
  refine (fmap (B := hom (TriJoin A B C) P) trijoin_rec _).
  refine (fmap (trijoinrecdata_twist B A C P) _).
  apply trijoin_rec_beta.
Defined. (* data: a homotopy, composed by later proofs *)

(** Naturality of [trijoin_twist], with [functor_trijoin]. *)
Definition trijoin_twist_nat' {A B C A' B' C'}
  (f : A -> A') (g : B -> B') (h : C -> C')
  : trijoin_twist A' B' C' o functor_trijoin f g h
    == functor_trijoin g f h o trijoin_twist A B C.
Proof.
  intro x.
  rhs napply trijoin_rec_trijoin_twist.
  napply trijoin_rec_functor_trijoin.
Defined. (* data: a homotopy, composed by later proofs *)

(** And with [functor_join]. *)
Definition trijoin_twist_nat {A B C A' B' C'}
  (f : A -> A') (g : B -> B') (h : C -> C')
  : trijoin_twist A' B' C' o functor_join f (functor_join g h)
    == functor_join g (functor_join f h) o trijoin_twist A B C.
Proof.
  intro x.
  lhs nrefine (ap _ (functor_trijoin_as_functor_join f g h x)).
  rhs napply functor_trijoin_as_functor_join.
  apply trijoin_twist_nat'.
Defined. (* data: a homotopy, composed by later proofs *)
