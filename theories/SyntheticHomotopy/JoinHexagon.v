(** The hexagon laws for the join. Precomposing [trijoin_rec f] with
    [trijoin_id_sym] is [trijoin_rec] of permuted data
    ([trijoin_rec_id_sym]). With the analogous fact for the twist, the
    Yoneda lemma for 0-groupoids shows that the twist, the permutation
    (1,2), and [trijoin_id_sym], the permutation (2,3), compose to an
    element of order three ([hexagon_join_twist_sym]). Pasting a
    naturality square of [join_sym] gives a square between
    [join_assoc]s ([square_join_sym_assoc_twist]), and pasting the
    defining square of [join_assoc] gives the hexagon axiom of the
    symmetric monoidal structure ([hexagon_join_assoc_sym]).

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.JoinAssoc (lines 312-435); the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md) and imports Coq-HoTT's WildCat, above
    the kernel line, so it is re-proved here onto Quince's wild
    categories, with upstream's proofs.

    Contents:
    1. Precomposition with [trijoin_id_sym]
    2. The hexagons

    Layer: SyntheticHomotopy.
    Dependencies: Quince Categories Category, WildCore, WildStrong,
    WildUniverse, WildEquiv, WildEquivInstances, WildZeroGpd,
    WildYonedaZeroGpd; SyntheticHomotopy JoinCore, JoinRecData,
    JoinFunctor, JoinSym, TriJoinInd, TriJoinRec, TriJoinRecPath,
    TriJoinPrism, TriJoinRecNat, TriJoinFunctorJoin, JoinTwist,
    JoinAssoc; HoTT Basics, Types.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildStrong
  WildUniverse WildEquiv WildEquivInstances WildZeroGpd WildYonedaZeroGpd.
From Quince.SyntheticHomotopy Require Import JoinCore JoinRecData
  JoinFunctor JoinSym TriJoinInd TriJoinRec TriJoinRecPath TriJoinPrism
  TriJoinRecNat TriJoinFunctorJoin JoinTwist JoinAssoc.

Local Open Scope path_scope.
Local Open Scope wild_scope.

(** * 1. Precomposition with [trijoin_id_sym] *)

(** The transformation on [TriJoinRecData] corresponding to
    precomposition with [trijoin_id_sym], as in the next result. *)
Definition trijoinrecdata_id_sym {A B C P} (f : TriJoinRecData A B C P)
  : TriJoinRecData A C B P.
Proof.
  snapply (Build_TriJoinRecData (j1 f) (j3 f) (j2 f)); intros.
  - apply (j13 f).
  - apply (j12 f).
  - symmetry; apply (j23 f).
  - cbn beta. apply moveR_pV; symmetry.
    apply (j123 f).
Defined. (* computes: the Example below reads its fields *)

Example trijoinrecdata_id_sym_j2 {A B C P} (f : TriJoinRecData A B C P)
  (c : C)
  : j2 (trijoinrecdata_id_sym f) c = j3 f c
  := idpath.

(** This is analogous to [trijoin_rec_trijoin_twist], with
    [trijoin_twist] replaced by [trijoin_id_sym]. *)
Definition trijoin_rec_id_sym {A B C P} (f : TriJoinRecData A C B P)
  : trijoin_rec f o trijoin_id_sym A B C
    == trijoin_rec (trijoinrecdata_id_sym f).
Proof.
  (* First we use [functor_join_join_rec] on the left. *)
  etransitivity.
  { refine (cat_postwhisker (A:=Type) (trijoin_rec f) _).
    apply functor_join_join_rec. }
  unfold join_sym_recdata, jl, jr, jg.
  (* And now we use naturality of the second [trijoin_rec] on the
     left. *)
  refine ((trijoin_rec_nat A B C (trijoin_rec f) _)^$ $@ _).
  refine (fmap (B := hom (TriJoin A B C) P) trijoin_rec _).
  1: exact _.
  (* Finally, we provide the needed [TriJoinRecPath]. *)
  bundle_trijoinrecpath; intros; cbn.
  - apply trijoin_rec_beta_join13.
  - apply trijoin_rec_beta_join12.
  - lhs refine (ap _ (ap_V _ _)).
    lhs refine (ap_V (trijoin_rec f) _).
    apply (ap inverse).
    apply trijoin_rec_beta_join23.
  - unfold prism'.
    rewrite ap_trijoin_V.
    rewrite trijoin_rec_beta_join123.
    set (f' := f).
    destruct f as [f1 f2 f3 f12 f13 f23 f123]; cbn.
    generalize (f123 a c b).
    generalize (trijoin_rec_beta_join23 f' c b); cbn.
    generalize (f23 c b).
    generalize (trijoin_rec_beta_join13 f' a b); cbn.
    generalize (f13 a b).
    generalize (trijoin_rec_beta_join12 f' a c); cbn.
    generalize (f12 a c); cbn.
    intros p12 beta12 p13 beta13 p23 beta23 p123.
    induction beta12, beta13, beta23; cbn.
    rewrite 3 concat_p1, concat_1p.
    reflexivity.
Defined. (* data: a homotopy, composed by later proofs *)

(** * 2. The hexagons *)

(** Our first hexagon law. Writing [*] for [JoinT], it says that the
    diagram
<<
    A * (B * C) -> A * (C * B) -> C * (A * B)
        |                            |
        v                            v
    B * (A * C) -> B * (C * A) -> C * (B * A)
>>
    commutes, where every arrow is [trijoin_twist _ _ _] or
    [trijoin_id_sym _ _ _], alternating around the hexagon. These are
    the permutations (1,2) and (2,3) of the symmetric group on three
    letters, each its own inverse; the law says their composite has
    order three, the only other relation of this presentation of [S_3].
    Every object in the diagram is parenthesized in the same way. *)
Definition hexagon_join_twist_sym A B C
  : trijoin_id_sym C A B o trijoin_twist A C B o trijoin_id_sym A B C
    == trijoin_twist B C A o trijoin_id_sym B A C o trijoin_twist A B C.
Proof.
  (* It's enough to show that both sides induce the same natural
     transformation under the covariant Yoneda embedding, i.e., after
     postcomposing with a general function [f]. *)
  tapply (opyon_faithful_0gpd (A:=Type)).
  intros P f.
  (* We replace [f] by [trijoin_rec t] for generic [t], which allows
     induction later. *)
  pose proof (p := issect_trijoin_rec_inv f).
  intro x; refine ((p _)^ @ _ @ p _); clear p.
  generalize (trijoin_rec_inv f) as t.
  intro t; clear f.
  (* Now we use how these maps postcompose with [trijoin_rec]. *)
  lhs rapply trijoin_rec_id_sym.
  lhs rapply trijoin_rec_trijoin_twist.
  lhs rapply trijoin_rec_id_sym.
  rhs rapply trijoin_rec_trijoin_twist.
  rhs rapply trijoin_rec_id_sym.
  rhs rapply trijoin_rec_trijoin_twist.
  revert x.
  nrefine (fmap (B := hom (TriJoin A B C) P) trijoin_rec _); [exact _ |].
  bundle_trijoinrecpath; intros; cbn.
  1, 2, 3: reflexivity.
  by triangle_ind t c b a.
Defined. (* data: a homotopy, composed by later proofs *)

(** Next we paste a naturality square of [join_sym] on the right:
<<
    A * (B * C) -> A * (C * B) -> C * (A * B) -> (A * B) * C
        |                            |                |
        v                            v                v
    B * (A * C) -> B * (C * A) -> C * (B * A) -> (B * A) * C
>>
    The new horizontal maps are [join_sym _ _] and the new vertical map
    is [functor_join (join_sym A B) idmap]. Both horizontal composites
    are then definitionally [join_assoc _ _ _], so the statement is
    about a square. *)
Definition square_join_sym_assoc_twist A B C
  : functor_join (join_sym A B) idmap o join_assoc A B C
    == join_assoc B A C o trijoin_twist A B C.
Proof.
  unfold join_assoc; cbn.
  intro x; lhs_V rapply join_sym_nat.
  apply ap.
  apply hexagon_join_twist_sym.
Defined. (* data: a homotopy, composed by later proofs *)

(** Finally, we paste the defining square of [join_assoc] on the left,
    to get the hexagon axiom of the symmetric monoidal structure:
<<
    A * (C * B) -> A * (B * C) -> (A * B) * C
         |              |              |
         v              v              v
    (A * C) * B -> B * (A * C) -> (B * A) * C
>>
    The right-hand square is the previous rectangle compressed
    horizontally. In the left-hand square, the new vertical map is
    [join_assoc A C B] and the horizontal maps are
    [trijoin_id_sym A C B] and [join_sym (JoinT A C) B]. *)
Definition hexagon_join_assoc_sym A B C
  : functor_join (join_sym A B) idmap o join_assoc A B C
      o trijoin_id_sym A C B
    == join_assoc B A C o join_sym (JoinT A C) B o join_assoc A C B.
Proof.
  intro x.
  refine (square_join_sym_assoc_twist A B C _ @ _).
  apply ap.
  simpl.
  symmetry.
  exact (eissect (equiv_join_sym B (JoinT A C)) _).
Defined. (* data: a homotopy, composed by later proofs *)
