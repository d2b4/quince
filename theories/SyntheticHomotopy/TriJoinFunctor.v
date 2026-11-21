(** Functoriality of the triple join. Recursion data precompose with a
    triple of maps ([trijoinrecdata_tricomp]), respecting paths of data
    and homotopies of the maps. Precomposing the canonical data gives
    [functor_trijoin f g h : TriJoin A B C -> TriJoin A' B' C'], which
    preserves composites and identities up to homotopy, respects
    homotopies, and is an equivalence when [f], [g], [h] are
    ([equiv_functor_trijoin]).

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.TriJoin (lines 717-834); the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md) and imports Coq-HoTT's WildCat, above
    the kernel line, so it is re-proved here onto Quince's wild
    categories, with upstream's proofs. Upstream's [k $o h] is
    [cat_comp h k] here.

    Contents:
    1. Precomposition of recursion data
    2. Functoriality of the triple join

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Join.TriJoin (lines 717–834:
    trijoinrecdata_tricomp, functor_trijoin, its laws, equiv_functor_trijoin);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 104 upstream lines;
    adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Tactics.
From Quince.Categories Require Import Category WildCore WildStrong WildUniverse
  WildZeroGpd.
From Quince.SyntheticHomotopy Require Import TriJoinInd TriJoinRec
  TriJoinRecPath TriJoinRecGpd TriJoinRecNat.

Local Open Scope path_scope.
Local Open Scope wild_scope.


(** * 1. Precomposition of recursion data *)

(** We can precompose [k : TriJoinRecData] with a triple of maps. *)
Definition trijoinrecdata_tricomp {A B C A' B' C' P}
  (k : TriJoinRecData A B C P)
  (f : A' -> A) (g : B' -> B) (h : C' -> C)
  : TriJoinRecData A' B' C' P
  := {| j1 := j1 k o f; j2 := j2 k o g; j3 := j3 k o h;
       j12 := fun a b => j12 k (f a) (g b);
       j13 := fun a c => j13 k (f a) (h c);
       j23 := fun b c => j23 k (g b) (h c);
       j123 := fun a b c => j123 k (f a) (g b) (h c); |}.

Example trijoinrecdata_tricomp_j3 {A B C A' B' C' P}
  (k : TriJoinRecData A B C P)
  (f : A' -> A) (g : B' -> B) (h : C' -> C) (c : C')
  : j3 (trijoinrecdata_tricomp k f g h) c = j3 k (h c)
  := idpath.

(** Precomposition with a triple respects paths. *)
Definition trijoinrecdata_tricomp_0fun {A B C A' B' C' P}
  {k l : TriJoinRecData A B C P} (p : k $== l)
  (f : A' -> A) (g : B' -> B) (h : C' -> C)
  : trijoinrecdata_tricomp k f g h $== trijoinrecdata_tricomp l f g h.
Proof.
  (* This line is not needed, but clarifies the proof. *)
  unfold trijoinrecdata_tricomp; destruct p.
  (* E.g., the first goal is [j1 k (f a) = j1 l (f a)], solved by
     [h1 p (f a)]: we precompose all fields of [p] with [f], [g] and
     [h]. *)
  snapply Build_TriJoinRecPath; intros; cbn; apply_hyp.
Defined. (* data: a path of data, composed by later proofs *)

(** Homotopies between the triple are also respected. *)
Definition trijoinrecdata_tricomp2 {A B C A' B' C' P}
  (k : TriJoinRecData A B C P)
  {f f' : A' -> A} {g g' : B' -> B} {h h' : C' -> C}
  (p : f == f') (q : g == g') (r : h == h')
  : trijoinrecdata_tricomp k f g h $== trijoinrecdata_tricomp k f' g' h'.
Proof.
  snapply Build_TriJoinRecPath; intros; cbn.
  - apply ap, p.
  - apply ap, q.
  - apply ap, r.
  - induction (p a), (q b); by apply equiv_p1_1q.
  - induction (p a), (r c); by apply equiv_p1_1q.
  - induction (q b), (r c); by apply equiv_p1_1q.
  - induction (p a), (q b), (r c); apply prism_id.
Defined. (* data: a path of data, composed by later proofs *)

(** * 2. Functoriality of the triple join *)

(** To define [functor_trijoin], we simply precompose the canonical
    [TriJoinRecData] with [f], [g] and [h]. For example, this has
    [j1 := join1 o f] and [j12 := fun a b => join12 (f a) (g b)]. *)
Definition functor_trijoin {A B C A' B' C'}
  (f : A -> A') (g : B -> B') (h : C -> C')
  : TriJoin A B C -> TriJoin A' B' C'
  := trijoin_rec (trijoinrecdata_tricomp (trijoinrecdata_trijoin A' B' C')
                    f g h).

Example functor_trijoin_join2 {A B C A' B' C'}
  (f : A -> A') (g : B -> B') (h : C -> C') (b : B)
  : functor_trijoin f g h (join2 b) = join2 (g b)
  := idpath.

(** We use [functor_trijoin] to express a partial functoriality of
    [trijoin_rec] in [A], [B] and [C]. *)
Definition trijoin_rec_functor_trijoin {A B C A' B' C' P}
  (k : TriJoinRecData A' B' C' P)
  (f : A -> A') (g : B -> B') (h : C -> C')
  : trijoin_rec k o functor_trijoin f g h
    == trijoin_rec (trijoinrecdata_tricomp k f g h).
Proof.
  (* On the left, we use naturality of the [trijoin_rec] inside
     [functor_trijoin]: *)
  refine ((trijoin_rec_nat _ _ _ _ _)^$ $@ _).
  refine (fmap (B := hom (TriJoin A B C) P) trijoin_rec _).
  (* Just to clarify to the reader what is going on: *)
  change (?L $-> ?R)
    with (trijoinrecdata_tricomp (trijoin_rec_inv (trijoin_rec k)) f g h $-> R).
  exact (trijoinrecdata_tricomp_0fun (trijoin_rec_beta k) f g h).
Defined. (* data: a homotopy, composed by later proofs *)

(** Now we have all of the tools to efficiently prove functoriality. *)

Definition functor_trijoin_compose {A B C A' B' C' A'' B'' C''}
  (f : A -> A') (g : B -> B') (h : C -> C')
  (f' : A' -> A'') (g' : B' -> B'') (h' : C' -> C'')
  : functor_trijoin (f' o f) (g' o g) (h' o h)
    == functor_trijoin f' g' h' o functor_trijoin f g h.
Proof.
  symmetry.
  napply trijoin_rec_functor_trijoin.
Defined. (* data: a homotopy, composed by later proofs *)

Definition functor_trijoin_idmap {A B C}
  : functor_trijoin idmap idmap idmap
    == (idmap : TriJoin A B C -> TriJoin A B C).
Proof.
  apply moveR_trijoin_rec.
  change (trijoinrecdata_trijoin A B C
          $== trijoinrecdata_fun idmap (trijoinrecdata_trijoin A B C)).
  symmetry.
  exact (fmap_id (trijoinrecdata_0gpd A B C) _ (trijoinrecdata_trijoin A B C)).
Defined. (* data: a homotopy, composed by later proofs *)

Definition functor2_trijoin {A B C A' B' C'}
  {f f' : A -> A'} {g g' : B -> B'} {h h' : C -> C'}
  (p : f == f') (q : g == g') (r : h == h')
  : functor_trijoin f g h == functor_trijoin f' g' h'.
Proof.
  unfold functor_trijoin.
  refine (fmap (B := hom (TriJoin A B C) (TriJoin A' B' C')) trijoin_rec _).
  exact (trijoinrecdata_tricomp2 _ p q r).
Defined. (* data: a homotopy, composed by later proofs *)

Global Instance isequiv_functor_trijoin {A B C A' B' C'}
  (f : A -> A') `{!IsEquiv f}
  (g : B -> B') `{!IsEquiv g}
  (h : C -> C') `{!IsEquiv h}
  : IsEquiv (functor_trijoin f g h).
Proof.
  (* This proof is almost identical to the proof of
     [isequiv_functor_join]. *)
  snapply isequiv_adjointify.
  - exact (functor_trijoin f^-1 g^-1 h^-1).
  - etransitivity.
    1: symmetry; apply functor_trijoin_compose.
    etransitivity.
    1: exact (functor2_trijoin (eisretr f) (eisretr g) (eisretr h)).
    apply functor_trijoin_idmap.
  - etransitivity.
    1: symmetry; apply functor_trijoin_compose.
    etransitivity.
    1: exact (functor2_trijoin (eissect f) (eissect g) (eissect h)).
    exact functor_trijoin_idmap.
Defined. (* data: the inverse and its homotopies *)

Definition equiv_functor_trijoin {A B C A' B' C'}
  (f : A <~> A') (g : B <~> B') (h : C <~> C')
  : TriJoin A B C <~> TriJoin A' B' C'
  := Build_Equiv _ _ (functor_trijoin f g h) _.

Example equiv_functor_trijoin_join1 {A B C A' B' C'}
  (f : A <~> A') (g : B <~> B') (h : C <~> C') (a : A)
  : equiv_functor_trijoin f g h (join1 a) = join1 (f a)
  := idpath.
