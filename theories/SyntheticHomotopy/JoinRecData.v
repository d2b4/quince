(** The data of a map out of a join, [JoinRecData A B P]: maps
    [A -> P] and [B -> P] and a path between their values at each pair.
    [join_rec] turns such data into a map out of [JoinT A B], and
    [join_rec_inv] restricts a map out of the join to its data. Without
    function extensionality the two are inverse only as maps of
    0-groupoids, so the data come with their own paths,
    [JoinRecPath]: [join_rec_inv] is split surjective ([join_rec_beta])
    and injective up to homotopy ([isinj_join_rec_inv]). Last, the
    tactics [interval_ind] and [square_ind], which reduce goals about
    data and their paths to the trivial case by path induction.

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.Core (lines 175-294); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, with
    upstream's definitions and proofs. Upstream types [join_rec] with
    WildCat's [$->], which for types is the function type; here it is
    written [->].

    Contents:
    1. Recursion data and [join_rec]
    2. Paths of recursion data
    3. Path induction on intervals and squares

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Join.Core (lines 175–294:
    JoinRecData, join_rec, join_rec_inv, JoinRecPath, join_rec_beta,
    isinj_join_rec_inv, square_ind and its tactics); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 96 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.SyntheticHomotopy Require Import JoinCore.

Local Open Scope path_scope.

(** * 1. Recursion data and [join_rec] *)

Record JoinRecData {A B P : Type} := {
    jl : A -> P;
    jr : B -> P;
    jg : forall a b, jl a = jr b;
  }.

Arguments JoinRecData : clear implicits.
Arguments Build_JoinRecData {A B P}%_type_scope (jl jr jg)%_function_scope.

(** We use the name [join_rec] for the version of [Join_rec] defined on
    this data. *)
Definition join_rec {A B P : Type} (f : JoinRecData A B P)
  : JoinT A B -> P
  := Join_rec (jl f) (jr f) (jg f).

Example join_rec_joinl {A B P : Type} (f : JoinRecData A B P) (a : A)
  : join_rec f (joinl a) = jl f a
  := idpath.

Definition join_rec_beta_jg {A B P : Type} (f : JoinRecData A B P)
  (a : A) (b : B)
  : ap (join_rec f) (jglue a b) = jg f a b
  := Join_rec_beta_jglue _ _ _ a b.

(** We're next going to define a map in the other direction. We do it
    via showing that [JoinRecData] is a 0-coherent 1-functor to [Type].
    [JoinRecGpd] shows that it is a 1-functor to 0-groupoids. *)
Definition joinrecdata_fun {A B P Q : Type} (g : P -> Q)
  (f : JoinRecData A B P)
  : JoinRecData A B Q.
Proof.
  snapply Build_JoinRecData.
  - exact (g o jl f).
  - exact (g o jr f).
  - exact (fun a b => ap g (jg f a b)).
Defined. (* computes: its components are read off *)

Example joinrecdata_fun_jl {A B P Q : Type} (g : P -> Q)
  (f : JoinRecData A B P) (a : A)
  : jl (joinrecdata_fun g f) a = g (jl f a)
  := idpath.

(** The join itself has canonical [JoinRecData]. *)
Definition joinrecdata_join (A B : Type) : JoinRecData A B (JoinT A B)
  := Build_JoinRecData joinl joinr jglue.

Example joinrecdata_join_jr (A B : Type) (b : B)
  : jr (joinrecdata_join A B) b = joinr b
  := idpath.

(** Combining these gives a function going in the opposite direction
    to [join_rec]. *)
Definition join_rec_inv {A B P : Type} (f : JoinT A B -> P)
  : JoinRecData A B P
  := joinrecdata_fun f (joinrecdata_join A B).

Example join_rec_inv_jl {A B P : Type} (f : JoinT A B -> P) (a : A)
  : jl (join_rec_inv f) a = f (joinl a)
  := idpath.

(** Under [Funext], [join_rec] and [join_rec_inv] should be inverse
    equivalences. We'll avoid [Funext] and show that they are
    equivalences of 0-groupoids, where we choose the path structures
    carefully. *)

(** * 2. Paths of recursion data *)

(** Under [Funext], this type will be equivalent to the identity type.
    But without [Funext], this definition will be more useful. *)
Record JoinRecPath {A B P : Type} {f g : JoinRecData A B P} := {
    hl : forall a, jl f a = jl g a;
    hr : forall b, jr f b = jr g b;
    hg : forall a b, jg f a b @ hr b = hl a @ jg g a b;
  }.

Arguments JoinRecPath {A B P} f g.

(** In the special case where the first two components of [f] and [g]
    agree definitionally, [hl] and [hr] can be identity paths, and [hg]
    simplifies slightly. *)
Definition bundle_joinrecpath {A B P : Type} {jl' : A -> P}
  {jr' : B -> P} {f g : forall a b, jl' a = jr' b}
  (h : forall a b, f a b = g a b)
  : JoinRecPath (Build_JoinRecData jl' jr' f) (Build_JoinRecData jl' jr' g).
Proof.
  snapply Build_JoinRecPath.
  1, 2: reflexivity.
  intros; apply equiv_p1_1q, h.
Defined. (* computes: its components are read off *)

Example bundle_joinrecpath_hl {A B P : Type} {jl' : A -> P}
  {jr' : B -> P} {f g : forall a b, jl' a = jr' b}
  (h : forall a b, f a b = g a b) (a : A)
  : hl (bundle_joinrecpath h) a = idpath
  := idpath.

(** A tactic that helps us apply the previous result. *)
Ltac bundle_joinrecpath :=
  hnf;
  match goal with |- JoinRecPath ?F ?G =>
    refine (bundle_joinrecpath (f:=jg F) (g:=jg G) _) end.

(** Using [JoinRecPath], we can restate the beta rule for [join_rec].
    This says that [join_rec_inv] is split surjective. *)
Definition join_rec_beta {A B P : Type} (f : JoinRecData A B P)
  : JoinRecPath (join_rec_inv (join_rec f)) f
  := bundle_joinrecpath (join_rec_beta_jg f).

(** [join_rec_inv] is essentially injective, as a map between
    0-groupoids. *)
Definition isinj_join_rec_inv {A B P : Type} {f g : JoinT A B -> P}
  (h : JoinRecPath (join_rec_inv f) (join_rec_inv g))
  : f == g
  := Join_ind_FlFr _ _ (hl h) (hr h) (hg h).

(** * 3. Path induction on intervals and squares *)

(** We now introduce several lemmas and tactics that will dispense with
    some routine goals. The idea is that a generic interval can be
    assumed to be trivial on the first vertex, and a generic square can
    be assumed to be the identity on the domain edge. In order to apply
    the [paths_ind] and [square_ind] lemmas that make this precise, we
    need to generalize various terms in the goal. *)

(** This destructs a three component term [f], generalizes each piece
    evaluated appropriately, and clears all pieces. *)
Ltac generalize_three f a b :=
  let fg := fresh in let fr := fresh in let fl := fresh in
  destruct f as [fl fr fg]; cbn;
  generalize (fg a b); clear fg;
  generalize (fr b); clear fr;
  generalize (fl a); clear fl.

(** For [f : JoinRecData A B P], if we have [a] and [b] and are trying
    to prove a statement only involving [jl f a], [jr f b] and
    [jg f a b], we can assume [jr f b] is [jl f a] and that [jg f a b]
    is reflexivity. This is just path induction, but it requires
    generalizing the goal appropriately. *)
Ltac interval_ind f a b :=
  generalize_three f a b;
  (* We really only wanted two of them generalized here, so we intro
     one. *)
  intro f;
  apply paths_ind.

(** Similarly, for [h : JoinRecPath f g], if we have [a] and [b] and are
    trying to prove a goal only involving [h] and [g] evaluated at those
    points, we can assume that [g] is [f] and that [h] is
    "reflexivity". For this, we first define a lemma that is like "path
    induction on h", and then a tactic that uses it. *)
Definition square_ind {P : Type} (a b : P) (ab : a = b)
  (Q : forall (a' b' : P) (ab' : a' = b') (ha : a = a') (hb : b = b')
    (k : ab @ hb = ha @ ab'), Type)
  (s : Q a b ab idpath idpath (equiv_p1_1q idpath))
  : forall a' b' ab' ha hb k, Q a' b' ab' ha hb k.
Proof.
  intros.
  destruct ha, hb.
  revert k; equiv_intro (equiv_p1_1q (p:=ab) (q:=ab')) k'; destruct k'.
  destruct ab.
  exact s.
Defined. (* computes: at the trivial square it returns its datum *)

(** [square_ind] at the trivial square returns its datum. *)
Example square_ind_trivial {P : Type} (a : P)
  (Q : forall (a' b' : P) (ab' : a' = b') (ha : a = a') (hb : a = b')
    (k : 1 @ hb = ha @ ab'), Type)
  (s : Q a a 1 1 1 (equiv_p1_1q 1))
  : square_ind a a 1 Q s a a 1 1 1 (equiv_p1_1q 1) = s
  := idpath.

(* [g] should be the codomain of [h]. *)
Ltac square_ind g h a b :=
  generalize_three h a b;
  generalize_three g a b;
  apply square_ind.
