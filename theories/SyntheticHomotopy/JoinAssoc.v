(** The associativity of the join. Writing [*] for [JoinT], symmetry
    gives [A * B <~> B * A] and the twist of [JoinTwist] gives
    [A * (B * C) <~> B * (A * C)]; together they give
    [A * (B * C) <~> A * (C * B) <~> C * (A * B) <~> (A * B) * C]
    ([join_assoc]). Both symmetry and the twist are their own inverses,
    so there are fewer maps to define and fewer composites to prove
    homotopic to the identity. Consequences: join powers add
    ([join_join_power]); [join_assoc] is natural, so the join has an
    [Associator]; and the triangle law with the empty type as unit
    ([join_trianglelaw]).

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.JoinAssoc (lines 149-175, 217-311); the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md) and imports Coq-HoTT's WildCat, above
    the kernel line, so it is re-proved here onto Quince's wild
    categories, with upstream's proofs.

    Contents:
    1. The associativity of the join
    2. Naturality of [trijoin_id_sym] and of [join_assoc]
    3. The triangle law

    Layer: SyntheticHomotopy.
    Dependencies: Quince Categories Category, WildCore, WildStrong,
    WildUniverse, WildEquiv, WildEquivInstances, WildNatTrans,
    WildFunctorCat, WildBifunctor, WildMonoidal; SyntheticHomotopy
    JoinCore, JoinFunctor, JoinSym, JoinEmpty, TriJoinInd, TriJoinRec,
    TriJoinRecPath, TriJoinRecNat, TriJoinFunctor, TriJoinFunctorJoin,
    JoinTwist; HoTT Basics, Types, Spaces.Nat.Core.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Categories Require Import Category WildCore WildStrong
  WildUniverse WildEquiv WildEquivInstances WildNatTrans WildFunctorCat
  WildBifunctor WildMonoidal.
From Quince.SyntheticHomotopy Require Import JoinCore JoinFunctor JoinSym
  JoinEmpty TriJoinInd TriJoinRec TriJoinRecPath TriJoinRecNat
  TriJoinFunctor TriJoinFunctorJoin JoinTwist.

Local Open Scope path_scope.
Local Open Scope wild_scope.

(** * 1. The associativity of the join *)

(** [trijoin_twist] corresponds to the permutation (1,2). The
    equivalence corresponding to the permutation (2,3) also plays a key
    role, so we name it here. *)
Definition trijoin_id_sym A B C : TriJoin A B C <~> TriJoin A C B
  := equiv_functor_join equiv_idmap (equiv_join_sym B C).

Arguments trijoin_id_sym : simpl never.

Definition join_assoc A B C : JoinT A (JoinT B C) <~> JoinT (JoinT A B) C.
Proof.
  refine (_ oE trijoin_id_sym _ _ _).
  refine (_ oE equiv_trijoin_twist _ _ _).
  apply equiv_join_sym.
Defined. (* computes: the Example below reduces through it *)

Example join_assoc_joinl (A B C : Type) (a : A)
  : join_assoc A B C (joinl a) = joinl (joinl a)
  := idpath.

Arguments join_assoc : simpl never.

(** As a consequence, we get associativity of powers. *)
Definition join_join_power A n m
  : JoinT (join_power A n) (join_power A m) <~> join_power A (n + m)%nat.
Proof.
  induction n as [|n IHn].
  1: exact (equiv_join_empty_left _).
  simpl. refine (_ oE (join_assoc _ _ _)^-1%equiv).
  exact (equiv_functor_join equiv_idmap IHn).
Defined. (* data: an equivalence, composed by later proofs *)

(** * 2. Naturality of [trijoin_id_sym] and of [join_assoc] *)

(** Naturality of [trijoin_id_sym], using [functor_join]. In this case,
    it's easier to do this version first. *)
Definition trijoin_id_sym_nat {A B C A' B' C'}
  (f : A -> A') (g : B -> B') (h : C -> C')
  : trijoin_id_sym A' B' C' o functor_join f (functor_join g h)
    == functor_join f (functor_join h g) o trijoin_id_sym A B C.
Proof.
  intro x; simpl.
  lhs_V napply functor_join_compose.
  rhs_V napply functor_join_compose.
  apply functor2_join.
  - reflexivity.
  - apply join_sym_nat.
Defined. (* data: a homotopy, composed by later proofs *)

(** Naturality of [trijoin_id_sym], using [functor_trijoin]. *)
Definition trijoin_id_sym_nat' {A B C A' B' C'}
  (f : A -> A') (g : B -> B') (h : C -> C')
  : trijoin_id_sym A' B' C' o functor_trijoin f g h
    == functor_trijoin f h g o trijoin_id_sym A B C.
Proof.
  intro x.
  lhs_V nrefine (ap _ (functor_trijoin_as_functor_join f g h x)).
  rhs_V napply functor_trijoin_as_functor_join.
  apply trijoin_id_sym_nat.
Defined. (* data: a homotopy, composed by later proofs *)

(** Since [join_assoc] is a composite of [join_sym], [trijoin_twist]
    and [trijoin_id_sym], we just use their naturality. *)
Definition join_assoc_nat {A B C A' B' C'}
  (f : A -> A') (g : B -> B') (h : C -> C')
  : join_assoc A' B' C' o functor_join f (functor_join g h)
    == functor_join (functor_join f g) h o join_assoc A B C.
Proof.
  (* We work from right to left, as it is easier to work near the head
     of a term. *)
  intro x.
  unfold join_assoc; cbn.
  (* First we pass the [functor_join]s through the outer [join_sym]. *)
  rhs_V napply join_sym_nat.
  (* Strip off the outer [join_sym]. *)
  apply (ap _).
  (* Next we pass the [functor_join]s through [trijoin_twist]. *)
  rhs_V napply trijoin_twist_nat.
  (* Strip off the [trijoin_twist]. *)
  apply (ap _).
  (* Finally, we pass the [functor_join]s through [trijoin_id_sym]. *)
  apply trijoin_id_sym_nat.
Defined. (* data: a homotopy, composed by later proofs *)

Global Instance join_associator : Associator JoinT.
Proof.
  snapply Build_Associator; simpl.
  - exact join_assoc.
  - snapply Build_Is1Natural.
    intros [[A B] C] [[A' B'] C'] [[f g] h]; cbn.
    apply join_assoc_nat.
Defined. (* data: a natural equivalence *)

(** * 3. The triangle law *)

(** The unitors are in [JoinEmpty], since they do not need
    associativity. Here is a version of the triangle law with
    [trijoin_twist] instead of [join_assoc], and only the right unitor.
    Since the left unitor is defined using [join_sym], the usual
    triangle law follows. *)
Definition join_trianglelaw' A B
  : join_sym B A o functor_join idmap (equiv_join_empty_right A)
      o trijoin_twist A B Empty
    == functor_join idmap (equiv_join_empty_right B).
Proof.
  (* The path algebra is simpler after [functor_join_join_rec] and
     [trijoin_rec_trijoin_twist] than by [Join_ind] three times. *)
  intro x.
  rapply moveR_equiv_M.
  unfold equiv_join_empty_right at 1; cbn.
  lhs napply functor_join_join_rec; cbn.
  lhs napply trijoin_rec_trijoin_twist.
  revert x.
  apply moveR_trijoin_rec.
  snapply Build_TriJoinRecPath; intros; cbn.
  3, 5, 6, 7: by destruct c.
  - reflexivity.
  - reflexivity.
  - apply equiv_p1_1q.
    symmetry.
    lhs napply (ap_compose (functor_join idmap _) _ (join12 a b)).
    lhs napply ap.
    1: apply functor_join_beta_jglue.
    apply join_sym_beta_jglue.
Defined. (* data: a homotopy, composed by later proofs *)

Definition join_trianglelaw : TriangleIdentity JoinT Empty.
Proof.
  intros A B x; cbn.
  lhs napply (functor_join_compose idmap _ idmap _).
  lhs_V napply join_trianglelaw'.
  unfold join_assoc; cbn.
  apply join_sym_nat.
Defined. (* data: a homotopy, composed by later proofs *)
