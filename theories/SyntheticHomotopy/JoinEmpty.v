(** The empty type is a unit for the join, on either side, naturally;
    join powers of a type, [n.+1] copies of it with [A] itself at
    [n = 0] ([iterated_join]) or [n] copies starting from [Empty]
    ([join_power]), and the equivalence between the two; and recursion
    out of a join of joins in two variables ([Join_rec2]).

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.Core (lines 901-998); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md) and imports Coq-HoTT's WildCat, above
    the kernel line, so it is re-proved here onto Quince's wild
    categories, with upstream's proofs.

    Contents:
    1. The empty type as a unit
    2. Join powers
    3. Double recursion

    Layer: SyntheticHomotopy.
    Dependencies: Quince Categories Category, WildCore, WildStrong,
    WildUniverse, WildEquiv, WildEquivInstances, WildNatTrans,
    WildNatEquiv, WildBifunctor, WildMonoidal; SyntheticHomotopy
    JoinCore, JoinRecData, JoinFunctor, JoinSym; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Categories Require Import Category WildCore WildStrong
  WildUniverse WildEquiv WildEquivInstances WildNatTrans WildNatEquiv
  WildBifunctor WildMonoidal.
From Quince.SyntheticHomotopy Require Import JoinCore JoinRecData
  JoinFunctor JoinSym.

Local Open Scope path_scope.
Local Open Scope wild_scope.

(** * 1. The empty type as a unit *)

Definition equiv_join_empty_right A : JoinT A Empty <~> A.
Proof.
  snapply equiv_adjointify.
  - apply join_rec; snapply (Build_JoinRecData idmap); contradiction.
  - exact joinl.
  - reflexivity.
  - snapply Join_ind; [reflexivity| |]; contradiction.
Defined. (* computes: its map is checked below *)

Example equiv_join_empty_right_joinl (A : Type) (a : A)
  : equiv_join_empty_right A (joinl a) = a
  := idpath.

Definition equiv_join_empty_left A : JoinT Empty A <~> A
  := equiv_join_empty_right _ oE equiv_join_sym _ _.

Example equiv_join_empty_left_joinr (A : Type) (a : A)
  : equiv_join_empty_left A (joinr a) = a
  := idpath.

Global Instance join_right_unitor : RightUnitor JoinT Empty.
Proof.
  snapply Build_NatEquiv.
  - exact equiv_join_empty_right.
  - snapply Build_Is1Natural.
    intros A B f.
    cbn -[equiv_join_empty_right].
    snapply Join_ind_FlFr.
    + intro a.
      reflexivity.
    + intros [].
    + intros a [].
Defined. (* data: a natural equivalence *)

Global Instance join_left_unitor : LeftUnitor JoinT Empty.
Proof.
  snapply Build_NatEquiv.
  - exact equiv_join_empty_left.
  - snapply Build_Is1Natural.
    intros A B f x.
    cbn -[equiv_join_empty_right].
    rhs_V rapply (isnat_natequiv join_right_unitor).
    cbn -[equiv_join_empty_right].
    apply ap, join_sym_nat.
Defined. (* data: a natural equivalence *)

Arguments equiv_join_empty_right : simpl never.

(** * 2. Join powers *)

(** The join of [n.+1] copies of a type. This is convenient because it
    produces [A] definitionally when [n] is [0]. We annotate the
    universes to reduce universe variables. *)
Definition iterated_join (A : Type@{u}) (n : nat) : Type@{u}
  := nat_iter n (JoinT A) A.

Example iterated_join_1 (A : Type)
  : iterated_join A 1 = JoinT A A
  := idpath.

(** The join of [n] copies of a type. This is sometimes convenient for
    proofs by induction as it gives a trivial base case. *)
Definition join_power (A : Type@{u}) (n : nat) : Type@{u}
  := nat_iter n (JoinT A) (Empty : Type@{u}).

Example join_power_0 (A : Type)
  : join_power A 0 = Empty
  := idpath.

Definition equiv_join_powers (A : Type) (n : nat)
  : join_power A n.+1 <~> iterated_join A n.
Proof.
  induction n as [|n IHn]; simpl.
  - exact (equiv_join_empty_right A).
  - exact (equiv_functor_join equiv_idmap IHn).
Defined. (* data: an equivalence *)

(** * 3. Double recursion *)

Section Rec2.
  Context {A B C D : Type} (P : Type)
    (P_AC : A -> C -> P) (P_AD : A -> D -> P) (P_BC : B -> C -> P)
    (P_BD : B -> D -> P)
    (P_gAx : forall a c d, P_AC a c = P_AD a d)
    (P_gBx : forall b c d, P_BC b c = P_BD b d)
    (P_gxC : forall c a b, P_AC a c = P_BC b c)
    (P_gxD : forall d a b, P_AD a d = P_BD b d)
    (P_g : forall a b c d,
      P_gAx a c d @ P_gxD d a b = P_gxC c a b @ P_gBx b c d).

  Definition Join_rec2 : JoinT A B -> JoinT C D -> P.
  Proof.
    intros x y; revert x.
    snapply Join_rec.
    1: intros a; exact (Join_rec (P_AC a) (P_AD a) (P_gAx a) y).
    1: intros b; exact (Join_rec (P_BC b) (P_BD b) (P_gBx b) y).
    intros a b.
    revert y.
    snapply Join_ind_FlFr.
    1: intros c; exact (P_gxC c a b).
    1: intros d; exact (P_gxD d a b).
    intros c d.
    simpl.
    lhs napply whiskerR.
    1: apply Join_rec_beta_jglue.
    rhs napply whiskerL.
    2: apply Join_rec_beta_jglue.
    exact (P_g a b c d).
  Defined. (* computes: on points, as checked below *)

  Example Join_rec2_joinl_joinr (a : A) (d : D)
    : Join_rec2 (joinl a) (joinr d) = P_AD a d
    := idpath.

End Rec2.
