(** Long exact sequences. A long [k]-exact sequence over a successor
    structure [N] is a family of pointed types with maps
    [S n.+1 ->* S n], each consecutive pair [k]-exact
    ([LongExactSequence]). Truncation takes a purely exact one to a
    [Tr k]-exact one ([trunc_les]), and one can replace it by an
    objectwise equivalent family whose squares commute ([les_pequiv]).
    A purely exact [F -> X -> Y] gives the long purely exact sequence of
    its iterated loop spaces over [N3], with the connecting maps of
    SyntheticHomotopy/ConnectingMap ([loops_les]), and its truncation
    the long exact sequence of homotopy groups as pointed sets
    ([Pi_les_pset]). Fibre sequences with fibre [F] over [Y] are the
    pointed maps from [Y] into the universe pointed at [F]
    ([classify_fiberseq]).

    Re-proved from Coq-HoTT (commit fd312335), module
    Homotopy.ExactSequence, lines 615–689; the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md). Upstream's [fmap (pTr k)] and
    [fmap (iterated_loops n)] of Coq-HoTT's WildCat (above the kernel
    line) are Hierarchy/PointedTrunc's [ptr_fmap k] and
    SyntheticHomotopy/LoopsFunctor's [iloops_fun n]; upstream's
    [FinIndOn] (of Coq-HoTT's Spaces.Finite.Tactics, Hierarchy/FinInduction's, not imported) is
    a case split on [Fin 3] by [destruct].

    Contents:
    1. Long exact sequences
    2. The long exact sequence of loop spaces and homotopy groups
    3. Classifying fibre sequences

    Layer: SyntheticHomotopy.
    Dependencies: Hierarchy PointedMap, PointedTrunc, ObjectClassifier;
    SyntheticHomotopy LoopsFunctor, SuccessorStructure, ExactSequence,
    FiberSequence, ConnectingMap, IdentityModality; HoTT Basics, Types,
    Pointed.Core, Pointed.Loops, Pointed.pEquiv, Truncations.Core.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops Pointed.pEquiv
  Modalities.Modality Truncations.Core.
From Quince.Hierarchy Require Import PointedMap PointedTrunc ObjectClassifier.
From Quince.SyntheticHomotopy Require Import LoopsFunctor SuccessorStructure ExactSequence
  FiberSequence ConnectingMap IdentityModality.

Local Open Scope pointed_scope.
Local Open Scope succ_scope.

(** * 1. Long exact sequences *)

Record LongExactSequence (k : Modality) (N : SuccStr) : Type :=
{
  les_carrier : N -> pType;
  les_fn : forall n, les_carrier n.+1 ->* les_carrier n;
  les_isexact :: forall n, IsExact k (les_fn n.+1) (les_fn n)
}.

Coercion les_carrier : LongExactSequence >-> Funclass.
Arguments les_fn {k N} S n : rename.

(** Long exact sequences are preserved by truncation. *)
Definition trunc_les `{Univalence} (k : trunc_index) {N : SuccStr}
  (S : LongExactSequence purely N)
  : LongExactSequence (Tr k) N
  := Build_LongExactSequence
       (Tr k) N (fun n => pTr k.+1 (S n))
       (fun n => ptr_fmap k.+1 (les_fn S n)) _.

Example trunc_les_fn_tr `{Univalence} (k : trunc_index) {N : SuccStr}
  (S : LongExactSequence purely N) (n : N) (x : S n.+1)
  : les_fn (trunc_les k S) n (tr x) = tr (les_fn S n x)
  := idpath.

(** A long exact sequence can be replaced by an objectwise pointed
    equivalent one, provided we are given maps [g] making the squares
    commute. *)
Definition les_pequiv {O : Modality} {N : SuccStr} (S : LongExactSequence O N)
  (C : N -> pType) (e : forall n, C n <~>* S n)
  (g : forall n, C n.+1 ->* C n)
  (p : forall n, e n o* g n ==* les_fn S n o* e n.+1)
  : LongExactSequence O N
  := Build_LongExactSequence O N C g
       (fun n => isexact_square_if O (e n.+1.+1) (e n.+1) (e n) (p n.+1) (p n)).

Example les_pequiv_fn {O : Modality} {N : SuccStr} (S : LongExactSequence O N)
  (C : N -> pType) (e : forall n, C n <~>* S n)
  (g : forall n, C n.+1 ->* C n)
  (p : forall n, e n o* g n ==* les_fn S n o* e n.+1) (n : N)
  : les_fn (les_pequiv S C e g p) n = g n
  := idpath.

(** * 2. The long exact sequence of loop spaces and homotopy groups *)

Definition loops_carrier (F X Y : pType) (n : N3) : pType :=
  match n with
  | (n, inl (inl (inl x))) => Empty_ind _ x
  | (n, inl (inl (inr tt))) => iterated_loops n Y
  | (n, inl (inr tt)) => iterated_loops n X
  | (n, inr tt) => iterated_loops n F
  end.

Example loops_carrier_base (F X Y : pType) (n : nat)
  : loops_carrier F X Y (n, inl (inl (inr tt))) = iterated_loops n Y
  := idpath.

(** Starting from a fiber sequence, we can obtain a long purely-exact
    sequence of loop spaces. *)
Definition loops_les {F X Y : pType}
  (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f}
  : LongExactSequence purely N3.
Proof.
  srefine (Build_LongExactSequence purely N3 (loops_carrier F X Y) _ _).
  all: intros [n [[[[]|[]]|[]]|[]]]; cbn.
  { exact (iloops_fun n f). }
  { exact (iloops_fun n i). }
  { exact (connecting_map (iloops_fun n i) (iloops_fun n f)). }
  all: exact _.
Defined. (* computes: the Example below reduces through it *)

Example loops_les_fn_base {F X Y : pType}
  (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f} (n : nat)
  : les_fn (loops_les i f) (n, inl (inl (inr tt))) = iloops_fun n f
  := idpath.

(** And from that, a long exact sequence of homotopy groups, expressed
    as a sequence of pointed sets. *)
Definition Pi_les_pset `{Univalence} {F X Y : pType}
  (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f}
  : LongExactSequence (Tr (-1)) N3
  := trunc_les (-1) (loops_les i f).

Example Pi_les_pset_carrier `{Univalence} {F X Y : pType}
  (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f} (n : N3)
  : Pi_les_pset i f n = pTr 0 (loops_carrier F X Y n)
  := idpath.

(** * 3. Classifying fibre sequences *)

(** Fiber sequences correspond to pointed maps into the universe. *)
Definition classify_fiberseq `{Univalence} {Y F : pType@{u}}
  : (Y ->* [Type@{u}, F]) <~> { X : pType@{u} & FiberSeq F X Y }.
Proof.
  refine (_ oE _).
  (** To apply [equiv_sigma_pfibration] we need to invert the
      equivalence on the fiber. *)
  { do 2 (rapply equiv_functor_sigma_id; intro).
    exact equiv_pequiv_inverse. }
  exact ((equiv_sigma_assoc _ _)^-1 oE equiv_sigma_pfibration).
Defined. (* data: an equivalence *)
