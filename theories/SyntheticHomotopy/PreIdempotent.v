(** Splittings and pre-idempotents. A splitting of an endomap
    [f : X -> X] is a retract [(A, r, s)] of [X] with [s o r == f]. A
    pre-idempotent is a map with [f (f x) = f x] for every [x], which is
    idempotence in sets. Pre-idempotence passes along homotopies; on a
    set every pre-idempotent splits, through its fixed points; and
    (Escardó) a weakly constant pre-idempotent splits, and so does one
    whose types [f x = x] are collapsible, with a section that is an
    embedding; conversely a splitting by an embedding makes them
    collapsible.

    Adapted from Coq-HoTT (commit fd312335), module Idempotents, lines
    134–249 (sections "Splittings" and "Pre-idempotents"); the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here; upstream's
    [Constant] (Truncations.Constant, also outside the core) is
    Hierarchy/ConditionallyConstant.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Idempotents (lines 134–249:
    retract_idem, Splitting, IsPreIdempotent, PreIdempotent,
    split_preidem_set, split_preidem_wconst, split_preidem_splitsupp,
    splitsupp_split_isemb); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    852 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core
  Modalities.Modality.
From Quince.Hierarchy Require Import ConditionallyConstant.
From Quince.SyntheticHomotopy Require Import Retract.

Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

(** *** Splittings *)

(** If an endomap [f : X -> X] arises from a retract as [s o r], we say that that retract is a *splitting* of [f]. *)

Definition retract_idem {X : Type} (R : RetractOf X)
: (X -> X)
  := retract_sect R o retract_retr R.

Arguments retract_idem {_} _ / x .

Definition Splitting {X : Type} (f : X -> X)
  := { R : RetractOf X & retract_idem R == f}.

(** For example, here is the canonical splitting of the identity. *)
Definition splitting_idmap (X : Type) : @Splitting X idmap
  := (idmap_retractof X ; fun _ => 1).

(** *** Pre-idempotents *)

(** An "idempotent" is a map that at least "ought" to be splittable.  The naive definition of idempotent, which is correct in set-level mathematics, is a morphism [f : X -> X] such that [forall x, f (f x) = f x].  We will call this a "pre-idempotent". *)

Class IsPreIdempotent {X : Type} (f : X -> X)
  := isidem : forall x, f (f x) = f x.

Arguments isidem {X} f {_} x.

Definition ispreidem_homotopic {X : Type}
           (f : X -> X) `{IsPreIdempotent _ f} {g : X -> X} (p : f == g)
: IsPreIdempotent g.
Proof.
  intros x; refine (_ @ isidem f x @ p x).
  refine (_ @ (p (f x))^).
  apply ap; symmetry; apply p.
Defined. (* computes: QuasiIdempotent's isqidem_homotopic unfolds it *)

Arguments ispreidem_homotopic / .

Definition PreIdempotent (X : Type) := { f : X -> X & IsPreIdempotent f }.
Definition preidempotent_pr1 {X : Type} : PreIdempotent X -> X -> X := pr1.
Coercion preidempotent_pr1 : PreIdempotent >-> Funclass.

Instance ispreidem_preidem {X : Type} (f : PreIdempotent X)
: IsPreIdempotent f
  := f.2.

(** The identity function has a canonical structure of a pre-idempotent. *)
Instance ispreidem_idmap (X : Type) : @IsPreIdempotent X idmap
  := fun _ => 1.

Definition preidem_idmap (X : Type) : PreIdempotent X.
Proof.
  exists idmap; exact _.
Defined. (* data: a pre-idempotent; its map is computed with *)

(** Any pre-idempotent on a set splits. *)
Definition split_preidem_set (X : Type) `{IsHSet X} (f : PreIdempotent X)
: Splitting f.
Proof.
  simple refine (Build_RetractOf X { x : X & f x = x }
                                 (fun x => (f x ; isidem f x)) pr1 _ ; _).
  - intros [x p]; simpl.
    apply path_sigma with p; simpl.
    apply path_ishprop.
  - simpl. intros x; reflexivity.
Defined. (* data: a splitting; its retract is computed with *)

(** Any weakly constant pre-idempotent splits (Escardó) *)
Definition split_preidem_wconst (X : Type) (f : PreIdempotent X)
           `{WeaklyConstant _ _ f}
: Splitting f.
Proof.
  simple refine (Build_RetractOf X (FixedBy f)
                                 (fun x => (f x ; isidem f x)) pr1 _ ; _).
  - intros x; apply path_ishprop.
  - simpl. intros x; reflexivity.
Defined. (* data: a splitting; its retract is computed with *)

(** If [f] is pre-idempotent and [f x = x] is collapsible for all [x], then [f] splits (Escardó). *)
Definition split_preidem_splitsupp (X : Type) (f : PreIdempotent X)
           (ss : forall x, Collapsible (f x = x))
: Splitting f.
Proof.
  simple refine (Build_RetractOf X { x : X & FixedBy (@collapse (f x = x) _) }
                                 _ pr1 _ ; _).
  - intros x; exists (f x); unfold FixedBy.
    exists (collapse (isidem f x)).
    apply wconst.
  - intros [x [p q]]; simpl.
    apply path_sigma with p.
    apply path_ishprop.
  - simpl. intros x; reflexivity.
Defined. (* data: a splitting; its retract is computed with *)

(** Moreover, in this case the section is an embedding. *)
Definition isemb_split_preidem_splitsupp (X : Type) (f : PreIdempotent X)
           (ss : forall x, Collapsible (f x = x))
: IsEmbedding (retract_sect (split_preidem_splitsupp X f ss).1).
Proof.
  apply istruncmap_mapinO_tr; exact _.
Qed.

(** Conversely, if [f] splits with a section that is an embedding, then (it is pre-idempotent and) [f x = x] is collapsible for all [x] (Escardó). *)
Definition splitsupp_split_isemb (X : Type) (f : X -> X) (S : Splitting f)
           `{IsEmbedding (retract_sect S.1)}
: forall x, Collapsible (f x = x).
Proof.
  intros x. destruct S as [[A r s H] K]; simpl in *.
  assert (c1 : f x = x -> { a : A & s a = x }).
  { intros p; exists (r x).
    exact (K x @ p). }
  assert (c2 : { a : A & s a = x } -> f x = x).
  { intros [a q].
    exact ((K x)^ @ ap (s o r) q^ @ ap s (H a) @ q). }
  exists (c2 o c1).
  apply wconst_through_hprop.
Defined. (* data: a collapsing map of each [f x = x] *)

(** The identity's splitting is the identity retract, and its witness
    of pre-idempotence is reflexivity. *)
Example splitting_idmap_sect (X : Type) (x : X)
  : retract_sect (splitting_idmap X).1 x = x
  := idpath.

Example isidem_preidem_idmap (X : Type) (x : X) : isidem (preidem_idmap X) x = idpath
  := idpath.

(** On a set, a pre-idempotent splits through its fixed points: [x]
    retracts to [f x] with its witness. *)
Example split_preidem_set_retr (X : Type) `{IsHSet X} (f : PreIdempotent X) (x : X)
  : retract_retr (split_preidem_set X f).1 x = (f x; isidem f x)
  := idpath.
