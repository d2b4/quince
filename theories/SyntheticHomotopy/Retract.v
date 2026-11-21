(** Retracts of a type. A retract of [X] is a type [A] with maps
    [r : X -> A] and [s : A -> X] such that [r o s] is the identity of
    [A]. The identity is one; retracts compose with equivalences on
    either side; a retract of the domain of a map commuting with it
    gives retracts of the map's fibres; a retract of a contractible type
    is contractible. Under univalence a path of retracts is an
    equivalence of their types commuting with the two maps and the
    homotopy ([equiv_path_retractof]).

    Categories/WildGroupoid has retractions of a morphism in a wild
    category; these are retracts of a type.

    Adapted from Coq-HoTT (commit fd312335), module Idempotents, lines
    1–132 (section "Retracts"); the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md), so
    it is re-proved here.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Idempotents (lines 1–132: RetractOf,
    retractof_equiv, retractof_hfiber, PathRetractOf, equiv_path_retractof);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 852 upstream lines;
    adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Homotopy.IdentitySystems.

Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

(** * Retracts *)

(** A *retract* of a type [X] is a type [A] equipped with a pair of morphisms [r : X -> A] and [s : A -> X] such that the composite [r o s] is the identity of [A]. *)

Record RetractOf {X : Type} :=
  { retract_type : Type ;
    retract_retr : X -> retract_type ;
    retract_sect : retract_type -> X ;
    retract_issect : retract_retr o retract_sect == idmap }.

Arguments RetractOf X : clear implicits.

Arguments retract_type / .
Arguments retract_retr / .
Arguments retract_sect / .
Arguments retract_issect / .

(** For example, here is the identity retraction. *)
Definition idmap_retractof (X : Type) : RetractOf X
  := Build_RetractOf X X idmap idmap (fun _ => 1).

(** Retractions can be composed with equivalences on either side. *)
Definition retractof_equiv {X Y : Type} (f : X -> Y) `{feq : IsEquiv _ _ f}
: RetractOf X -> RetractOf Y.
Proof.
  intros [A r s H]; refine (Build_RetractOf Y A (r o f^-1) (f o s) _); intros x.
  exact (ap r (eissect f (s x)) @ H x).
Defined. (* data: a retract; its maps are computed with *)

Definition retractof_equiv' {X Y : Type} (f : X <~> Y)
: RetractOf X -> RetractOf Y
  := retractof_equiv f.

Definition equiv_retractof {X : Type} (R : RetractOf X)
           {B : Type} (f : retract_type R -> B) `{feq : IsEquiv _ _ f}
: RetractOf X.
Proof.
  destruct R as [A r s H]; refine (Build_RetractOf X B (f o r) (s o f^-1) _); intros x.
  exact (ap f (H (f^-1 x)) @ eisretr f x).
Defined. (* data: a retract; its maps are computed with *)

Definition equiv_retractof' {X : Type} (R : RetractOf X)
           {B : Type} (f : retract_type R <~> B)
: RetractOf X
  := equiv_retractof R f.

(** A commuting retract of the domain of map induces a retract of its fibers. *)
Definition retractof_hfiber {X Y : Type} (R : RetractOf X) (f : X -> Y)
           (g : retract_type R -> Y) (p : g o retract_retr R == f)
           (y : Y)
: RetractOf (hfiber f y).
Proof.
  destruct R as [A r s H]; simpl in *.
  simple refine (Build_RetractOf (hfiber f y) (hfiber g y) _ _ _).
  - intros [x q].
    exists (r x).
    exact (p x @ q).
  - intros [a q].
    exists (s a).
    exact ((p (s a))^ @ ap g (H a) @ q).
  - intros [a q].
    simple refine (path_sigma' _ _ _).
    + exact (H a).
    + abstract (
        rewrite transport_paths_Fl, !concat_p_pp, concat_pp_V, concat_Vp, concat_1p;
        reflexivity).
Defined. (* data: a retract; its maps are computed with *)

(** Retraction preserves contractibility **)
Definition contr_retracttype {X : Type} (R : RetractOf X ) (contra : Contr X) : Contr (retract_type R )
  := contr_retract (retract_retr R) (retract_sect R) (retract_issect R).

(** Like any record type, [RetractOf X] is equivalent to a nested sigma-type.  We use a product at one place in the middle, rather than a sigma, to simplify the next proof. *)
Definition issig_retractof (X : Type)
: { A : Type & {r : X -> A & {s : A -> X & r o s == idmap }}}
  <~> RetractOf X.
Proof.
  issig.
Defined. (* data: an equivalence; its map is computed with *)

(* Path spaces of types of retractions *)
Definition PathRetractOf (X : Type) (R' R : RetractOf X)
  := { Ap : retract_type R' <~> retract_type R &
     { rp : Ap o retract_retr R' == retract_retr R &
     { sp : retract_sect R' o Ap^-1 == retract_sect R &
            forall a, ap Ap (retract_issect R' (Ap^-1 a))
                         @ eisretr Ap a
                      = rp (retract_sect R' (Ap^-1 a))
                           @ ap (retract_retr R) (sp a)
                           @ retract_issect R a } } }.

Definition equiv_path_retractof `{ua : Univalence} {X : Type}
           (R' R : RetractOf X)
  : PathRetractOf X R' R <~> R' = R.
Proof.
  revert R' R; apply (equiv_path_issig_contr (issig_retractof X)).
  { intros [A [r [s H]]]; cbn.
    exists equiv_idmap.
    exists (fun x => 1%path).
    exists (fun x => 1%path).
    cbn. exact (fun a => equiv_p1_1q (ap_idmap (H a))). }
  intros [A [r [s H]]]; cbn.
  unfold PathRetractOf.
  contr_sigsig A (equiv_idmap A); cbn.
  contr_sigsig r (fun x:X => idpath (r x)); cbn.
  contr_sigsig s (fun x:A => idpath (s x)); cbn.
  refine (contr_equiv' {K : r o s == idmap & H == K} _).
  apply equiv_functor_sigma_id; intros K.
  apply equiv_functor_forall_id; intros a; cbn.
  apply equiv_concat_lr.
  - exact (concat_p1 _ @ ap_idmap (H a)).
  - symmetry; apply concat_1p.
Defined. (* data: an equivalence; its map is computed with *)

Definition path_retractof `{ua : Univalence} {X : Type} {R' R : RetractOf X}
           Ap rp sp Hp
  : R' = R
  := equiv_path_retractof R' R (Ap;rp;sp;Hp).

(** Composing a retract with an equivalence of the ambient type keeps
    its type and composes the maps. *)
Example retractof_equiv_sect {X Y : Type} (f : X <~> Y) (R : RetractOf X)
  (a : retract_type R)
  : retract_sect (retractof_equiv' f R) a = f (retract_sect R a)
  := idpath.

(** A retract of the domain of a map retracts its fibres, by its retraction on the point. *)
Example retractof_hfiber_retr {X Y : Type} (R : RetractOf X) (f : X -> Y)
  (g : retract_type R -> Y) (p : g o retract_retr R == f) (y : Y) (x : X) (q : f x = y)
  : (retract_retr (retractof_hfiber R f g p y) (x; q)).1 = retract_retr R x
  := idpath.

(** The identity retract of [nat] retracts each number to itself. *)
Example idmap_retractof_nat (n : nat) : retract_retr (idmap_retractof nat) n = n
  := idpath.
