(** Colimits of diagrams of types. A colimit of [D] is a type with a
    universal cocone under [D]; every diagram has one, [Colimit D], the
    coequalizer of the source and target maps of the diagram, with a
    point [colim i x] for each point of each type and a path
    [colimp i j g x] along each edge. Its induction and recursion
    principles compute on the paths ([Colimit_ind_beta_colimp],
    [Colimit_rec_beta_colimp]), and recursion is an equivalence from
    cocones to maps out of the colimit ([equiv_colimit_rec]), so the
    colimit is universal. SyntheticHomotopy/ColimitConcreteFunctor has
    the maps of colimits that maps of diagrams induce.

    Categories/Diagram has colimits in a precategory; these are colimits
    in the universe, the dual of SyntheticHomotopy/Limit.

    Adapted from Coq-HoTT (commit fd312335), module Colimits.Colimit
    (lines 1–200); the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here, over Combinatorics/Graph's [PreGraph] and the
    kernel's [Coeq].

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Colimits.Colimit (lines 1–200:
    IsColimit, Colimit, colim, colimp, Colimit_ind, Colimit_rec and their
    computation on colimp, Colimit_rec_homotopy, equiv_colimit_rec,
    iscolimit_colimit); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 368
    upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Coeq.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram Cocone.

Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** * Colimits *)

(** ** Abstract definition *)

(** A colimit is the extremity of a cocone. *)

Class IsColimit {G : PreGraph} (D : Diagram G) (Q : Type) := {
  iscolimit_cocone :: Cocone D Q;
  iscolimit_unicocone : UniversalCocone iscolimit_cocone;
}.

Coercion iscolimit_cocone : IsColimit >-> Cocone.

Arguments Build_IsColimit {G D Q} C H : rename.
Arguments iscolimit_cocone {G D Q} C : rename.
Arguments iscolimit_unicocone {G D Q} H : rename.

(** [cocone_postcompose_inv] is defined for convenience: it is only the inverse of [cocone_postcompose]. It allows to recover the map [h] from a cocone [C']. *)

Definition cocone_postcompose_inv {G : PreGraph} {D : Diagram G} {Q X}
  (H : IsColimit D Q) (C' : Cocone D X) : Q -> X
  := @equiv_inv _ _ _ (iscolimit_unicocone H X) C'.

(** ** Existence of colimits *)

(** Every diagram has a colimit. It could be described as the following HIT
<<
  HIT Colimit {G : PreGraph} (D : Diagram G) : Type :=
  | colim : forall i, D i -> Colimit D
  | colimp : forall i j (f : edge G i j) (x : D i) : colim j (D _f f x) = colim i x
  .
>>
but we instead describe it as the coequalizer of the source and target maps of the diagram. The source type in the coequalizer ought to be:
<<
{x : sig D & {y : sig D & {f : edge G x.1 y.1 & D _f f x.2 = y.2}}}
>>
However we notice that the path type forms a contractible component, so we can use the more efficient:
<<
{x : sig D & {j : G & edge G x.1 j}}
>>
*)

Definition Colimit {G : PreGraph} (D : Diagram G) : Type :=
  @Coeq
    {x : sig D & {j : G & edge G x.1 j}}
    (sig D)
    (fun t => t.1)
    (fun t => (t.2.1; D _f t.2.2 t.1.2))
  .

Definition colim {G : PreGraph} {D : Diagram G} (i : G) (x : D i) : Colimit D :=
  coeq (i ; x).

Definition colimp {G : PreGraph} {D : Diagram G} (i j : G) (f : edge G i j) (x : D i)
  : colim j (D _f f x) = colim i x
  := (cglue ((i; x); j; f))^.

(** To obtain a path [colim j (D _f f x) = colim j (D _f f y)] from a path [x = y], one can either use [ap (D _f f)] followed by [ap (colim j)], or conjugate [ap (colim i)] by [colimp i j f]. These paths are equivalent. *)

Definition ap_colim_homotopic {G : PreGraph} {D : Diagram G} {i j : G}
  (f : edge G i j) {x y : D i} (p : x = y)
  : ap (colim j) (ap (D _f f) p)
    = colimp i j f x @ ap (colim i) p @ (colimp i j f y)^.
Proof.
  lhs_V napply ap_compose.
  exact (ap_homotopic (colimp _ _ _) p).
Qed.

Definition Colimit_ind {G : PreGraph} {D : Diagram G} (P : Colimit D -> Type)
  (q : forall i x, P (colim i x))
  (pp_q : forall (i j : G) (g: edge G i j) (x : D i),
    (@colimp G D i j g x) # (q j (D _f g x)) = q i x)
  : forall w, P w.
Proof.
  srapply Coeq_ind.
  - intros [x i].
    exact (q x i).
  - intros [[i x] [j f]].
    cbn in f; cbn.
    apply moveR_transport_p.
    symmetry.
    exact (pp_q _ _ _ _).
Defined. (* data: an eliminator; it computes on [colim] *)

Definition Colimit_ind_beta_colimp {G : PreGraph} {D : Diagram G}
  (P : Colimit D -> Type) (q : forall i x, P (colim i x))
  (pp_q : forall (i j: G) (g: edge G i j) (x: D i),
    @colimp G D i j g x # q _ (D _f g x) = q _ x)
  (i j : G) (g : edge G i j) (x : D i)
  : apD (Colimit_ind P q pp_q) (colimp i j g x) = pp_q i j g x.
Proof.
  refine (apD_V _ _ @ _).
  apply moveR_equiv_M.
  apply moveR_equiv_M.
  refine (Coeq_ind_beta_cglue _ _ _ _ @ _).
  symmetry.
  apply moveL_transport_p_V.
Qed.

Definition Colimit_rec {G : PreGraph} {D : Diagram G} (P : Type) (C : Cocone D P)
  : Colimit D -> P.
Proof.
  srapply (Colimit_ind _ C).
  intros i j g x.
  refine (transport_const _ _ @ _).
  apply legs_comm.
Defined. (* data: the recursor; it computes on [colim] *)

Definition Colimit_rec_beta_colimp {G : PreGraph} {D : Diagram G}
  (P : Type) (C : Cocone D P) (i j : G) (g: edge G i j) (x: D i)
  : ap (Colimit_rec P C) (colimp i j g x) = legs_comm C i j g x.
Proof.
  rapply (cancelL (transport_const (colimp i j g x) _)).
  srapply ((apD_const (Colimit_ind (fun _ => P) C _) (colimp i j g x))^ @ _).
  exact (Colimit_ind_beta_colimp (fun _ => P) C _ i j g x).
Qed.

Arguments colim : simpl never.
Arguments colimp : simpl never.

(** The natural cocone to the colimit. *)

Definition cocone_colimit {G : PreGraph} (D : Diagram G) : Cocone D (Colimit D)
  := Build_Cocone colim colimp.

(** Given a cocone [C] and [f : Colimit D -> P] inducing a "homotopic" cocone, [Colimit_rec P C] is homotopic to [f]. *)

Definition Colimit_rec_homotopy {G : PreGraph} {D : Diagram G} (P : Type)
  (C : Cocone D P) (f : Colimit D -> P)
  (h_obj : forall i, legs C i == f o colim i)
  (h_comm : forall i j (g : edge G i j) x,
      legs_comm C i j g x @ h_obj i x = h_obj j ((D _f g) x) @ ap f (colimp i j g x))
  : Colimit_rec P C == f.
Proof.
  snapply Colimit_ind.
  - simpl. exact h_obj.
  - cbn beta; intros i j g x.
    transport_paths FlFr.
    lhs napply (Colimit_rec_beta_colimp _ _ _ _ _ _ @@ 1).
    apply h_comm.
Defined. (* computes: on [colim] it is [h_obj], which [isequiv_colimit_rec] uses *)

(** "Homotopic" cocones induces homotopic maps. *)

Definition Colimit_rec_homotopy' {G : PreGraph} {D : Diagram G} (P : Type)
  (C1 C2 : Cocone D P)
  (h_obj : forall i, legs C1 i == legs C2 i)
  (h_comm : forall i j (g : edge G i j) x,
      legs_comm C1 i j g x @ h_obj i x = h_obj j (D _f g x) @ legs_comm C2 i j g x)
  : Colimit_rec P C1 == Colimit_rec P C2.
Proof.
  snapply Colimit_rec_homotopy.
  - exact h_obj.
  - intros i j g x.
    rhs napply (1 @@ Colimit_rec_beta_colimp _ _ _ _ _ _).
    apply h_comm.
Defined. (* computes: on [colim] it is [h_obj] *)

(** [Colimit_rec] is an equivalence. *)

#[export] Instance isequiv_colimit_rec `{Funext} {G : PreGraph}
  {D : Diagram G} (P : Type)
  : IsEquiv (Colimit_rec (D:=D) P).
Proof.
  srapply isequiv_adjointify.
  - exact (cocone_postcompose (cocone_colimit D)).
  - intro f.
    apply path_forall.
    snapply Colimit_rec_homotopy.
    1: reflexivity.
    intros; cbn.
    apply concat_p1_1p.
  - intros [].
    srapply path_cocone.
    1: reflexivity.
    intros; cbn.
    apply equiv_p1_1q.
    apply Colimit_rec_beta_colimp.
Defined. (* data: an instance of IsEquiv, whose inverse is computed with *)

Definition equiv_colimit_rec `{Funext} {G : PreGraph} {D : Diagram G} (P : Type)
  : Cocone D P <~> (Colimit D -> P) := Build_Equiv _ _ _ (isequiv_colimit_rec P).

(** It follows that the HIT Colimit is an abstract colimit. *)

#[export] Instance unicocone_colimit `{Funext} {G : PreGraph} (D : Diagram G)
  : UniversalCocone (cocone_colimit D).
Proof.
  srapply Build_UniversalCocone; intro Y.
  (* The goal is to show that [cocone_postcompose (cocone_colimit D)] is an equivalence, but that's the inverse to the equivalence we just defined. *)
  exact (isequiv_inverse (equiv_colimit_rec Y)).
Defined. (* data: an instance of IsEquiv, whose inverse is [Colimit_rec] *)

#[export] Instance iscolimit_colimit `{Funext} {G : PreGraph} (D : Diagram G)
  : IsColimit D (Colimit D)
  := Build_IsColimit _ (unicocone_colimit D).

(** The colimit's point of [x : D i] is [colim i x]. *)
Example cocone_colimit_legs {G : PreGraph} (D : Diagram G) (i : G) (x : D i)
  : cocone_colimit D i x = colim i x
  := idpath.

(** Recursion sends [colim i x] to the leg of the cocone at [x]. *)
Example Colimit_rec_colim {G : PreGraph} {D : Diagram G} (P : Type)
  (C : Cocone D P) (i : G) (x : D i)
  : Colimit_rec P C (colim i x) = C i x
  := idpath.
