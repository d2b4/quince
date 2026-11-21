(** The triple join [TriJoin A B C], which is [JoinT A (JoinT B C)],
    with its three point constructors [join1], [join2], [join3], its
    three path constructors [join12], [join13], [join23] and the
    triangle [join123] relating them. Functions send triangles to
    triangles ([ap_triangle], [ap_trijoin]), and the triple join has an
    induction principle phrased in its constructors alone
    ([trijoin_ind]). The two-variable case is JoinCore and JoinPaths.

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.TriJoin (lines 1-146); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, with
    upstream's definitions and proofs, over Quince's join. Upstream's
    [Join] is [JoinT].

    Contents:
    1. The triple join
    2. Functions send triangles to triangles
    3. The induction principle

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Join.TriJoin (lines 1–146:
    TriJoin and its constructors, ap_triangle, ap_trijoin and its transport
    and inverse forms, trijoin_ind); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 128 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.SyntheticHomotopy Require Import JoinCore JoinPaths.

Local Open Scope path_scope.

(** * 1. The triple join *)

Section TriJoinStructure.
  Context {A B C : Type}.

  Definition TriJoin := JoinT A (JoinT B C).

  Definition join1 : A -> TriJoin := joinl.
  Definition join2 : B -> TriJoin := fun b => (joinr (joinl b)).
  Definition join3 : C -> TriJoin := fun c => (joinr (joinr c)).
  Definition join12 : forall a b, join1 a = join2 b
    := fun a b => jglue a (joinl b).
  Definition join13 : forall a c, join1 a = join3 c
    := fun a c => jglue a (joinr c).
  Definition join23 : forall b c, join2 b = join3 c
    := fun b c => ap joinr (jglue b c).
  Definition join123 : forall a b c, join12 a b @ join23 b c = join13 a c
    := fun a b c => triangle_v a (jglue b c).
End TriJoinStructure.

Arguments TriJoin A B C : clear implicits.

(** The third point constructor lands in the inner join's right side. *)
Example join3_inner {A B C : Type} (c : C)
  : join3 (A := A) (B := B) c = joinr (joinr c)
  := idpath.

(** * 2. Functions send triangles to triangles *)

Definition ap_triangle {X Y} (f : X -> Y)
  {a b c : X} {ab : a = b} {bc : b = c} {ac : a = c} (abc : ab @ bc = ac)
  : ap f ab @ ap f bc = ap f ac
  := (ap_pp f ab bc)^ @ ap (ap f) abc.

(** At a reflexivity triangle, [ap_triangle] is the identity. *)
Example ap_triangle_1 {X Y} (f : X -> Y) (a : X)
  : ap_triangle f (concat_1p (idpath a)) = idpath
  := idpath.

(** This general result abstracts away the situation where [J] is
    [TriJoin A B C], [a] is [joinl a'] for some [a'], [jr] is
    [joinr : JoinT B C -> J], [jg] is [fun w => jglue a' w], and [p] is
    [jglue b c]. By working in this generality, we can do induction on
    [p]. This also allows us to inline the proof of [triangle_v]. *)
Definition ap_trijoin_general {J W P : Type} (f : J -> P)
  (a : J) (jr : W -> J) (jg : forall w, a = jr w)
  {b c : W} (p : b = c)
  : ap f (jg b) @ ap f (ap jr p) = ap f (jg c).
Proof.
  apply ap_triangle.
  induction p.
  apply concat_p1.
Defined. (* data: a 2-path, composed by later proofs *)

(** Functions send the canonical triangles in triple joins to
    triangles. *)
Definition ap_trijoin {A B C P : Type} (f : TriJoin A B C -> P)
  (a : A) (b : B) (c : C)
  : ap f (join12 a b) @ ap f (join23 b c) = ap f (join13 a c).
Proof.
  napply ap_trijoin_general.
Defined. (* data: a 2-path, composed by later proofs *)

Definition ap_trijoin_general_transport {J W P : Type} (f : J -> P)
  (a : J) (jr : W -> J) (jg : forall w, a = jr w)
  {b c : W} (p : b = c)
  : ap_trijoin_general f a jr jg p
    = (1 @@ ap_compose _ f _)^ @ (transport_paths_Fr _ _)^
        @ apD (fun x => ap f (jg x)) p.
Proof.
  induction p.
  unfold ap_trijoin_general; simpl.
  induction (jg b).
  reflexivity.
Defined. (* data: a 3-path, composed by later proofs *)

Definition ap_trijoin_transport {A B C P : Type} (f : TriJoin A B C -> P)
  (a : A) (b : B) (c : C)
  : ap_trijoin f a b c
    = (1 @@ ap_compose _ f _)^ @ (transport_paths_Fr _ _)^
        @ apD (fun x => ap f (jglue a x)) (jglue b c).
Proof.
  napply ap_trijoin_general_transport.
Defined. (* data: a 3-path, composed by later proofs *)

Definition ap_trijoin_general_V {J W P : Type} (f : J -> P)
  (a : J) (jr : W -> J) (jg : forall w, a = jr w)
  {b c : W} (p : b = c)
  : ap_trijoin_general f a jr jg p^
     = (1 @@ (ap (ap f) (ap_V jr p) @ ap_V f _))
         @ moveR_pV _ _ _ (ap_trijoin_general f a jr jg p)^.
Proof.
  induction p.
  unfold ap_trijoin_general; cbn.
  by induction (jg b).
Defined. (* data: a 3-path, composed by later proofs *)

Definition ap_trijoin_V {A B C P : Type} (f : TriJoin A B C -> P)
  (a : A) (b : B) (c : C)
  : ap_triangle f (triangle_v a (jglue b c)^)
     = (1 @@ (ap (ap f) (ap_V joinr _) @ ap_V f _))
         @ moveR_pV _ _ _ (ap_trijoin f a b c)^.
Proof.
  napply ap_trijoin_general_V.
Defined. (* data: a 3-path, composed by later proofs *)

(** * 3. The induction principle *)

(** A lemma that handles the path algebra in the final step. *)
Local Definition trijoin_ind_helper {A BC : Type} (P : JoinT A BC -> Type)
  (a : A) (b c : BC) (bc : b = c)
  (j1' : P (joinl a)) (j2' : P (joinr b)) (j3' : P (joinr c))
  (j12' : jglue a b # j1' = j2') (j13' : jglue a c # j1' = j3')
  (j23' : (ap joinr bc) # j2' = j3')
  (j123' : transport_pp _ (jglue a b) (ap joinr bc) j1'
             @ ap (transport _ (ap joinr bc)) j12' @ j23'
           = transport2 _ (triangle_v a bc) _ @ j13')
  : ((apD (fun x : BC => transport P (jglue a x) j1') bc)^
       @ ap (transport (fun x : BC => P (joinr x)) bc) j12')
      @ ((transport_compose P joinr bc j2') @ j23') = j13'.
Proof.
  induction bc; simpl.
  rewrite transport_pp_1 in j123'.
  cbn in *.
  unfold transport; unfold transport in j123'.
  rewrite ap_idmap; rewrite ap_idmap in j123'.
  rewrite concat_pp_p in j123'.
  apply cancelL in j123'.
  rewrite 2 concat_1p.
  exact j123'.
Qed.

(** An induction principle for the triple join. Note that the
    hypotheses are phrased completely in terms of the "constructors" of
    [TriJoin A B C]. *)
Definition trijoin_ind (A B C : Type) (P : TriJoin A B C -> Type)
  (join1' : forall a, P (join1 a))
  (join2' : forall b, P (join2 b))
  (join3' : forall c, P (join3 c))
  (join12' : forall a b, join12 a b # join1' a = join2' b)
  (join13' : forall a c, join13 a c # join1' a = join3' c)
  (join23' : forall b c, join23 b c # join2' b = join3' c)
  (join123' : forall a b c, transport_pp _ (join12 a b) (join23 b c) (join1' a)
                         @ ap (transport _ (join23 b c)) (join12' a b) @ join23' b c
                       = transport2 _ (join123 a b c) _ @ join13' a c)
  : forall x, P x.
Proof.
  snapply Join_ind.
  - exact join1'.
  - snapply Join_ind.
    + exact join2'.
    + exact join3'.
    + intros b c.
      lhs rapply (transport_compose P).
      apply join23'.
  - intro a.
    snapply Join_ind.
    + simpl. exact (join12' a).
    + simpl. exact (join13' a).
    + intros b c; cbn beta zeta.
      lhs napply (transport_paths_FlFr_D (jglue b c)).
      lhs napply (1 @@ _).
      1: napply Join_ind_beta_jglue.
      apply trijoin_ind_helper, join123'.
Defined. (* computes: the eliminator, judgmental on the points *)

(** Induction computes judgmentally on the points. *)
Example trijoin_ind_join2 {A B C : Type} (P : TriJoin A B C -> Type)
  join1' join2' join3' join12' join13' join23' join123' (b : B)
  : trijoin_ind A B C P join1' join2' join3' join12' join13' join23' join123'
      (join2 b)
    = join2' b
  := idpath.
