(** The recursion principle of the triple join: bundled data
    [TriJoinRecData A B C P], maps out of the three types with paths and
    triangles between them, give a map [trijoin_rec] out of
    [TriJoin A B C], which computes on the points and, up to the beta
    paths, on the paths and the triangle. Restricting a map out of the
    triple join to its data is [trijoin_rec_inv]. The two-variable case
    is JoinRecData, which should be read first.

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.TriJoin (lines 147-257); the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, with
    upstream's definitions and proofs. The codomain of [trijoin_rec],
    WildCat's [$->] for types, is written [->].

    Contents:
    1. The recursion principle and its beta rules
    2. Restricting a map to its data

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Join.TriJoin (lines 147–257:
    TriJoinRecData, trijoin_rec and its beta rules, trijoinrecdata_fun,
    trijoinrecdata_trijoin, trijoin_rec_inv); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 98 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.SyntheticHomotopy Require Import JoinCore TriJoinInd.

Local Open Scope path_scope.

(** * 1. The recursion principle and its beta rules *)

(** We bundle up the arguments into a record. *)
Record TriJoinRecData {A B C P : Type} := {
    j1 : A -> P;
    j2 : B -> P;
    j3 : C -> P;
    j12 : forall a b, j1 a = j2 b;
    j13 : forall a c, j1 a = j3 c;
    j23 : forall b c, j2 b = j3 c;
    j123 : forall a b c, j12 a b @ j23 b c = j13 a c;
  }.

Arguments TriJoinRecData : clear implicits.
Arguments Build_TriJoinRecData {A B C P}%_type_scope
  (j1 j2 j3 j12 j13 j23 j123)%_function_scope.

Definition trijoin_rec {A B C P : Type} (f : TriJoinRecData A B C P)
  : TriJoin A B C -> P.
Proof.
  snapply Join_rec.
  - exact (j1 f).
  - snapply Join_rec.
    + exact (j2 f).
    + exact (j3 f).
    + exact (j23 f).
  - intro a.
    snapply Join_ind; cbn beta.
    + exact (j12 f a).
    + exact (j13 f a).
    + intros b c.
      lhs napply transport_paths_Fr.
      exact (1 @@ Join_rec_beta_jglue _ _ _ _ _ @ j123 f a b c).
Defined. (* computes: the eliminator, judgmental on the points *)

(** Recursion computes judgmentally on the points. *)
Example trijoin_rec_join3 {A B C P : Type} (f : TriJoinRecData A B C P)
  (c : C)
  : trijoin_rec f (join3 c) = j3 f c
  := idpath.

(** Beta rules for the recursion principle. *)
Definition trijoin_rec_beta_join12 {A B C P : Type}
  (f : TriJoinRecData A B C P) (a : A) (b : B)
  : ap (trijoin_rec f) (join12 a b) = j12 f a b
  := Join_rec_beta_jglue _ _ _ _ _.

Definition trijoin_rec_beta_join13 {A B C P : Type}
  (f : TriJoinRecData A B C P) (a : A) (c : C)
  : ap (trijoin_rec f) (join13 a c) = j13 f a c
  := Join_rec_beta_jglue _ _ _ _ _.

Definition trijoin_rec_beta_join23 {A B C P : Type}
  (f : TriJoinRecData A B C P) (b : B) (c : C)
  : ap (trijoin_rec f) (join23 b c) = j23 f b c.
Proof.
  unfold trijoin_rec, join23.
  lhs_V napply (ap_compose joinr); simpl.
  apply Join_rec_beta_jglue.
Defined. (* data: a 2-path, composed by later proofs *)

Local Lemma trijoin_rec_beta_join123_helper {A : Type} {x y z : A}
  {u0 u1 : x = y} {p0 p1 r1 : y = z} {q0 s1 t1 : x = z}
  (p : p0 = p1) (q : q0 = u0 @ p0) (r : p0 = r1)
  (s : u1 @ r1 = s1) (t : s1 = t1) (u : u0 = u1)
  : ((1 @@ p)^ @ q^) @ (((q @ (u @@ 1)) @ ((1 @@ r) @ s)) @ t)
    = ((u @@ (p^ @ r)) @ s) @ t.
Proof.
  induction u, t, s, r, p.
  revert q0 q; by apply paths_ind_r.
Defined. (* data: a 4-path, composed by the next proof *)

Definition trijoin_rec_beta_join123 {A B C P : Type}
  (f : TriJoinRecData A B C P) (a : A) (b : B) (c : C)
  : ap_trijoin (trijoin_rec f) a b c
    = (trijoin_rec_beta_join12 f a b @@ trijoin_rec_beta_join23 f b c)
        @ j123 f a b c @ (trijoin_rec_beta_join13 f a c)^.
Proof.
  (* Expand the left side: *)
  lhs napply ap_trijoin_transport.
  rewrite (apD_homotopic (Join_rec_beta_jglue _ _ _ _) (jglue b c)).
  rewrite Join_ind_beta_jglue.
  (* Change [ap (transport __) _] on the left side. *)
  rewrite (concat_p_pp _ (transport_paths_Fr (jglue b c) (j12 f a b)) _).
  rewrite (concat_Ap (transport_paths_Fr (jglue b c))).
  (* Everything that remains is pure path algebra.
     [trijoin_rec_beta_join23] expands to something of the form
     [p^ @ r], and one of the [ap]s on the left side computes to
     [u @@ 1], so those are the forms in the lemma. *)
  napply trijoin_rec_beta_join123_helper.
Qed.

(** * 2. Restricting a map to its data *)

(** We next define a map in the other direction to [trijoin_rec]. We do
    it via showing that [TriJoinRecData] is a 0-coherent 1-functor to
    [Type]; TriJoinRecGpd shows that it is a 1-functor to
    0-groupoids. *)
Definition trijoinrecdata_fun {A B C P Q : Type} (g : P -> Q)
  (f : TriJoinRecData A B C P)
  : TriJoinRecData A B C Q.
Proof.
  snapply Build_TriJoinRecData.
  - exact (g o j1 f).
  - exact (g o j2 f).
  - exact (g o j3 f).
  - exact (fun a b => ap g (j12 f a b)).
  - exact (fun a c => ap g (j13 f a c)).
  - exact (fun b c => ap g (j23 f b c)).
  - intros a b c; cbn beta.
    exact (ap_triangle g (j123 f a b c)).
Defined. (* computes: its components are read off *)

Example trijoinrecdata_fun_j2 {A B C P Q : Type} (g : P -> Q)
  (f : TriJoinRecData A B C P) (b : B)
  : j2 (trijoinrecdata_fun g f) b = g (j2 f b)
  := idpath.

(** The triple join itself has canonical [TriJoinRecData]. *)
Definition trijoinrecdata_trijoin (A B C : Type)
  : TriJoinRecData A B C (JoinT A (JoinT B C))
  := Build_TriJoinRecData join1 join2 join3 join12 join13 join23 join123.

(** Combining these gives a function going in the opposite direction to
    [trijoin_rec]. *)
Definition trijoin_rec_inv {A B C P : Type} (f : TriJoin A B C -> P)
  : TriJoinRecData A B C P
  := trijoinrecdata_fun f (trijoinrecdata_trijoin A B C).

Example trijoin_rec_inv_j1 {A B C P : Type} (f : TriJoin A B C -> P) (a : A)
  : j1 (trijoin_rec_inv f) a = f (join1 a)
  := idpath.

(** Under [Funext], [trijoin_rec] and [trijoin_rec_inv] should be
    inverse equivalences. We avoid [Funext] and show in TriJoinRecNat
    that they are equivalences of 0-groupoids, where we choose the path
    structures carefully. *)
