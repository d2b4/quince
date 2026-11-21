(** The join of two types: the pushout of [A] and [B] under their
    product, with a point [joinl a] for each [a], a point [joinr b] for
    each [b], and a path [jglue a b] between them. Its induction and
    recursion principles, the variants of induction that prove two maps
    out of a join homotopic, the pointed join, and zigzags, the paths
    [joinl a = joinl a'] through a point of [B].

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.Core (lines 1-173); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, with
    upstream's definitions and proofs. Upstream's [Join] is [JoinT],
    since Hierarchy/Operations declares a class [Join].

    Contents:
    1. The join and its induction principle
    2. Recursion and the pointed join
    3. Zigzags

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Join.Core (lines 1–173: Join,
    joinl, joinr, jglue, Join_ind and its variants, Join_rec, pjoin, zigzags);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 147 upstream lines;
    adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Pushout Pointed.Core.

Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** * 1. The join and its induction principle *)

Definition JoinT (A : Type@{i}) (B : Type@{j})
  := Pushout@{k i j k} (@fst A B) (@snd A B).

Definition joinl {A B} : A -> JoinT A B
  := fun a => @pushl (A*B) A B fst snd a.

Definition joinr {A B} : B -> JoinT A B
  := fun b => @pushr (A*B) A B fst snd b.

Definition jglue {A B} a b : joinl a = joinr b
  := @pglue (A*B) A B fst snd (a , b).

Arguments joinl {A B}%_type_scope _ , [A] B _.
Arguments joinr {A B}%_type_scope _ , A [B] _.

Definition Join_ind {A B : Type} (P : JoinT A B -> Type)
  (P_A : forall a, P (joinl a)) (P_B : forall b, P (joinr b))
  (P_g : forall a b, transport P (jglue a b) (P_A a) = P_B b)
  : forall (x : JoinT A B), P x.
Proof.
  apply (Pushout_ind P P_A P_B).
  exact (fun ab => P_g (fst ab) (snd ab)).
Defined. (* computes: the eliminator, judgmental on the points *)

(** Induction computes judgmentally on the points. *)
Example Join_ind_joinl {A B : Type} (P : JoinT A B -> Type)
  (P_A : forall a, P (joinl a)) (P_B : forall b, P (joinr b))
  (P_g : forall a b, transport P (jglue a b) (P_A a) = P_B b) (a : A)
  : Join_ind P P_A P_B P_g (joinl a) = P_A a
  := idpath.

Definition Join_ind_beta_jglue {A B : Type} (P : JoinT A B -> Type)
  (P_A : forall a, P (joinl a)) (P_B : forall b, P (joinr b))
  (P_g : forall a b, transport P (jglue a b) (P_A a) = (P_B b)) a b
  : apD (Join_ind P P_A P_B P_g) (jglue a b) = P_g a b
  := Pushout_ind_beta_pglue _ _ _ _ _.

(** A version of [Join_ind] specifically for proving that two functions
    defined on a join are homotopic. *)
Definition Join_ind_FlFr {A B P : Type} (f g : JoinT A B -> P)
  (Hl : forall a, f (joinl a) = g (joinl a))
  (Hr : forall b, f (joinr b) = g (joinr b))
  (Hglue : forall a b, ap f (jglue a b) @ Hr b = Hl a @ ap g (jglue a b))
  : f == g.
Proof.
  snapply (Join_ind _ Hl Hr).
  intros a b.
  transport_paths FlFr.
  apply Hglue.
Defined. (* data: a homotopy, composed by later proofs *)

Definition Join_ind_Flr {A B : Type} (f : JoinT A B -> JoinT A B)
  (Hl : forall a, f (joinl a) = joinl a)
  (Hr : forall b, f (joinr b) = joinr b)
  (Hglue : forall a b, ap f (jglue a b) @ Hr b = Hl a @ jglue a b)
  : forall x, f x = x.
Proof.
  snapply (Join_ind _ Hl Hr).
  intros a b.
  transport_paths Flr.
  apply Hglue.
Defined. (* data: a homotopy, composed by later proofs *)

(** And a version for showing that a composite is homotopic to the
    identity. *)
Definition Join_ind_FFlr {A B P : Type} (f : JoinT A B -> P)
  (g : P -> JoinT A B)
  (Hl : forall a, g (f (joinl a)) = joinl a)
  (Hr : forall b, g (f (joinr b)) = joinr b)
  (Hglue : forall a b, ap g (ap f (jglue a b)) @ Hr b = Hl a @ jglue a b)
  : forall x, g (f x) = x.
Proof.
  snapply (Join_ind _ Hl Hr).
  intros a b.
  transport_paths FFlr.
  apply Hglue.
Defined. (* data: a homotopy, composed by later proofs *)

Definition Join_ind_FFlFr {A B C P : Type}
  (f : JoinT A B -> C) (g : C -> P) (h : JoinT A B -> P)
  (Hl : forall a, g (f (joinl a)) = h (joinl a))
  (Hr : forall b, g (f (joinr b)) = h (joinr b))
  (Hglue : forall a b,
    ap g (ap f (jglue a b)) @ Hr b = Hl a @ ap h (jglue a b))
  : g o f == h.
Proof.
  snapply (Join_ind _ Hl Hr).
  intros a b; cbn beta.
  transport_paths FFlFr.
  apply Hglue.
Defined. (* data: a homotopy, composed by later proofs *)

Definition Join_ind_FlFFr {A B C P : Type}
  (f : JoinT A B -> C) (g : C -> P) (h : JoinT A B -> P)
  (Hl : forall a, h (joinl a) = g (f (joinl a)))
  (Hr : forall b, h (joinr b) = g (f (joinr b)))
  (Hglue : forall a b,
    ap h (jglue a b) @ Hr b = Hl a @ ap g (ap f (jglue a b)))
  : h == g o f.
Proof.
  snapply (Join_ind _ Hl Hr).
  intros a b; cbn beta.
  transport_paths FlFFr.
  apply Hglue.
Defined. (* data: a homotopy, composed by later proofs *)

Definition Join_ind_FFlFFr {A B C D P : Type}
  (f : JoinT A B -> C) (g : C -> P) (h : JoinT A B -> D) (i : D -> P)
  (Hl : forall a, i (h (joinl a)) = g (f (joinl a)))
  (Hr : forall b, i (h (joinr b)) = g (f (joinr b)))
  (Hglue : forall a b,
    ap i (ap h (jglue a b)) @ Hr b = Hl a @ ap g (ap f (jglue a b)))
  : i o h == g o f.
Proof.
  snapply (Join_ind _ Hl Hr).
  intros a b; cbn beta.
  transport_paths FFlFFr.
  apply Hglue.
Defined. (* data: a homotopy, composed by later proofs *)

(** * 2. Recursion and the pointed join *)

Definition Join_rec {A B P : Type} (P_A : A -> P) (P_B : B -> P)
  (P_g : forall a b, P_A a = P_B b) : JoinT A B -> P.
Proof.
  apply (Pushout_rec P P_A P_B).
  exact (fun ab => P_g (fst ab) (snd ab)).
Defined. (* computes: the eliminator, judgmental on the points *)

(** Recursion computes judgmentally on the points: the map out of
    [JoinT Unit Bool] that is [true] everywhere sends [joinr false] to
    [true]. *)
Example Join_rec_joinr_false
  : Join_rec (fun _ : Unit => true) (fun _ : Bool => true)
      (fun _ _ => idpath) (joinr false)
    = true
  := idpath.

Definition Join_rec_beta_jglue {A B P : Type} (P_A : A -> P)
  (P_B : B -> P) (P_g : forall a b, P_A a = P_B b) a b
  : ap (Join_rec P_A P_B P_g) (jglue a b) = P_g a b.
Proof.
  exact (Pushout_rec_beta_pglue _ _ _ _ (a, b)).
Defined. (* data: a 2-path, composed by later proofs *)

(** If [A] is pointed, so is [JoinT A B]. *)
Definition pjoin (A : pType) (B : Type) : pType
  := [JoinT A B, joinl pt].

Example pjoin_point (B : Type)
  : point (pjoin [Bool, true] B) = joinl true
  := idpath.

(** * 3. Zigzags *)

(** These paths are very common, so we give them names and prove a few
    results about them. *)
Definition zigzag {A B : Type} (a a' : A) (b : B)
  : joinl a = joinl a'
  := jglue a b @ (jglue a' b)^.

Definition zagzig {A B : Type} (a : A) (b b' : B)
  : joinr b = joinr b'
  := (jglue a b)^ @ jglue a b'.

(** A zigzag from a point to itself is a loop that cancels. *)
Example zigzag_self_trivial {A B : Type} (a : A) (b : B)
  : zigzag a a b = 1
  := concat_pV _.

Definition zigzag_zigzag {A B : Type} (a a' : A) (b : B)
  : zigzag a a' b @ zigzag a' a b = 1
  := concat_pp_p _ _ _ @ (1 @@ concat_V_pp _ _) @ concat_pV _.

Definition zigzag_inv {A B : Type} (a a' : A) (b : B)
  : (zigzag a a' b)^ = zigzag a' a b
  := inv_pp _ _ @ (inv_V _ @@ 1).

(** And we give a beta rule for zigzags. *)
Definition Join_rec_beta_zigzag {A B P : Type} (P_A : A -> P)
  (P_B : B -> P) (P_g : forall a b, P_A a = P_B b) a a' b
  : ap (Join_rec P_A P_B P_g) (zigzag a a' b) = P_g a b @ (P_g a' b)^.
Proof.
  lhs napply ap_pV.
  exact (Join_rec_beta_jglue _ _ _ a b
    @@ inverse2 (Join_rec_beta_jglue _ _ _ a' b)).
Defined. (* data: a 2-path, composed by later proofs *)
