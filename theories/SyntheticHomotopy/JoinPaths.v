(** Paths between paths in a join. Naturality squares of [jglue] in
    paths of [A] and [B], as a path between composites and as path
    squares; the triangles they become when one of the paths is
    reflexivity; and diamonds, the squares that two points of [A] and
    two of [B] span, with their two degenerate forms and the twist that
    relates them.

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.Core (lines 451-573); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, with
    upstream's definitions and proofs.

    Contents:
    1. Naturality squares
    2. Triangles
    3. Diamonds

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Join.Core (lines 451–573:
    join_natsq and its squares, triangles, Diamond, diamond_twist); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 99 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Cubical.DPath Cubical.PathSquare.
From Quince.SyntheticHomotopy Require Import JoinCore.

Local Open Scope path_scope.

(** * 1. Naturality squares *)

(** Naturality squares for given paths in [A] and [B]. *)
Definition join_natsq {A B : Type} {a a' : A} {b b' : B}
  (p : a = a') (q : b = b')
  : (ap joinl p) @ (jglue a' b') = (jglue a b) @ (ap joinr q).
Proof.
  destruct p, q.
  apply concat_1p_p1.
Defined. (* data: a 2-path, composed by later proofs *)

(** At reflexivity it is the unit laws' composite. *)
Example join_natsq_1 {A B : Type} (a : A) (b : B)
  : join_natsq (idpath a) (idpath b) = concat_1p_p1 (jglue a b)
  := idpath.

Definition join_natsq_v {A B : Type} {a a' : A} {b b' : B}
  (p : a = a') (q : b = b')
  : PathSquare (ap joinl p) (ap joinr q) (jglue a b) (jglue a' b').
Proof.
  destruct p, q.
  apply sq_refl_v.
Defined. (* data: a square, composed by later proofs *)

Definition join_natsq_h {A B : Type} {a a' : A} {b b' : B}
  (p : a = a') (q : b = b')
  : PathSquare (jglue a b) (jglue a' b') (ap joinl p) (ap joinr q).
Proof.
  destruct p, q.
  apply sq_refl_h.
Defined. (* data: a square, composed by later proofs *)

(** * 2. Triangles *)

(** The triangles that arise when one of the given paths is
    reflexivity. *)
Section Triangle.

  Context {A B : Type}.

  Definition triangle_h {a a' : A} (b : B) (p : a = a')
    : ap joinl p @ (jglue a' b) = jglue a b.
  Proof.
    destruct p.
    apply concat_1p.
  Defined. (* data: a 2-path, composed by later proofs *)

  Definition triangle_h' {a a' : A} (b : B) (p : a = a')
    : zigzag a a' b = ap joinl p.
  Proof.
    destruct p.
    apply concat_pV.
  Defined. (* data: a 2-path, composed by later proofs *)

  Definition triangle_v (a : A) {b b' : B} (p : b = b')
    : jglue a b @ ap joinr p = jglue a b'.
  Proof.
    destruct p.
    apply concat_p1.
  Defined. (* data: a 2-path, composed by later proofs *)

  Definition triangle_v' (a : A) {b b' : B} (p : b = b')
    : zagzig a b b' = ap joinr p.
  Proof.
    destruct p.
    apply concat_Vp.
  Defined. (* data: a 2-path, composed by later proofs *)

  (** For just one of the above, we give a rule for how it behaves on
      inverse paths. *)
  Definition triangle_v_V (a : A) {b b' : B} (p : b = b')
    : triangle_v a p^
      = (1 @@ ap_V joinr p) @ moveR_pV _ _ _ (triangle_v a p)^.
  Proof.
    destruct p; cbn.
    rhs napply concat_1p.
    symmetry; apply concat_pV_p.
  Defined. (* data: a 2-path, composed by later proofs *)

End Triangle.

Example triangle_h_1 {A B : Type} (a : A) (b : B)
  : triangle_h b (idpath a) = concat_1p (jglue a b)
  := idpath.

(** * 3. Diamonds *)

Section Diamond.

  Context {A B : Type}.

  Definition Diamond (a a' : A) (b b' : B)
    := PathSquare (jglue a b) (jglue a' b')^ (jglue a b') (jglue a' b)^.

  Definition diamond_h {a a' : A} (b b' : B) (p : a = a')
    : zigzag a a' b = zigzag a a' b'.
  Proof.
    destruct p.
    exact (concat_pV _ @ (concat_pV _)^).
  Defined. (* data: a 2-path, composed by later proofs *)

  Definition diamond_h_sq {a a' : A} (b b' : B) (p : a = a')
    : Diamond a a' b b'.
  Proof.
    by apply sq_path, diamond_h.
  Defined. (* data: a square, composed by later proofs *)

  Definition diamond_v (a a' : A) {b b' : B} (p : b = b')
    : zigzag a a' b = zigzag a a' b'
    := ap (zigzag a a') p.

  Definition diamond_v_sq (a a' : A) {b b' : B} (p : b = b')
    : Diamond a a' b b'.
  Proof.
    by apply sq_path, diamond_v.
  Defined. (* data: a square, composed by later proofs *)

  Lemma diamond_symm (a : A) (b : B)
    : diamond_v_sq a a 1 = diamond_h_sq b b 1.
  Proof.
    unfold diamond_v_sq, diamond_h_sq, diamond_v, diamond_h.
    symmetry; apply ap, concat_pV.
  Defined. (* data: a 2-path, composed by later proofs *)

End Diamond.

Example diamond_v_1 {A B : Type} (a a' : A) (b : B)
  : diamond_v a a' (idpath b) = 1
  := idpath.

Definition diamond_twist {A : Type} {a a' : A} (p : a = a')
  : DPath (fun x => Diamond a' x a x) p
    (diamond_v_sq a' a 1) (diamond_h_sq a a' 1).
Proof.
  destruct p.
  apply diamond_symm.
Defined. (* data: a dependent path of squares *)
