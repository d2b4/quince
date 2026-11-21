(** The encode–decode method of characterizing identity types. Given a
    family [code] over [A] with a point [c0 : code a0] and a map
    [decode : code x -> a0 = x] that inverts transport of [c0] at
    [a0], the paths [a0 = a1] are equivalent to [code a1]. The same
    holds for [n]-truncated paths when [code] is [n]-truncated, and so
    for loop spaces and their truncations, with [code] a pointed family.

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.EncodeDecode; the Coq-HoTT contributors. The method is the
    HoTT Book's (section 8.1.4). The module is outside the closed core
    of Coq-HoTT (docs/standards/kernel.md), so it is re-proved here.
    The kernel's Homotopy.IdentitySystems has a related
    characterization of identity types.

    Contents:
    1. Paths and truncated paths
    2. Loop spaces and truncated loop spaces

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.EncodeDecode; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 59 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Pointed.Core Pointed.Loops
  Truncations.Core.
From Quince.Hierarchy Require Import PointedTrunc.

(** * 1. Paths and truncated paths *)

Definition encode_decode
  (A : Type) (a0 : A) (code : A -> Type)
  (c0 : code a0) (decode : forall x, code x -> a0 = x)
  (s : forall (c : code a0), decode _ c # c0 = c)
  (r : decode _ c0 = idpath) (a1 : A)
  : a0 = a1 <~> code a1.
Proof.
  srapply equiv_adjointify.
  - exact (fun p => p # c0).
  - apply decode.
  - intro p.
    destruct (decode _ p) in p.
    apply s.
  - intros [].
    exact r.
Defined. (* data: an equivalence *)

(** The equivalence is transport of the point [c0]; at [idpath] it
    gives [c0]. *)
Example encode_decode_apply
  (A : Type) (a0 : A) (code : A -> Type)
  (c0 : code a0) (decode : forall x, code x -> a0 = x)
  (s : forall (c : code a0), decode _ c # c0 = c)
  (r : decode _ c0 = idpath) (a1 : A) (p : a0 = a1)
  : encode_decode A a0 code c0 decode s r a1 p = p # c0
  := idpath.

Example encode_decode_idpath
  (A : Type) (a0 : A) (code : A -> Type)
  (c0 : code a0) (decode : forall x, code x -> a0 = x)
  (s : forall (c : code a0), decode _ c # c0 = c)
  (r : decode _ c0 = idpath)
  : encode_decode A a0 code c0 decode s r a0 idpath = c0
  := idpath.

(** For truncated identity types. *)
Definition encode_decode_trunc n
  (A : Type) (a0 : A) (code : A -> Type) `{forall a, IsTrunc n (code a)}
  (c0 : code a0) (decode : forall x, code x -> Tr n (a0 = x))
  (s : forall (c : code a0), Trunc_rec (fun p => p # c0) (decode _ c) = c)
  (r : decode _ c0 = tr idpath) (a1 : A)
  : Tr n (a0 = a1) <~> code a1.
Proof.
  srapply equiv_adjointify.
  - exact (Trunc_rec (fun p => p # c0)).
  - apply decode.
  - intro p.
    pose (decode _ p) as p'.
    clearbody p'.
    strip_truncations.
    destruct p' in p.
    apply s.
  - intros p.
    strip_truncations.
    destruct p.
    exact r.
Defined. (* data: an equivalence *)

Example encode_decode_trunc_tr n
  (A : Type) (a0 : A) (code : A -> Type) `{forall a, IsTrunc n (code a)}
  (c0 : code a0) (decode : forall x, code x -> Tr n (a0 = x))
  (s : forall (c : code a0), Trunc_rec (fun p => p # c0) (decode _ c) = c)
  (r : decode _ c0 = tr idpath) (a1 : A) (p : a0 = a1)
  : encode_decode_trunc n A a0 code c0 decode s r a1 (tr p) = p # c0
  := idpath.

(** * 2. Loop spaces and truncated loop spaces *)

Definition encode_decode_loops
  (A : pType) (code : pFam A)
  (decode : forall x, code x -> point A = x)
  (s : forall (c : code (point A)), decode _ c # (dpoint code) = c)
  (r : decode _ (dpoint code) = idpath)
  : loops A <~> code (point A)
  := encode_decode _ _ code (dpoint code) decode s r _.

Example encode_decode_loops_idpath
  (A : pType) (code : pFam A)
  (decode : forall x, code x -> point A = x)
  (s : forall (c : code (point A)), decode _ c # (dpoint code) = c)
  (r : decode _ (dpoint code) = idpath)
  : encode_decode_loops A code decode s r (idpath : loops A) = dpoint code
  := idpath.

Definition encode_decode_trunc_loops n
  (A : pType) (code : pFam A) `{forall a, IsTrunc n (code a)}
  (decode : forall x, code x -> Tr n (point A = x))
  (s : forall (c : code (point A)),
    Trunc_rec (fun (p : loops A) => p # (dpoint code)) (decode _ c) = c)
  (r : decode _ (dpoint code) = tr idpath)
  : pTr n (loops A) <~> code (point A)
  := encode_decode_trunc _ _ _ code (dpoint code) decode s r _.
