(** Eckmann–Hilton by squares of 2-paths. A square of paths is a 2-path
    [ab0 @ b01 = a01 @ ab1]; squares compose vertically ([[-]]) and
    horizontally ([[I]]). The unit laws of concatenation are natural
    ([ulnat], [urnat]), and left and right whiskering commute
    ([wlrnat]); for 2-loops [p q : idpath a = idpath a] these three
    squares, with the unit cancellations [rlucancel] of the kernel's
    [Types/Paths], give the Eckmann–Hilton path [eh p q : p @ q = q @ p],
    with its unit laws [eh_1p], [eh_p1]. It is the kernel's
    [eckmann_hilton] argued once more, in the shape the syllepsis
    (SyntheticHomotopy/Syllepsis) needs.

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Syllepsis,
    lines 1–162 (from [concat_square_vert] to [eh_p1]); Ali Caglayan,
    Kristina Sojakova, Jarl G. Taxerås Flaten and the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here over the kernel's [Basics]
    and [Types].

    Contents:
    1. Squares and the unit cancellations
    2. Naturality squares and Eckmann–Hilton

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Syllepsis (lines 1–162:
    concat_square_vert, concat_square_hor, rlucancel_inv,
    equiv_path_ind_rlucancel, equiv_path_ind_lrucancel, the unit cancellations
    against squares, ulnat, urnat, wlrnat, eh, eh_1p, eh_p1); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 136 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.

(** * 1. Squares and the unit cancellations *)

Section ConcatSquare.

  Context {X : Type} {a0 b0 c0 a1 b1 c1 : X}
    {a01 : a0 = a1} {b01 : b0 = b1} {c01 : c0 = c1}
    {ab0 : a0 = b0} {ab1 : a1 = b1} {bc0 : b0 = c0} {bc1 : b1 = c1}.

  (** Two squares stacked vertically. *)
  Definition concat_square_vert
    (p : ab0 @ b01 = a01 @ ab1) (q : bc0 @ c01 = b01 @ bc1)
    : (ab0 @ bc0) @ c01 = a01 @ (ab1 @ bc1).
  Proof.
    refine (concat_pp_p _ _ _ @ _).
    refine (whiskerL _ q @ _).
    refine (concat_p_pp _ _ _ @ _).
    refine (whiskerR p _ @ _).
    apply concat_pp_p.
  Defined. (* data: a square, which [eh] and the syllepsis compute with *)

  (** Two squares side by side. *)
  Definition concat_square_hor
    (p : a01 @ ab1 = ab0 @ b01) (q : b01 @ bc1 = bc0 @ c01)
    : a01 @ (ab1 @ bc1) = (ab0 @ bc0) @ c01.
  Proof.
    refine (concat_p_pp _ _ _ @ _).
    refine (whiskerR p _ @ _).
    refine (concat_pp_p _ _ _ @ _).
    refine (whiskerL _ q @ _).
    apply concat_p_pp.
  Defined. (* data: a square, which [eh] and the syllepsis compute with *)

End ConcatSquare.

Infix "[-]" := concat_square_vert (at level 60).
Infix "[I]" := concat_square_hor (at level 60).

Example concat_square_vert_1 {X : Type} {a : X}
  : (idpath (idpath a @ idpath a)) [-] (idpath (idpath a @ idpath a)) = idpath
  := idpath.

Example concat_square_hor_1 {X : Type} {a : X}
  : (idpath (idpath a @ idpath a)) [I] (idpath (idpath a @ idpath a)) = idpath
  := idpath.

(** The kernel's unit cancellations, under shorter names. *)
Notation rlucancel := equiv_p1_1q.
Notation lrucancel := equiv_1p_q1.

Definition rlucancel_inv {X} {a b : X} {p q : a = b}
  := (@rlucancel X a b p q)^-1.

Example rlucancel_inv_1 {X} {a : X}
  : @rlucancel_inv X a a 1 1 1 = 1
  := idpath.

(** Path induction on a square [p @ 1 = 1 @ q]. *)
Definition equiv_path_ind_rlucancel {X} (a b : X) (p : a = b)
  (P : forall (q : a = b), p @ 1 = 1 @ q -> Type)
  (r : P p (rlucancel 1))
  : forall (q : a = b) (s : p @ 1 = 1 @ q), P q s.
Proof.
  snapply (equiv_path_ind (fun _ => rlucancel)).
  exact r.
Defined. (* data: an eliminator; [eh_1p] and the syllepsis compute through it *)

Example equiv_path_ind_rlucancel_1 {X} (a : X) (P : forall q : a = a, 1 @ 1 = 1 @ q -> Type)
  (r : P 1 (rlucancel 1))
  : equiv_path_ind_rlucancel a a 1 P r 1 (rlucancel 1) = r
  := idpath.

(** Path induction on a square [1 @ p = q @ 1]. *)
Definition equiv_path_ind_lrucancel {X} (a b : X) (p : a = b)
  (P : forall (q : a = b), 1 @ p = q @ 1 -> Type)
  (r : P p (lrucancel 1))
  : forall (q : a = b) (s : 1 @ p = q @ 1), P q s.
Proof.
  snapply (equiv_path_ind (fun _ => lrucancel)).
  exact r.
Defined. (* data: an eliminator; the syllepsis computes through it *)

Example equiv_path_ind_lrucancel_1 {X} (a : X) (P : forall q : a = a, 1 @ 1 = q @ 1 -> Type)
  (r : P 1 (lrucancel 1))
  : equiv_path_ind_lrucancel a a 1 P r 1 (lrucancel 1) = r
  := idpath.

(** The unit cancellations against composition of squares. *)
Definition rlucancel_sVs_1_pp {X} {a b c : X} {p : a = b} {q : b = c}
  {r} (theta : p @ q = r)
  : (rlucancel 1 [-] rlucancel 1) @ whiskerL _ theta = whiskerR theta _ @ (rlucancel 1).
Proof.
  by destruct theta, p, q.
Qed.

Definition lrucancel_sHs_1_pp {X} {a b c : X} {p : a = b} {q : b = c}
  {r} (theta : p @ q = r)
  : (lrucancel 1 [I] lrucancel 1) @ whiskerR theta _ = whiskerL _ theta @ (lrucancel 1).
Proof.
  by destruct theta, p, q.
Defined. (* computes: SyntheticHomotopy/SyllepsisNatConcat's ehrnat_p1_pp reduces through it at idpath *)

Definition rlucancel_sHs_1 {X} {a b : X} (p : a = b)
  : (rlucancel 1 [I] rlucancel 1) = rlucancel (idpath p).
Proof.
  by destruct p.
Qed.

Definition lrucancel_sVs_1 {X} {a b : X} (p : a = b)
  : (lrucancel 1 [-] lrucancel 1) = lrucancel (idpath p).
Proof.
  by destruct p.
Defined. (* computes: SyntheticHomotopy/SyllepsisNatConcat's ehrnat_p1_pp reduces through it at idpath *)

(** * 2. Naturality squares and Eckmann–Hilton *)

(** Naturality of the left unit law. *)
Definition ulnat {X} {a b : X} {u v : a = b} (p : u = v)
  : whiskerL 1 p @ concat_1p v = concat_1p u @ p.
Proof.
  destruct p.
  exact (lrucancel 1).
Defined. (* computes: [ulnat_pp] and [ehlnat_1p] reduce it at [idpath] *)

Example ulnat_1 {X} {a b : X} (u : a = b) : ulnat (idpath u) = lrucancel 1
  := idpath.

(** Naturality of the right unit law. *)
Definition urnat {X} {a b : X} {u v : a = b} (p : u = v)
  : whiskerR p 1 @ concat_p1 v = concat_p1 u @ p.
Proof.
  destruct p.
  exact (lrucancel 1).
Defined. (* computes: [urnat_pp] and [ehrnat_p1] reduce it at [idpath] *)

Example urnat_1 {X} {a b : X} (u : a = b) : urnat (idpath u) = lrucancel 1
  := idpath.

(** Left and right whiskering commute. *)
Definition wlrnat {X} {a b c : X} {u v : a = b} {x y : b = c} p q
  : whiskerL u p @ whiskerR q y = whiskerR q x @ whiskerL v p.
Proof.
  by destruct p, q.
Defined. (* computes: [eh_1p] and [wlrnat_V] reduce it at [idpath] *)

Example wlrnat_1 {X} {a b c : X} (u : a = b) (x : b = c)
  : wlrnat (idpath x) (idpath u) = 1
  := idpath.

(** Eckmann–Hilton: 2-loops commute. *)
Theorem eh {X} {a : X} (p q : idpath a = idpath a)
  : p @ q = q @ p.
Proof.
  refine (_ @ rlucancel_inv (urnat q [-] ulnat p)).
  refine ((rlucancel_inv (ulnat p [-] urnat q))^ @ _).
  exact (wlrnat p q).
Defined. (* computes: the syllepsis unfolds [eh] into its three squares *)

Example eh_1_1 {X} {a : X} : eh (idpath (idpath a)) 1 = 1
  := idpath.

Local Definition eh_1p_gen {X} {a b : X} {u v : a = b} (p : u = v) {q}
  (theta : whiskerR p 1 @ 1 = 1 @ q)
  : (rlucancel_inv (1 [-] theta))^ @ wlrnat 1 p @ rlucancel_inv (theta [-] 1)
      @ concat_p1 q = concat_1p q.
Proof.
  revert q theta.
  snapply equiv_path_ind_rlucancel.
  by destruct p.
Defined. (* computes: [eh_V] needs [eh_1p 1] and [eh_p1 1] to reduce to [1] *)

(** Eckmann–Hilton at the unit, on the left and on the right. *)
Definition eh_1p {X} {a : X} (p : idpath a = idpath a)
  : eh 1 p @ concat_p1 p = concat_1p p
  := eh_1p_gen p (urnat p).

Example eh_1p_1 {X} {a : X} : eh_1p (idpath (idpath a)) = 1
  := idpath.

Local Definition eh_p1_gen {X} {a b : X} {u v : a = b} (p : u = v) {q}
  (theta : whiskerL 1 p @ 1 = 1 @ q)
  : (rlucancel_inv (theta [-] 1))^ @ wlrnat p 1 @ rlucancel_inv (1 [-] theta)
      @ concat_1p q = concat_p1 q.
Proof.
  revert q theta.
  snapply equiv_path_ind_rlucancel.
  by destruct p.
Defined. (* computes: [eh_V] needs [eh_1p 1] and [eh_p1 1] to reduce to [1] *)

Definition eh_p1 {X} {a : X} (p : idpath a = idpath a)
  : eh p 1 @ concat_1p p = concat_p1 p
  := eh_p1_gen p (ulnat p).

Example eh_p1_1 {X} {a : X} : eh_p1 (idpath (idpath a)) = 1
  := idpath.
