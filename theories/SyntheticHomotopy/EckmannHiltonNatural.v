(** The naturality of Eckmann–Hilton and the squares under
    concatenation. [eh u] is natural in each argument ([ehlnat],
    [ehrnat]), and at the unit these squares agree with the unit laws'
    ([ehlnat_1p], [ehrnat_p1]); each naturality square of a
    concatenation is the composite of the squares of its factors
    ([ulnat_pp], [urnat_pp], [ehlnat_pp], [ehrnat_pp], [wlrnat_p_pp],
    [wlrnat_pp_p]); and [wlrnat_V] relates [wlrnat p q] to
    [wlrnat q p].

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Syllepsis,
    lines 164–281 (from [ehlnat] to [wlrnat_V]); Ali Caglayan,
    Kristina Sojakova, Jarl G. Taxerås Flaten and the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here. Upstream's local [whiskerL_pp] and
    [whiskerR_pp], proved by path induction so that they compute, are
    [whiskerL_pp_comp] and [whiskerR_pp_comp] here, the kernel's names
    being taken.

    Contents:
    1. Naturality of Eckmann–Hilton
    2. Squares and concatenation

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Syllepsis (lines 164–281:
    ehlnat, ehrnat, ehlnat_1p, ehrnat_p1, whiskerL_pp, whiskerR_pp, ulnat_pp,
    urnat_pp, ehlnat_pp, ehrnat_pp, wlrnat_p_pp, wlrnat_pp_p, wlrnat_V);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 103 upstream lines;
    adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.SyntheticHomotopy Require Import EckmannHiltonSquares.

(** * 1. Naturality of Eckmann–Hilton *)

(** Naturality of Eckmann–Hilton in each argument. *)
Definition ehlnat {X} {a : X} (u : idpath a = idpath a) {x y} (p : x = y)
  : whiskerL u p @ eh u y = eh u x @ whiskerR p u.
Proof.
  destruct p.
  exact (lrucancel 1).
Defined. (* computes: [ehlnat_1p] and [wlrnat_V] reduce it at [idpath] *)

Example ehlnat_1 {X} {a : X} (u x : idpath a = idpath a)
  : ehlnat u (idpath x) = lrucancel 1
  := idpath.

Definition ehrnat {X} {a : X} {u v} (p : u = v) (x : idpath a = idpath a)
  : whiskerR p x @ eh v x = eh u x @ whiskerL x p.
Proof.
  destruct p.
  exact (lrucancel 1).
Defined. (* computes: [ehrnat_p1] and [wlrnat_V] reduce it at [idpath] *)

Example ehrnat_1 {X} {a : X} (u x : idpath a = idpath a)
  : ehrnat (idpath u) x = lrucancel 1
  := idpath.

(** The naturality squares at the unit agree with the unit laws' ones. *)
Definition ehlnat_1p {X} {a : X} {u v : idpath a = idpath a} (p : u = v)
  : (ehlnat 1 p [I] urnat p) @ whiskerR (eh_1p u) _ = whiskerL _ (eh_1p v) @ ulnat p.
Proof.
  destruct p.
  apply lrucancel_sHs_1_pp.
Qed.

Definition ehrnat_p1 {X} {a : X} {u v : idpath a = idpath a} (p : u = v)
  : (ehrnat p 1 [I] ulnat p) @ whiskerR (eh_p1 u) _ = whiskerL _ (eh_p1 v) @ urnat p.
Proof.
  destruct p.
  apply lrucancel_sHs_1_pp.
Defined. (* computes: SyntheticHomotopy/SyllepsisNatConcat's ehrnat_p1_pp and wlrnat_V_p_pp reduce through it at idpath *)

(** * 2. Squares and concatenation *)

(** Whiskering preserves concatenation, by path induction on both
    paths so that it computes at [idpath]. *)
Definition whiskerL_pp_comp {A} {a b c : A} (u : a = b) {v w z : b = c}
  (p : v = w) (q : w = z)
  : whiskerL u (p @ q) = whiskerL u p @ whiskerL u q.
Proof.
  by destruct p, q.
Defined. (* computes: [ulnat_pp] and [ehlnat_pp] reduce it at [idpath] *)

Example whiskerL_pp_comp_1 {A} {a b c : A} (u : a = b) (v : b = c)
  : whiskerL_pp_comp u (idpath v) (idpath v) = 1
  := idpath.

Definition whiskerR_pp_comp {A} {a b c : A} {u v w : a = b} (z : b = c)
  (p : u = v) (q : v = w)
  : whiskerR (p @ q) z = whiskerR p z @ whiskerR q z.
Proof.
  by destruct p, q.
Defined. (* computes: [urnat_pp] and [ehrnat_pp] reduce it at [idpath] *)

Example whiskerR_pp_comp_1 {A} {a b c : A} (u : a = b) (z : b = c)
  : whiskerR_pp_comp z (idpath u) (idpath u) = 1
  := idpath.

Definition ulnat_pp {X} {a b : X} {u v w : a = b} (p : u = v) (q : v = w)
  : ulnat p [-] ulnat q = whiskerR (whiskerL_pp_comp _ p q)^ _ @ ulnat (p @ q).
Proof.
  by destruct p, q, u.
Defined. (* computes: SyntheticHomotopy/SyllepsisNatConcat's ehrnat_p1_pp and wlrnat_V_p_pp reduce through it at idpath *)

Definition urnat_pp {X} {a b : X} {u v w : a = b} (p : u = v) (q : v = w)
  : urnat p [-] urnat q = whiskerR (whiskerR_pp_comp _ p q)^ _ @ urnat (p @ q).
Proof.
  by destruct p, q, u.
Defined. (* computes: SyntheticHomotopy/SyllepsisNatConcat's ehrnat_p1_pp and wlrnat_V_p_pp reduce through it at idpath *)

Definition ehlnat_pp {X} {a : X} (u : idpath a = idpath a)
  {v w : idpath a = idpath a} (p : v = 1) (q : 1 = w)
  : (ehlnat u p [-] ehlnat u q) @ whiskerL _ (whiskerR_pp_comp _ p q)^ =
    (whiskerR (whiskerL_pp_comp _ p q)^ _) @ ehlnat u (p @ q).
Proof.
  revert v p.
  snapply (equiv_path_ind (equiv_path_inverse _)).
  destruct q.
  apply rlucancel, lrucancel_sVs_1.
Qed.

Definition ehrnat_pp {X} {a : X} {u v : idpath a = idpath a} (p : u = 1) (q : 1 = v)
  (w : idpath a = idpath a)
  : (ehrnat p w [-] ehrnat q w) @ whiskerL _ (whiskerL_pp_comp _ p q)^ =
    (whiskerR (whiskerR_pp_comp _ p q)^ _) @ ehrnat (p @ q) w.
Proof.
  revert u p.
  snapply (equiv_path_ind (equiv_path_inverse _)).
  destruct q.
  cbn.
  apply rlucancel, lrucancel_sVs_1.
Defined. (* computes: SyntheticHomotopy/SyllepsisNatConcat's ehrnat_p1_pp and wlrnat_V_p_pp reduce through it at idpath *)

Definition wlrnat_p_pp {X} {a b c : X} {u v w : a = b} {x y : b = c}
  (p : x = y) (q : u = v) (r : v = w)
  : (wlrnat p q [I] wlrnat p r) @ whiskerR (whiskerR_pp_comp _ q r)^ _ =
    whiskerL _ (whiskerR_pp_comp _ q r)^ @ wlrnat p (q @ r).
Proof.
  by destruct p, q, r.
Defined. (* computes: SyntheticHomotopy/SyllepsisNatConcat's ehrnat_p1_pp and wlrnat_V_p_pp reduce through it at idpath *)

Definition wlrnat_pp_p {X} {a b c : X} {u v : a = b} {x y z : b = c}
  (p : x = y) (q : y = z) (r : u = v)
  : (wlrnat p r [-] wlrnat q r) @ whiskerL _ (whiskerL_pp_comp _ p q)^ =
    whiskerR (whiskerL_pp_comp _ p q)^ _ @ wlrnat (p @ q) r.
Proof.
  by destruct p, q, r.
Defined. (* computes: SyntheticHomotopy/SyllepsisNatConcat's ehrnat_p1_pp and wlrnat_V_p_pp reduce through it at idpath *)

(** [wlrnat p q] against [wlrnat q p], through the naturality of [eh]. *)
Definition wlrnat_V {X} {a : X} {u v x y : idpath a = idpath a} p q
  : whiskerR (wlrnat p q) (eh v y) @ (ehrnat q x [-] ehlnat v p) =
    (ehlnat u p [-] ehrnat q y) @ whiskerL (eh u x) (wlrnat q p)^.
Proof.
  destruct p, q.
  exact (lrucancel 1).
Defined. (* computes: SyntheticHomotopy/SyllepsisNatConcat's ehrnat_p1_pp and wlrnat_V_p_pp reduce through it at idpath *)
