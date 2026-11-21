(** The syllepsis. For 3-loops
    [p q : idpath (idpath a) = idpath (idpath a)], braiding [p] past [q]
    and then [q] past [p] is the identity: [eh_V : eh p q @ eh q p = 1].
    It is proved from a general form over arbitrary squares, which path
    induction on the unit cancellations reduces to reflexivity, applied
    to the naturality squares of SyntheticHomotopy/EckmannHiltonNatural.

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Syllepsis,
    lines 442–528 ([eh_V_gen], [eh_V]); Ali Caglayan,
    Kristina Sojakova, Jarl G. Taxerås Flaten and the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Syllepsis (lines 442–528:
    eh_V_gen, eh_V); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 83
    upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.SyntheticHomotopy Require Import EckmannHiltonSquares EckmannHiltonNatural.

(** [eh p q] followed by [eh q p] is the identity, for 3-loops. *)
Definition eh_V_gen
  {X : Type}
  (* 0-paths *)
  {a b c d : X}
  (* 1-paths *)
  {wlx0 x0 wrx0 : a = b}
  {wlx1 x1 wrx1 : c = d}
  {wly0 y0 wry0 : b = d}
  {wly1 y1 wry1 : a = c}
  (* 2-paths *)
  {ulnat_x0 : wlx0 @ 1 = 1 @ x0}
  {urnat_x0 : wrx0 @ 1 = 1 @ x0}
  {ulnat_x1 : wlx1 @ 1 = 1 @ x1}
  {urnat_x1 : wrx1 @ 1 = 1 @ x1}
  {ulnat_y0 : wly0 @ 1 = 1 @ y0}
  {urnat_y0 : wry0 @ 1 = 1 @ y0}
  {ulnat_y1 : wly1 @ 1 = 1 @ y1}
  {urnat_y1 : wry1 @ 1 = 1 @ y1}
  {ehlnat_x0 : wlx0 @ 1 = 1 @ wrx0}
  {ehlnat_x1 : wlx1 @ 1 = 1 @ wrx1}
  {ehrnat_y0 : wry0 @ 1 = 1 @ wly0}
  {ehrnat_y1 : wry1 @ 1 = 1 @ wly1}
  {wlrnat_x_y : wlx0 @ wry0 = wry1 @ wlx1}
  {wlrnat_y_x : wly1 @ wrx1 = wrx0 @ wly0}
  (* 3-paths *)
  (ehlnat_1p_x0 : (ehlnat_x0 [I] urnat_x0) @ 1  = 1 @ ulnat_x0)
  (ehlnat_1p_x1 : (ehlnat_x1 [I] urnat_x1) @ 1 = 1 @ ulnat_x1)
  (ehrnat_p1_y0 : (ehrnat_y0 [I] ulnat_y0) @ 1 = 1 @ urnat_y0)
  (ehrnat_p1_y1 : (ehrnat_y1 [I] ulnat_y1) @ 1 = 1 @ urnat_y1)
  (wlrnat_V_x_y : whiskerR wlrnat_x_y _ @ (ehrnat_y1 [-] ehlnat_x1) =
    (ehlnat_x0 [-] ehrnat_y0) @ whiskerL _ wlrnat_y_x^)
  : let EH_x_y := (rlucancel_inv (ulnat_x0 [-] urnat_y0))^ @
      wlrnat_x_y @ rlucancel_inv (urnat_y1 [-] ulnat_x1) in
    let EH_y_x := (rlucancel_inv (ulnat_y1 [-] urnat_x1))^ @
      wlrnat_y_x @ rlucancel_inv (urnat_x0 [-] ulnat_y0) in
    EH_x_y @ EH_y_x = 1.
Proof.
  apply moveL_pV in wlrnat_V_x_y.
  apply (concat (whiskerR_p1' wlrnat_x_y)^) in wlrnat_V_x_y.
  apply moveL_Vp, moveL_pV in wlrnat_V_x_y.
  apply symmetry in wlrnat_V_x_y.
  destruct wlrnat_V_x_y.
  revert ulnat_x0 ehlnat_1p_x0.
  snapply equiv_path_ind_rlucancel.
  revert ulnat_x1 ehlnat_1p_x1.
  snapply equiv_path_ind_rlucancel.
  revert urnat_y0 ehrnat_p1_y0.
  snapply equiv_path_ind_rlucancel.
  revert urnat_y1 ehrnat_p1_y1.
  snapply equiv_path_ind_rlucancel.

  revert x0 urnat_x0.
  snapply equiv_path_ind_rlucancel.
  revert x1 urnat_x1.
  snapply equiv_path_ind_rlucancel.
  revert y0 ulnat_y0.
  snapply equiv_path_ind_rlucancel.
  revert y1 ulnat_y1.
  snapply equiv_path_ind_rlucancel.

  revert wlrnat_y_x.
  revert wrx0 ehlnat_x0.
  snapply equiv_path_ind_rlucancel.
  revert wrx1 ehlnat_x1.
  snapply equiv_path_ind_rlucancel.
  revert wly0 ehrnat_y0.
  snapply equiv_path_ind_rlucancel.
  revert wly1 ehrnat_y1.
  snapply equiv_path_ind_rlucancel.

  destruct wry0, wry1, wlx1.
  revert wlx0.
  snapply equiv_path_ind_lrucancel.
  reflexivity.
Defined. (* computes: SyntheticHomotopy/SyllepsisConcat's eh_V_p_pp_gen reduces through it at idpath *)

Theorem eh_V {X} {a : X} (p q : idpath (idpath a) = idpath (idpath a))
  : eh p q @ eh q p = 1.
Proof.
  napply eh_V_gen.
  - exact (ehlnat_1p p).
  - exact (ehlnat_1p p).
  - exact (ehrnat_p1 q).
  - exact (ehrnat_p1 q).
  - exact (wlrnat_V p q).
Defined. (* computes: SyntheticHomotopy/SyllepsisConcat's eh_V_p_pp unfolds it to eh_V_gen *)
