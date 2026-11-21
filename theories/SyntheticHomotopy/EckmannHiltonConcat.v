(** Eckmann–Hilton and concatenation. For 2-loops, [eh p (q @ r)] is
    [eh p q] followed by [eh p r] ([eh_p_pp]), and [eh (p @ q) r] is
    [eh p r] after [eh q r] ([eh_pp_p]). Each is proved from a general
    form over arbitrary squares, which path induction on the unit
    cancellations reduces to reflexivity, and is then applied to the
    squares of SyntheticHomotopy/EckmannHiltonNatural.

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Syllepsis,
    lines 282–440 (from [eh_p_pp_gen] to [eh_pp_p]); Ali Caglayan,
    Kristina Sojakova, Jarl G. Taxerås Flaten and the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Syllepsis (lines 282–440:
    eh_p_pp_gen, eh_p_pp, eh_pp_p_gen, eh_pp_p); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 156 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.SyntheticHomotopy Require Import EckmannHiltonSquares EckmannHiltonNatural.

(** [eh p (q @ r)] relates to [eh p q] and [eh p r]. *)
Definition eh_p_pp_gen
  {X : Type}
  (* 0-paths *)
  {a b c d e f : X}
  (* 1-paths *)
  {wlx0 x0 : a = b}
  {wlx1 x1 : c = d}
  {wlx2 x2 : e = f}
  {wry0 y0 : b = d}
  {wry1 y1 : a = c}
  {wrz0 z0 : d = f}
  {wrz1 z1 : c = e}
  {wryz0 : b = f}
  {wryz1 : a = e}
  (* 2-paths *)
  {ulnat_x0 : wlx0 @ 1 = 1 @ x0}
  {ulnat_x1 : wlx1 @ 1 = 1 @ x1}
  {ulnat_x2 : wlx2 @ 1 = 1 @ x2}
  {urnat_y0 : wry0 @ 1 = 1 @ y0}
  {urnat_y1 : wry1 @ 1 = 1 @ y1}
  {urnat_z0 : wrz0 @ 1 = 1 @ z0}
  {urnat_z1 : wrz1 @ 1 = 1 @ z1}
  {urnat_yz0 : wryz0 @ 1 = 1 @ (y0 @ z0)}
  {urnat_yz1 : wryz1 @ 1 = 1 @ (y1 @ z1)}
  {wlrnat_x_y : wlx0 @ wry0 = wry1 @ wlx1}
  {wlrnat_x_z : wlx1 @ wrz0 = wrz1 @ wlx2}
  {wlrnat_x_yz : wlx0 @ wryz0 = wryz1 @ wlx2}
  {wrpp_yz0 : wry0 @ wrz0 = wryz0}
  {wrpp_yz1 : wry1 @ wrz1 = wryz1}
  (* 3-paths *)
  (H_urnat_yz0 : (urnat_y0 [-] urnat_z0) = whiskerR wrpp_yz0 _ @ urnat_yz0)
  (H_urnat_yz1 : (urnat_y1 [-] urnat_z1) = whiskerR wrpp_yz1 _ @ urnat_yz1)
  (H_wlrnat_x_yz : (wlrnat_x_y [I] wlrnat_x_z) @ whiskerR wrpp_yz1 _ =
    whiskerL _ wrpp_yz0 @ wlrnat_x_yz)
  : let EH_x_y := (rlucancel_inv (ulnat_x0 [-] urnat_y0))^ @
      wlrnat_x_y @ rlucancel_inv (urnat_y1 [-] ulnat_x1) in
    let EH_x_z := (rlucancel_inv (ulnat_x1 [-] urnat_z0))^ @
      wlrnat_x_z @ rlucancel_inv (urnat_z1 [-] ulnat_x2) in
    let EH_x_yz := (rlucancel_inv (ulnat_x0 [-] urnat_yz0))^ @
      wlrnat_x_yz @ rlucancel_inv (urnat_yz1 [-] ulnat_x2) in
    EH_x_yz @ (concat_pp_p _ _ _ @ whiskerL _ EH_x_z^) =
      concat_p_pp _ _ _ @ whiskerR EH_x_y _ @ concat_pp_p _ _ _.
Proof.
  apply moveR_Vp in H_urnat_yz0, H_urnat_yz1, H_wlrnat_x_yz.
  destruct H_urnat_yz0, H_urnat_yz1, H_wlrnat_x_yz.
  destruct wrpp_yz0, wrpp_yz1.
  revert x0 ulnat_x0.
  snapply equiv_path_ind_rlucancel.
  revert x1 ulnat_x1.
  snapply equiv_path_ind_rlucancel.
  revert x2 ulnat_x2.
  snapply equiv_path_ind_rlucancel.
  revert y0 urnat_y0.
  snapply equiv_path_ind_rlucancel.
  revert y1 urnat_y1.
  snapply equiv_path_ind_rlucancel.
  revert z0 urnat_z0.
  snapply equiv_path_ind_rlucancel.
  revert z1 urnat_z1.
  snapply equiv_path_ind_rlucancel.
  destruct wry0, wry1, wrz0, wrz1.
  revert wlx2 wlrnat_x_z.
  snapply equiv_path_ind_rlucancel.
  revert wlx1 wlrnat_x_y.
  snapply equiv_path_ind_rlucancel.
  destruct wlx0.
  reflexivity.
Defined. (* computes: SyntheticHomotopy/SyllepsisConcat's eh_V_p_pp_gen reduces through it at idpath *)

Theorem eh_p_pp {X} {a : X} (p q r : idpath a = idpath a)
  : eh p (q @ r) @ (concat_pp_p _ _ _ @ whiskerL _ (eh p r)^) =
  concat_p_pp _ _ _ @ whiskerR (eh p q) _ @ concat_pp_p _ _ _.
Proof.
  napply eh_p_pp_gen.
  - exact (urnat_pp q r).
  - exact (urnat_pp q r).
  - exact (wlrnat_p_pp p q r).
Qed.

(** [eh (p @ q) r] relates to [eh p r] and [eh q r]. *)
Definition eh_pp_p_gen
  {X : Type}
  (* 0-paths *)
  {a b c d e f : X}
  (* 1-paths *)
  {wlx0 x0 : a = b}
  {wlx1 x1 : d = e}
  {wly0 y0 : b = c}
  {wly1 y1 : e = f}
  {wrz0 z0 : c = f}
  {wrz1 z1 : b = e}
  {wrz2 z2 : a = d}
  {wlxy0 : a = c}
  {wlxy1 : d = f}
  (* 2-paths *)
  {ulnat_x0 : wlx0 @ 1 = 1 @ x0}
  {ulnat_x1 : wlx1 @ 1 = 1 @ x1}
  {ulnat_y0 : wly0 @ 1 = 1 @ y0}
  {ulnat_y1 : wly1 @ 1 = 1 @ y1}
  {urnat_z0 : wrz0 @ 1 = 1 @ z0}
  {urnat_z1 : wrz1 @ 1 = 1 @ z1}
  {urnat_z2 : wrz2 @ 1 = 1 @ z2}
  {ulnat_xy0 : wlxy0 @ 1 = 1 @ (x0 @ y0)}
  {ulnat_xy1 : wlxy1 @ 1 = 1 @ (x1 @ y1)}
  {wlrnat_x_z : wlx0 @ wrz1 = wrz2 @ wlx1}
  {wlrnat_y_z : wly0 @ wrz0 = wrz1 @ wly1}
  {wlrnat_xy_z : wlxy0 @ wrz0 = wrz2 @ wlxy1}
  {wlpp_xy0 : wlx0 @ wly0 = wlxy0}
  {wlpp_xy1 : wlx1 @ wly1 = wlxy1}
  (* 3-paths *)
  (H_ulnat_xy0 : (ulnat_x0 [-] ulnat_y0) = whiskerR wlpp_xy0 _ @ ulnat_xy0)
  (H_ulnat_xy1 : (ulnat_x1 [-] ulnat_y1) = whiskerR wlpp_xy1 _ @ ulnat_xy1)
  (H_wlrnat_xy_z : (wlrnat_x_z [-] wlrnat_y_z) @ whiskerL _ wlpp_xy1 =
    whiskerR wlpp_xy0 _ @ wlrnat_xy_z)
  : let EH_x_z := (rlucancel_inv (ulnat_x0 [-] urnat_z1))^ @
      wlrnat_x_z @ rlucancel_inv (urnat_z2 [-] ulnat_x1) in
    let EH_y_z := (rlucancel_inv (ulnat_y0 [-] urnat_z0))^ @
      wlrnat_y_z @ rlucancel_inv (urnat_z1 [-] ulnat_y1) in
    let EH_xy_z := (rlucancel_inv (ulnat_xy0 [-] urnat_z0))^ @
      wlrnat_xy_z @ rlucancel_inv (urnat_z2 [-] ulnat_xy1) in
    EH_xy_z @ (concat_p_pp _ _ _ @ whiskerR EH_x_z^ _) =
      concat_pp_p _ _ _ @ whiskerL _ EH_y_z @ concat_p_pp _ _ _.
Proof.
  apply moveR_Vp in H_ulnat_xy0, H_ulnat_xy1, H_wlrnat_xy_z.
  destruct H_ulnat_xy0, H_ulnat_xy1, H_wlrnat_xy_z.
  destruct wlpp_xy0, wlpp_xy1.
  revert x0 ulnat_x0.
  snapply equiv_path_ind_rlucancel.
  revert x1 ulnat_x1.
  snapply equiv_path_ind_rlucancel.
  revert y0 ulnat_y0.
  snapply equiv_path_ind_rlucancel.
  revert y1 ulnat_y1.
  snapply equiv_path_ind_rlucancel.
  revert z0 urnat_z0.
  snapply equiv_path_ind_rlucancel.
  revert z1 urnat_z1.
  snapply equiv_path_ind_rlucancel.
  revert z2 urnat_z2.
  snapply equiv_path_ind_rlucancel.
  destruct wlx0, wlx1, wly0, wly1.
  revert wrz2 wlrnat_x_z.
  snapply equiv_path_ind_lrucancel.
  revert wrz1 wlrnat_y_z.
  snapply equiv_path_ind_lrucancel.
  destruct wrz0.
  reflexivity.
Defined. (* computes: SyntheticHomotopy/SyllepsisConcat's eh_V_p_pp_gen reduces through it at idpath *)

Theorem eh_pp_p {X} {a : X} (p q r : idpath a = idpath a)
  : eh (p @ q) r @ (concat_p_pp _ _ _ @ whiskerR (eh p r)^ _) =
  concat_pp_p _ _ _ @ whiskerL _ (eh q r) @ concat_p_pp _ _ _.
Proof.
  napply eh_pp_p_gen.
  - exact (ulnat_pp p q).
  - exact (ulnat_pp p q).
  - exact (wlrnat_pp_p p q r).
Qed.
