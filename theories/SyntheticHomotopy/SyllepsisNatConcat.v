(** The naturality coherences of the syllepsis under concatenation.
    Given [ehrnat_p1 y] and [ehrnat_p1 z], the composite square
    [Ehrnat_p1_pp] is [ehrnat_p1 (y @ z)] ([ehrnat_p1_pp]); given
    [wlrnat_V x y] and [wlrnat_V x z], the composite [Wlrnat_V_p_pp] is
    [wlrnat_V x (y @ z)] ([wlrnat_V_p_pp]). Each composite is stated over
    arbitrary squares and built by path induction, so that
    SyntheticHomotopy/SyllepsisConcat can reduce through it.

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Syllepsis,
    lines 529–724 (from [Ehrnat_p1_pp] to [wlrnat_V_p_pp]);
    Ali Caglayan, Kristina Sojakova, Jarl G. Taxerås Flaten and the
    Coq-HoTT contributors. The module is outside the closed core of
    Coq-HoTT (docs/standards/kernel.md), so it is re-proved here.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Syllepsis (lines 529–724:
    Ehrnat_p1_pp, ehrnat_p1_pp, Wlrnat_V_p_pp, wlrnat_V_p_pp); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 192 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.SyntheticHomotopy Require Import EckmannHiltonSquares EckmannHiltonNatural.

(** The composite of the squares [ehrnat_p1 y] and [ehrnat_p1 z], over
    arbitrary squares. *)
Definition Ehrnat_p1_pp
  {X : Type}
  (* 0-paths *)
  {a0 a1 a2 : X}
  {b0 b1 b2 : X}
  {c0 c1 c2 : X}
  (* 1-paths *)
  {wry : a0 = b0}
  {wrz : b0 = c0}
  {wly : a1 = b1}
  {wlz : b1 = c1}
  {y : a2 = b2}
  {z : b2 = c2}
  {wryz : a0 = c0}
  {wlyz : a1 = c1}
  {a01 : a0 = a1}
  {a12 : a1 = a2}
  {b01 : b0 = b1}
  {b12 : b1 = b2}
  {c01 : c0 = c1}
  {c12 : c1 = c2}
  {a02 : a0 = a2}
  {c02 : c0 = c2}
  (* 2-paths *)
  {ehrnat_y : wry @ b01 = a01 @ wly}
  {ehrnat_z : wrz @ c01 = b01 @ wlz}
  {ehrnat_yz : wryz @ c01 = a01 @ wlyz}
  {ulnat_y : wly @ b12 = a12 @ y}
  {ulnat_z : wlz @ c12 = b12 @ z}
  {ulnat_yz : wlyz @ c12 = a12 @ (y @ z)}
  {urnat_y : wry @ (b01 @ b12) = a02 @ y}
  {urnat_z : wrz @ c02 = (b01 @ b12) @ z}
  {urnat_yz : wryz @ c02 = a02 @ (y @ z)}
  {wrpp_yz : wry @ wrz = wryz}
  {wlpp_yz : wly @ wlz = wlyz}
  (H_a02 : a01 @ a12 = a02)
  (H_c02 : c01 @ c12 = c02)
  (* 3-paths *)
  (H_ehrnat_yz : (ehrnat_y [-] ehrnat_z) @ whiskerL _ wlpp_yz =
    whiskerR wrpp_yz _ @ ehrnat_yz)
  (H_ulnat_yz : (ulnat_y [-] ulnat_z) = whiskerR wlpp_yz _ @ ulnat_yz)
  (H_urnat_yz : (urnat_y [-] urnat_z) = whiskerR wrpp_yz _ @ urnat_yz)
  (ehrnat_p1_y : (ehrnat_y [I] ulnat_y) @ whiskerR H_a02 _ = 1 @ urnat_y)
  (ehrnat_p1_z : (ehrnat_z [I] ulnat_z) @ 1 = whiskerL _ H_c02 @ urnat_z)
  : (ehrnat_yz [I] ulnat_yz) @ whiskerR H_a02 _ =
  whiskerL _ H_c02 @ urnat_yz.
Proof.
  apply moveR_Vp in H_urnat_yz, H_ulnat_yz, H_ehrnat_yz.
  destruct H_urnat_yz, H_ulnat_yz, H_ehrnat_yz.
  apply moveR_Vp in ehrnat_p1_y, ehrnat_p1_z.
  destruct ehrnat_p1_y, ehrnat_p1_z.
  destruct H_a02, H_c02.
  destruct wrpp_yz, wlpp_yz.
  destruct a01, a12, b01, b12, c01, c12.
  revert y ulnat_y.
  snapply equiv_path_ind_rlucancel.
  revert z ulnat_z.
  snapply equiv_path_ind_rlucancel.
  revert wly ehrnat_y.
  snapply equiv_path_ind_rlucancel.
  revert wlz ehrnat_z.
  snapply equiv_path_ind_rlucancel.
  destruct wry, wrz.
  reflexivity.
Defined. (* computes: SyntheticHomotopy/SyllepsisConcat's eh_V_p_pp_gen reduces through it *)

(** At the identity squares, the composite is the identity. *)
Example Ehrnat_p1_pp_1 {X : Type} (a : X)
  : @Ehrnat_p1_pp X a a a a a a a a a
      1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1
      1 1 1 1 1 1 1 1 1 1 = 1
  := idpath.

(** At the naturality squares of [eh], the composite is [ehrnat_p1 (q @ r)]. *)
Definition ehrnat_p1_pp {X} {a : X} {u v : idpath a = idpath a} (q : u = 1) (r : 1 = v)
  : Ehrnat_p1_pp (eh_p1 u) (eh_p1 v) (ehrnat_pp q r 1) (ulnat_pp q r) (urnat_pp q r)
    (ehrnat_p1 q) (ehrnat_p1 r) =
  ehrnat_p1 (q @ r).
Proof.
  revert u q.
  snapply (equiv_path_ind (equiv_path_inverse _)).
  by destruct r.
Qed.

(** The composite of the squares [wlrnat_V x y] and [wlrnat_V x z], over
    arbitrary squares. *)
Definition Wlrnat_V_p_pp
  {X : Type}
  (* 0-paths *)
  {a0 b0 c0 d0 e0 f0 : X}
  {a1 b1 c1 d1 e1 f1 : X}
  (* 1-paths *)
  {wlx0 : a0 = b0}
  {wlx1 : c0 = d0}
  {wlx2 : e0 = f0}
  {wrx0 : a1 = b1}
  {wrx1 : c1 = d1}
  {wrx2 : e1 = f1}
  {wry0 : b0 = d0}
  {wly0 : b1 = d1}
  {wry1 : a0 = c0}
  {wly1 : a1 = c1}
  {wrz0 : d0 = f0}
  {wlz0 : d1 = f1}
  {wrz1 : c0 = e0}
  {wlz1 : c1 = e1}
  {a01 : a0 = a1}
  {b01 : b0 = b1}
  {c01 : c0 = c1}
  {d01 : d0 = d1}
  {e01 : e0 = e1}
  {f01 : f0 = f1}
  {wryz0 : b0 = f0}
  {wlyz0 : b1 = f1}
  {wryz1 : a0 = e0}
  {wlyz1 : a1 = e1}
  (* 2-paths *)
  {ehlnat_x0 : wlx0 @ b01 = a01 @ wrx0}
  {ehlnat_x1 : wlx1 @ d01 = c01 @ wrx1}
  {ehlnat_x2 : wlx2 @ f01 = e01 @ wrx2}
  {ehrnat_y0 : wry0 @ d01 = b01 @ wly0}
  {ehrnat_y1 : wry1 @ c01 = a01 @ wly1}
  {ehrnat_z0 : wrz0 @ f01 = d01 @ wlz0}
  {ehrnat_z1 : wrz1 @ e01 = c01 @ wlz1}
  {ehrnat_yz0 : wryz0 @ f01 = b01 @ wlyz0}
  {ehrnat_yz1 : wryz1 @ e01 = a01 @ wlyz1}
  {wlrnat_x_y : wlx0 @ wry0 = wry1 @ wlx1}
  {wlrnat_y_x : wly1 @ wrx1 = wrx0 @ wly0}
  {wlrnat_x_z : wlx1 @ wrz0 = wrz1 @ wlx2}
  {wlrnat_z_x : wlz1 @ wrx2 = wrx1 @ wlz0}
  {wlrnat_x_yz : wlx0 @ wryz0 = wryz1 @ wlx2}
  {wlrnat_yz_x : wlyz1 @ wrx2 = wrx0 @ wlyz0}
  {wrpp_yz0 : wry0 @ wrz0 = wryz0}
  {wlpp_yz0 : wly0 @ wlz0 = wlyz0}
  {wrpp_yz1 : wry1 @ wrz1 = wryz1}
  {wlpp_yz1 : wly1 @ wlz1 = wlyz1}
  (* 3-paths *)
  (H_ehrnat_yz0 : (ehrnat_y0 [-] ehrnat_z0) @ whiskerL _ wlpp_yz0 =
    whiskerR wrpp_yz0 _ @ ehrnat_yz0)
  (H_ehrnat_yz1 : (ehrnat_y1 [-] ehrnat_z1) @ whiskerL _ wlpp_yz1 =
    whiskerR wrpp_yz1 _ @ ehrnat_yz1)
  (H_wlrnat_x_yz : (wlrnat_x_y [I] wlrnat_x_z) @ whiskerR wrpp_yz1 _ =
    whiskerL _ wrpp_yz0 @ wlrnat_x_yz)
  (H_wlrnat_yz_x : (wlrnat_y_x [-] wlrnat_z_x) @ whiskerL _ wlpp_yz0 =
    whiskerR wlpp_yz1 _ @ wlrnat_yz_x)
  (wlrnat_V_x_y : whiskerR wlrnat_x_y _ @ (ehrnat_y1 [-] ehlnat_x1) =
    (ehlnat_x0 [-] ehrnat_y0) @ whiskerL _ wlrnat_y_x^)
  (wlrnat_V_x_z : whiskerR wlrnat_x_z _ @ (ehrnat_z1 [-] ehlnat_x2) =
    (ehlnat_x1 [-] ehrnat_z0) @ whiskerL _ wlrnat_z_x^)
  : whiskerR wlrnat_x_yz _ @ (ehrnat_yz1 [-] ehlnat_x2) =
  (ehlnat_x0 [-] ehrnat_yz0) @ whiskerL _ wlrnat_yz_x^.
Proof.
  apply moveR_Vp in H_ehrnat_yz0, H_ehrnat_yz1.
  destruct H_ehrnat_yz0, H_ehrnat_yz1.
  apply moveR_Vp in H_wlrnat_x_yz, H_wlrnat_yz_x.
  destruct H_wlrnat_x_yz, H_wlrnat_yz_x.
  destruct a01, b01, c01, d01, e01, f01.
  apply moveL_pV in wlrnat_V_x_y.
  apply (concat (whiskerR_p1' wlrnat_x_y)^) in wlrnat_V_x_y.
  apply moveL_Vp, moveL_pV in wlrnat_V_x_y.
  apply symmetry in wlrnat_V_x_y.
  destruct wlrnat_V_x_y.
  apply moveL_pV in wlrnat_V_x_z.
  apply (concat (whiskerR_p1' wlrnat_x_z)^) in wlrnat_V_x_z.
  apply moveL_Vp, moveL_pV in wlrnat_V_x_z.
  apply symmetry in wlrnat_V_x_z.
  destruct wlrnat_V_x_z.
  destruct wrpp_yz0, wlpp_yz0, wrpp_yz1, wlpp_yz1.
  revert wlrnat_y_x wlrnat_z_x.
  revert wrx0 ehlnat_x0.
  snapply equiv_path_ind_rlucancel.
  revert wrx1 ehlnat_x1.
  snapply equiv_path_ind_rlucancel.
  revert wrx2 ehlnat_x2.
  snapply equiv_path_ind_rlucancel.
  revert wly0 ehrnat_y0.
  snapply equiv_path_ind_rlucancel.
  revert wly1 ehrnat_y1.
  snapply equiv_path_ind_rlucancel.
  revert wlz0 ehrnat_z0.
  snapply equiv_path_ind_rlucancel.
  revert wlz1 ehrnat_z1.
  snapply equiv_path_ind_rlucancel.
  destruct wry0, wry1, wrz0, wrz1.
  revert wlx0.
  snapply equiv_path_ind_lrucancel.
  revert wlx1.
  snapply equiv_path_ind_lrucancel.
  destruct wlx2.
  reflexivity.
Defined. (* computes: SyntheticHomotopy/SyllepsisConcat's eh_V_p_pp_gen reduces through it *)

(** At the identity squares, the composite is the identity. *)
Example Wlrnat_V_p_pp_1 {X : Type} (a : X)
  : @Wlrnat_V_p_pp X a a a a a a a a a a a a
      1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1
      1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1
      1 = 1
  := idpath.

(** At the naturality squares of [eh], the composite is [wlrnat_V p (q @ r)]. *)
Definition wlrnat_V_p_pp {X} {a : X} {u v w : idpath a = idpath a} (p : 1 = w) (q : u = 1) (r : 1 = v)
  : Wlrnat_V_p_pp (ehrnat_pp q r _) (ehrnat_pp q r _) (wlrnat_p_pp p q r) (wlrnat_pp_p q r p)
    (wlrnat_V p q) (wlrnat_V p r) =
  wlrnat_V p (q @ r).
Proof.
  revert u q.
  snapply (equiv_path_ind (equiv_path_inverse _)).
  by destruct p, r.
Qed.
