(** The syllepsis and concatenation. [eh_V p (q @ r)], the syllepsis
    at a concatenation, is the composite of [eh_V p q] and [eh_V p r]
    through [eh_p_pp] and [eh_pp_p] ([eh_V_p_pp]). It is proved from a
    general form over arbitrary squares ([eh_V_p_pp_gen]), whose proof
    is path induction on about eighty variables; the tactic
    [generalize_goal] first replaces the goal by an arbitrary family [P]
    of the context, so that the inductions act on a small term.

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Syllepsis,
    lines 726–1026 (from [equiv_helper] to [eh_V_p_pp]); Ali Caglayan,
    Kristina Sojakova, Jarl G. Taxerås Flaten and the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here. At fd312335
    [generalize_goal] is written in Ltac2; this file keeps upstream's
    earlier Ltac1 form (the parent of upstream commit 62fc7294), so that
    it needs no Ltac2. Upstream's local [concat_pp_p_p_pp] (line 201) is
    defined here.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Syllepsis (lines 726–1026:
    generalize_goal, equiv_helper, equiv_path_ind_moveL_Mp, eh_V_p_pp_gen,
    eh_V_p_pp; with concat_pp_p_p_pp, lines 201–205); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 261 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.SyntheticHomotopy Require Import EckmannHiltonSquares EckmannHiltonNatural
  EckmannHiltonConcat Syllepsis SyllepsisNatConcat.

(** Reassociating a triple concatenation and back is the identity. *)
Local Definition concat_pp_p_p_pp {A} {u v x y : A} (p : u = v) (q : v = x) (r : x = y)
  : concat_pp_p p q r @ concat_p_pp p q r = 1.
Proof.
  by destruct p, q, r.
Defined. (* computes: eh_V_p_pp_gen below reduces through it at idpath *)

Example concat_pp_p_p_pp_1 {A} (u : A)
  : concat_pp_p_p_pp (idpath u) 1 1 = 1
  := idpath.

(** [generalize_goal X] takes a goal [forall a b c ..., G] and asserts
    [X : forall P, _ -> forall a b c ..., P a b c ...], from which the
    goal follows; the [_] is filled in by the proof of [X]. *)
Local Ltac apply_P ty P :=
  lazymatch ty with
  | forall a : ?A, ?ty
    => let ty' := fresh in
       let P' := fresh in
       constr:(forall a : A,
                  (* Bind [ty] in [match] so that we avoid issues such as https://github.com/coq/coq/issues/7299 and similar ones.  Without [return _], [match] tries two ways to elaborate the branches, which results in exponential blowup on failure. *)
                  match ty, P a return _ with
                  | ty', P'
                    => ltac:(let ty := (eval cbv delta [ty'] in ty') in
                             let P := (eval cbv delta [P'] in P') in
                             clear ty' P';
                             let res := apply_P ty P in
                             exact res)
                  end)
  | _ => P
  end.

Local Ltac make_P_and_evar ty :=
  let P := fresh "P" in
  open_constr:(forall P : _, _ -> ltac:(let res := apply_P ty P in exact res)).

Local Ltac generalize_goal X :=
  match goal with |- ?G => let T := make_P_and_evar G in assert (X : T) end.

(** An equivalence used twice below. *)
Local Definition equiv_helper {X} {a b : X} {p q r : a = b} (t : q @ 1 = r) (u : p @ 1 = r) (s : p = q)
  : ((concat_p1 p)^ @ (u @ t^)) @ (concat_p1 q) = s
    <~> whiskerR s 1 @ t = u.
Proof.
  snapply (_ oE equiv_path_inverse _ _).
  snapply (_ oE equiv_moveR_pV _ _ _).
  snapply (_ oE equiv_moveR_Mp _ _ _).
  snapply (_ oE equiv_concat_l (whiskerR_p1' s) _).
  exact (equiv_moveR_pM _ _ _).
Defined. (* data: an equivalence, along which eh_V_p_pp_gen inducts *)

(** Path induction along [equiv_moveL_Mp]. *)
Definition equiv_path_ind_moveL_Mp {X} (a b c : X) (p : a = c) (r : a = b)
           (P : forall (q : b = c), p = r @ q -> Type)
           (i : P (r^ @ p) (equiv_moveL_Mp _ _ _ 1))
  : forall (q : b = c) (s : p = r @ q), P q s.
Proof.
  exact (equiv_path_ind (fun q => (equiv_moveL_Mp q _ _)) P i).
Defined. (* data: an eliminator; eh_V_p_pp_gen computes through it *)

(** At reflexivity it returns its base case. *)
Example equiv_path_ind_moveL_Mp_1 {X} (a : X)
  (P : forall q : a = a, idpath a = idpath a @ q -> Type) (i : P 1 1)
  : equiv_path_ind_moveL_Mp a a a 1 1 P i 1 1 = i
  := idpath.

(** The coherence over arbitrary squares, proved by path induction. *)
Definition eh_V_p_pp_gen {X : Type}

           (* 0-paths *)
           {a b c d e f : X}

           (* 1-paths *)
           {wlx0 x0 wrx0 : a = b}
           {wlx1 x1 wrx1 : c = d}
           {wlx2 x2 wrx2 : e = f}

           {wly0 y0 wry0 : b = d}
           {wly1 y1 wry1 : a = c}

           {wlz0 z0 wrz0 : d = f}
           {wlz1 z1 wrz1 : c = e}

           {wlyz0 wryz0 : b = f}
           {wlyz1 wryz1 : a = e}

           (* 2-paths *)
           {ulnat_x0 : wlx0 @ 1 = 1 @ x0}
           {urnat_x0 : wrx0 @ 1 = 1 @ x0}
           {ulnat_x1 : wlx1 @ 1 = 1 @ x1}
           {urnat_x1 : wrx1 @ 1 = 1 @ x1}
           {ulnat_x2 : wlx2 @ 1 = 1 @ x2}
           {urnat_x2 : wrx2 @ 1 = 1 @ x2}

           {ulnat_y0 : wly0 @ 1 = 1 @ y0}
           {urnat_y0 : wry0 @ 1 = 1 @ y0}
           {ulnat_y1 : wly1 @ 1 = 1 @ y1}
           {urnat_y1 : wry1 @ 1 = 1 @ y1}

           {ulnat_z0 : wlz0 @ 1 = 1 @ z0}
           {urnat_z0 : wrz0 @ 1 = 1 @ z0}
           {ulnat_z1 : wlz1 @ 1 = 1 @ z1}
           {urnat_z1 : wrz1 @ 1 = 1 @ z1}

           {ulnat_yz0 : wlyz0 @ 1 = 1 @ (y0 @ z0)}
           {urnat_yz0 : wryz0 @ 1 = 1 @ (y0 @ z0)}
           {ulnat_yz1 : wlyz1 @ 1 = 1 @ (y1 @ z1)}
           {urnat_yz1 : wryz1 @ 1 = 1 @ (y1 @ z1)}

           {ehlnat_x0 : wlx0 @ 1 = 1 @ wrx0}
           {ehlnat_x1 : wlx1 @ 1 = 1 @ wrx1}
           {ehlnat_x2 : wlx2 @ 1 = 1 @ wrx2}

           {ehrnat_y0 : wry0 @ 1 = 1 @ wly0}
           {ehrnat_y1 : wry1 @ 1 = 1 @ wly1}

           {ehrnat_z0 : wrz0 @ 1 = 1 @ wlz0}
           {ehrnat_z1 : wrz1 @ 1 = 1 @ wlz1}

           {ehrnat_yz0 : wryz0 @ 1 = 1 @ wlyz0}
           {ehrnat_yz1 : wryz1 @ 1 = 1 @ wlyz1}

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
           {H_ulnat_yz0 : (ulnat_y0 [-] ulnat_z0) = whiskerR wlpp_yz0 _ @ ulnat_yz0}
           {H_urnat_yz0 : (urnat_y0 [-] urnat_z0) = whiskerR wrpp_yz0 _ @ urnat_yz0}
           {H_ulnat_yz1 : (ulnat_y1 [-] ulnat_z1) = whiskerR wlpp_yz1 _ @ ulnat_yz1}
           {H_urnat_yz1 : (urnat_y1 [-] urnat_z1) = whiskerR wrpp_yz1 _ @ urnat_yz1}
           {H_ehrnat_yz0 : (ehrnat_y0 [-] ehrnat_z0) @ whiskerL _ wlpp_yz0 =
                             whiskerR wrpp_yz0 _ @ ehrnat_yz0}
           {H_ehrnat_yz1 : (ehrnat_y1 [-] ehrnat_z1) @ whiskerL _ wlpp_yz1 =
                             whiskerR wrpp_yz1 _ @ ehrnat_yz1}
           {H_wlrnat_x_yz : (wlrnat_x_y [I] wlrnat_x_z) @ whiskerR wrpp_yz1 _ =
                              whiskerL _ wrpp_yz0 @ wlrnat_x_yz}
           {H_wlrnat_yz_x : (wlrnat_y_x [-] wlrnat_z_x) @ whiskerL _ wlpp_yz0 =
                              whiskerR wlpp_yz1 _ @ wlrnat_yz_x}
           (ehlnat_1p_x0 : (ehlnat_x0 [I] urnat_x0) @ 1 = 1 @ ulnat_x0)
           (ehlnat_1p_x1 : (ehlnat_x1 [I] urnat_x1) @ 1 = 1 @ ulnat_x1)
           (ehlnat_1p_x2 : (ehlnat_x2 [I] urnat_x2) @ 1 = 1 @ ulnat_x2)
           {ehrnat_p1_y0 : (ehrnat_y0 [I] ulnat_y0) @ 1 = 1 @ urnat_y0}
           {ehrnat_p1_y1 : (ehrnat_y1 [I] ulnat_y1) @ 1 = 1 @ urnat_y1}
           {ehrnat_p1_z0 : (ehrnat_z0 [I] ulnat_z0) @ 1 = 1 @ urnat_z0}
           {ehrnat_p1_z1 : (ehrnat_z1 [I] ulnat_z1) @ 1 = 1 @ urnat_z1}
           {ehrnat_p1_yz0 : (ehrnat_yz0 [I] ulnat_yz0) @ 1 = 1 @ urnat_yz0}
           {ehrnat_p1_yz1 : (ehrnat_yz1 [I] ulnat_yz1) @ 1 = 1 @ urnat_yz1}
           {wlrnat_V_x_y : whiskerR wlrnat_x_y _ @ (ehrnat_y1 [-] ehlnat_x1) =
                             (ehlnat_x0 [-] ehrnat_y0) @ whiskerL _ wlrnat_y_x^}
           {wlrnat_V_x_z : whiskerR wlrnat_x_z _ @ (ehrnat_z1 [-] ehlnat_x2) =
                             (ehlnat_x1 [-] ehrnat_z0) @ whiskerL _ wlrnat_z_x^}
           {wlrnat_V_x_yz : whiskerR wlrnat_x_yz _ @ (ehrnat_yz1 [-] ehlnat_x2) =
                              (ehlnat_x0 [-] ehrnat_yz0) @ whiskerL _ wlrnat_yz_x^}

           (* 4-paths *)
           (H_ehrnat_p1_yz0
             : Ehrnat_p1_pp 1 1 H_ehrnat_yz0 H_ulnat_yz0 H_urnat_yz0 ehrnat_p1_y0 ehrnat_p1_z0 =
               ehrnat_p1_yz0)
           (H_ehrnat_p1_yz1
             : Ehrnat_p1_pp 1 1 H_ehrnat_yz1 H_ulnat_yz1 H_urnat_yz1 ehrnat_p1_y1 ehrnat_p1_z1 =
               ehrnat_p1_yz1)
           (H_wlrnat_V_x_yz
             : Wlrnat_V_p_pp H_ehrnat_yz0 H_ehrnat_yz1 H_wlrnat_x_yz H_wlrnat_yz_x wlrnat_V_x_y wlrnat_V_x_z =
               wlrnat_V_x_yz)
  : let eh_x_y := concat_p_pp x0 y0 z0 @
                 whiskerR (((rlucancel_inv (ulnat_x0 [-] urnat_y0))^ @ wlrnat_x_y) @
                            rlucancel_inv (urnat_y1 [-] ulnat_x1)) z0 in
    whiskerR (concat_p1 _ @@ concat_p1 _) eh_x_y @
    whiskerR (eh_V_gen (ehlnat_1p_x0) (ehlnat_1p_x2) (ehrnat_p1_yz0) (ehrnat_p1_yz1) wlrnat_V_x_yz) eh_x_y @
    lrucancel 1 @
    whiskerL eh_x_y (concat_pp_p_p_pp _ _ _)^ @
    whiskerL eh_x_y (concat_p1 _ @@ concat_p1 _)^ =
    (eh_p_pp_gen H_urnat_yz0 H_urnat_yz1 H_wlrnat_x_yz [-]
     lrucancel (whiskerL _ (ap (fun p => whiskerL y1 p)
                               (moveL_V1 _ _ (eh_V_gen ehlnat_1p_x1 ehlnat_1p_x2
                                                       ehrnat_p1_z0 ehrnat_p1_z1 wlrnat_V_x_z))))) [-]
    (eh_pp_p_gen H_ulnat_yz1 H_ulnat_yz0 H_wlrnat_yz_x [-]
     lrucancel (whiskerL _ (ap (fun p => whiskerR p z0)
                               (moveL_1V _ _ (eh_V_gen ehlnat_1p_x0 ehlnat_1p_x1
                                                       ehrnat_p1_y0 ehrnat_p1_y1 wlrnat_V_x_y))))).
Proof.
  (* For some reason, it's most efficient to destruct a few things here but the rest within the subgoal. *)
  destruct H_ehrnat_p1_yz0, H_ehrnat_p1_yz1, H_wlrnat_V_x_yz.

  (* For efficiency purposes, we generalize the goal to an arbitrary function [P] of the context (except for [X] and [a]), and do all of the induction steps in this generality.  This reduces the size of the term that Coq needs to manipulate, speeding up the proof.  The same proof works with the next three lines removed and with the second and third last lines removed. *)
  revert_until a.
  generalize_goal lem.
  { intros P H; intros.

  destruct wry0, wry1, wrz0, wrz1.
  destruct wrpp_yz0, wlpp_yz0, wrpp_yz1, wlpp_yz1.

  revert wlrnat_x_yz H_wlrnat_x_yz.
  snapply equiv_path_ind_moveL_Mp.

  revert wlrnat_x_y wlrnat_V_x_y.
  snapply (equiv_path_ind (equiv_helper _ _)).
  revert wlrnat_x_z wlrnat_V_x_z.
  snapply (equiv_path_ind (equiv_helper _ _)).

  revert ulnat_x0 ehlnat_1p_x0.
  snapply equiv_path_ind_rlucancel.
  revert ulnat_x1 ehlnat_1p_x1.
  snapply equiv_path_ind_rlucancel.
  revert ulnat_x2 ehlnat_1p_x2.
  snapply equiv_path_ind_rlucancel.

  revert urnat_yz0 H_urnat_yz0.
  snapply equiv_path_ind_moveL_Mp.
  revert urnat_yz1 H_urnat_yz1.
  snapply equiv_path_ind_moveL_Mp.
  revert wlrnat_yz_x H_wlrnat_yz_x.
  snapply equiv_path_ind_moveL_Mp.
  revert ehrnat_yz0 H_ehrnat_yz0.
  snapply equiv_path_ind_moveL_Mp.
  revert ehrnat_yz1 H_ehrnat_yz1.
  snapply equiv_path_ind_moveL_Mp.
  revert ulnat_yz1 H_ulnat_yz1.
  snapply equiv_path_ind_moveL_Mp.
  revert ulnat_yz0 H_ulnat_yz0.
  snapply equiv_path_ind_moveL_Mp.

  revert urnat_y0 ehrnat_p1_y0.
  snapply equiv_path_ind_rlucancel.
  revert urnat_y1 ehrnat_p1_y1.
  snapply equiv_path_ind_rlucancel.
  revert urnat_z0 ehrnat_p1_z0.
  snapply equiv_path_ind_rlucancel.
  revert urnat_z1 ehrnat_p1_z1.
  snapply equiv_path_ind_rlucancel.

  revert x0 urnat_x0.
  snapply equiv_path_ind_rlucancel.
  revert x1 urnat_x1.
  snapply equiv_path_ind_rlucancel.
  revert x2 urnat_x2.
  snapply equiv_path_ind_rlucancel.
  revert y0 ulnat_y0.
  snapply equiv_path_ind_rlucancel.
  revert y1 ulnat_y1.
  snapply equiv_path_ind_rlucancel.
  revert z0 ulnat_z0.
  snapply equiv_path_ind_rlucancel.
  revert z1 ulnat_z1.
  snapply equiv_path_ind_rlucancel.

  revert wlrnat_y_x. (* Paired with wlx0 below. *)
  revert wrx0 ehlnat_x0.
  snapply equiv_path_ind_rlucancel.
  revert wlrnat_z_x. (* Paired with wlx1 below. *)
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

  revert wlx1.
  snapply equiv_path_ind_lrucancel.
  revert wlx0.
  snapply equiv_path_ind_lrucancel.

  destruct wlx2.
  (* Remove the next two lines if not using the [generalize_goal] tactic. *)
  exact H. }
  apply lem.
  reflexivity.
Qed.

(** [eh_V p (q @ r)] is the composite of [eh_V p q] and [eh_V p r]. *)
Definition eh_V_p_pp {X} {a : X} (p q r : idpath (idpath a) = idpath (idpath a))
  : whiskerR (concat_p1 _ @@ concat_p1 _) _ @ whiskerR (eh_V p (q @ r)) _ @ lrucancel 1 @
  whiskerL _ (concat_pp_p_p_pp _ _ _)^ @ whiskerL _ (concat_p1 _ @@ concat_p1 _)^ =
  (eh_p_pp_gen (urnat_pp q r) (urnat_pp q r) (wlrnat_p_pp p q r) [-]
   lrucancel (whiskerL _ (ap (fun p => whiskerL q p) (moveL_V1 _ _ (eh_V p r))))) [-]
  (eh_pp_p_gen (ulnat_pp q r) (ulnat_pp q r) (wlrnat_pp_p q r p) [-]
   lrucancel (whiskerL _ (ap (fun p => whiskerR p r) (moveL_1V _ _ (eh_V p q))))).
Proof.
  exact (eh_V_p_pp_gen _ _ _ (ehrnat_p1_pp q r) (ehrnat_p1_pp q r) (wlrnat_V_p_pp p q r)).
Qed.
