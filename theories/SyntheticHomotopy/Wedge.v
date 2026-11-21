(** Wedge sums of pointed types. [X \/ Y] is the pushout of the two
    base points, with the glue path [wglue] between them. The file
    gives the inclusions [wedge_inl] and [wedge_inr], recursion into
    pointed and unpointed types ([wedge_rec], [wedge_rec']), induction
    ([wedge_ind]) with its variants for homotopies, the projections
    [wedge_pr1] and [wedge_pr2] and the inclusion [wedge_incl] into the
    product; a pointed map out of a wedge is determined up to pointed
    homotopy by its restrictions ([wedge_up]), so the wedge is the
    binary coproduct of pointed types ([hasbinarycoproducts_ptype]).

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Wedge
    (lines 1-201); the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here, with upstream's definitions and proofs, onto
    Categories' wild categories and [WildPType]'s instances for pointed
    types. Upstream's instance [hasbinarycoproducts] is named
    [hasbinarycoproducts_ptype].

    Contents:
    1. The wedge and its recursion principle
    2. Induction
    3. The wedge as a binary coproduct
    4. Projections out of the wedge

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Wedge (lines 1–201: Wedge,
    wedge_rec, wedge_ind and its variants, wedge_incl, wedge_up, the binary
    coproduct of pType, the projections); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 173 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Pushout Pointed.Core.
From Quince.Categories Require Import WildBinCoproducts
  WildPType.


Local Open Scope pointed_scope.

(** * 1. The wedge and its recursion principle *)

Definition Wedge@{i j k | i <= k, j <= k} (X : pType@{i}) (Y : pType@{j}) : pType@{k}
  := [Pushout@{Set i j k} (fun _ : Unit => point X) (fun _ => point Y), pushl (point X)].

Notation "X \/ Y" := (Wedge X Y) : pointed_scope.

Definition wglue {X Y : pType}
  : pushl (point X) = (pushr (point Y)) :> (X \/ Y) := pglue tt.

Definition wedge_inl {X Y : pType} : X ->* X \/ Y
  := Build_pMap pushl 1.

Definition wedge_inr {X Y : pType} : Y ->* X \/ Y
  := Build_pMap pushr wglue^.

Example wedge_inr_point (X Y : pType)
  : wedge_inr (X := X) (Y := Y) (point Y) = pushr (point Y)
  := idpath.

(** Wedge recursion into an unpointed type. *)
Definition wedge_rec' {X Y : pType} {Z : Type}
  (f : X -> Z) (g : Y -> Z) (w : f pt = g pt)
  : Wedge X Y -> Z
  := Pushout_rec Z f g (fun _ => w).

Definition wedge_rec {X Y : pType} {Z : pType} (f : X ->* Z) (g : Y ->* Z)
  : X \/ Y ->* Z
  := Build_pMap (wedge_rec' f g (point_eq f @ (point_eq g)^)) (point_eq f).

Example wedge_rec_inl {X Y Z : pType} (f : X ->* Z) (g : Y ->* Z) (x : X)
  : wedge_rec f g (wedge_inl x) = f x
  := idpath.

Definition wedge_rec_beta_wglue {X Y Z : pType} (f : X ->* Z) (g : Y ->* Z)
  : ap (wedge_rec f g) wglue = point_eq f @ (point_eq g)^
  := Pushout_rec_beta_pglue _ f g _ tt.

Definition wedge_rec_beta_inl {X Y : pType} {Z : pType} (f : X ->* Z) (g : Y ->* Z)
  : wedge_rec f g o* wedge_inl ==* f.
Proof.
  snapply Build_pHomotopy.
  1: reflexivity.
  cbn beta; symmetry.
  exact (concat_pp_V 1 (point_eq f)).
Defined. (* data: a map, a homotopy or a path, computed with *)

Definition wedge_rec_beta_inr {X Y : pType} {Z : pType} (f : X ->* Z) (g : Y ->* Z)
  : wedge_rec f g o* wedge_inr ==* g.
Proof.
  snapply Build_pHomotopy.
  1: reflexivity.
  cbn -[wedge_rec].
  rhs napply concat_pp_p.
  rhs napply (ap_V _ _ @@ 1).
  apply moveL_Vp.
  lhs napply concat_p1.
  napply wedge_rec_beta_wglue.
Defined. (* data: a map, a homotopy or a path, computed with *)

Definition wedge_pr1 {X Y : pType} : X \/ Y ->* X
  := wedge_rec pmap_idmap pconst.

Definition wedge_pr2 {X Y : pType} : X \/ Y ->* Y
  := wedge_rec pconst pmap_idmap.

Definition wedge_incl (X Y : pType) : X \/ Y ->* X * Y
  := pprod_corec _ wedge_pr1 wedge_pr2.

Example wedge_incl_inr (X Y : pType) (y : Y)
  : wedge_incl X Y (wedge_inr y) = (point X, y)
  := idpath.

Definition wedge_incl_beta_wglue {X Y : pType}
  : ap (@wedge_incl X Y) wglue = 1.
Proof.
  lhs_V napply eta_path_prod.
  napply (ap011 _ (x':=1) (y':=1)).
  - lhs_V napply (ap_compose (wedge_incl X Y) _ wglue).
    napply wedge_rec_beta_wglue.
  - lhs_V napply (ap_compose (wedge_incl X Y) _ wglue).
    napply wedge_rec_beta_wglue.
Defined. (* data: a map, a homotopy or a path, computed with *)

(** * 2. Induction *)

Definition wedge_ind {X Y : pType} (P : X \/ Y -> Type)
  (f : forall x, P (wedge_inl x)) (g : forall y, P (wedge_inr y))
  (w : wglue # f pt = g pt)
  : forall xy, P xy.
Proof.
  napply (Pushout_ind P f g).
  intros [].
  exact w.
Defined. (* data: a map, a homotopy or a path, computed with *)

Example wedge_ind_inl {X Y : pType} (P : X \/ Y -> Type)
  (f : forall x, P (wedge_inl x)) (g : forall y, P (wedge_inr y))
  (w : wglue # f pt = g pt) (x : X)
  : wedge_ind P f g w (wedge_inl x) = f x
  := idpath.

Definition wedge_ind_beta_wglue {X Y : pType} (P : X \/ Y -> Type)
  (f : forall x, P (wedge_inl x)) (g : forall y, P (wedge_inr y))
  (w : wglue # f pt = g pt)
  : apD (wedge_ind P f g w) wglue = w
  := Pushout_ind_beta_pglue P _ _ _ _.

Definition wedge_ind_FlFr {X Y Z : pType} {f g : X \/ Y -> Z}
  (l : f o wedge_inl == g o wedge_inl)
  (r : f o wedge_inr == g o wedge_inr)
  (w : ap f wglue @ r pt = l pt @ ap g wglue)
  : f == g.
Proof.
  napply (wedge_ind _ l r).
  transport_paths FlFr.
  exact w.
Defined. (* data: a map, a homotopy or a path, computed with *)

Definition wedge_ind_FFl {X Y Z W : pType} (f : X \/ Y -> Z) (g : Z -> W)
  {y : W}
  (l : forall x, g (f (wedge_inl x)) = y)
  (r : forall x, g (f (wedge_inr x)) = y)
  (w : l pt = ap g (ap f wglue) @ r pt)
  : forall x, g (f x) = y.
Proof.
  napply (wedge_ind _ l r); simpl.
  transport_paths FFl.
  exact w.
Defined. (* data: a map, a homotopy or a path, computed with *)

Definition wedge_ind_FFlr {X Y Z : pType} (f : X \/ Y -> Z) (g : Z -> X \/ Y)
  (l : g o f o wedge_inl == wedge_inl)
  (r : g o f o wedge_inr == wedge_inr)
  (w : ap g (ap f wglue) @ r pt = l pt @ wglue)
  : g o f == idmap.
Proof.
  napply (wedge_ind _ l r); simpl.
  transport_paths FFlr.
  exact w.
Defined. (* data: a map, a homotopy or a path, computed with *)

(** * 3. The wedge as a binary coproduct *)

(** 1-universal property of wedge. *)
Lemma wedge_up X Y Z (f g : X \/ Y ->* Z)
  (p : f o* wedge_inl ==* g o* wedge_inl)
  (q : f o* wedge_inr ==* g o* wedge_inr)
  : f ==* g.
Proof.
  snapply Build_pHomotopy.
  - napply (wedge_ind_FlFr p q).
    lhs napply (1 @@ dpoint_eq q).
    rhs napply (dpoint_eq p @@ 1).
    clear p q; simpl.
    rhs napply (((concat_1p _) @@ ap inverse (concat_1p _)) @@ 1).
    lhs napply concat_p_pp.
    apply moveR_pV.
    lhs napply (1 @@ (ap_V _ _ @@ 1)).
    lhs napply concat_p_Vp.
    rhs napply concat_p_pp.
    rhs napply ((1 @@ ap_V _ _) @@ 1).
    rhs napply (concat_pp_V _ _ @@ 1).
    by apply moveL_pM.
  - simpl.
    lhs exact (dpoint_eq p); simpl.
    exact (concat_1p _ @@ ap inverse (concat_1p _)).
Defined. (* data: a map, a homotopy or a path, computed with *)

Global Instance hasbinarycoproducts_ptype : HasBinaryCoproducts pType.
Proof.
  intros X Y.
  snapply Build_BinaryCoproduct.
  - exact (X \/ Y).
  - exact wedge_inl.
  - exact wedge_inr.
  - exact (@wedge_rec X Y).
  - exact (@wedge_rec_beta_inl X Y).
  - exact (@wedge_rec_beta_inr X Y).
  - exact (wedge_up X Y).
Defined. (* data: a map, a homotopy or a path, computed with *)

Example cat_bincoprod_rec_ptype {X Y Z : pType} (f : X ->* Z) (g : Y ->* Z)
  : cat_bincoprod_rec (A := pType) (x := X) (y := Y) f g = wedge_rec f g
  := idpath.

(** * 4. Projections out of the wedge *)

Lemma wedge_pr1_inl {X Y} : wedge_pr1 o* (@wedge_inl X Y) ==* pmap_idmap.
Proof.
  reflexivity.
Defined. (* data: a map, a homotopy or a path, computed with *)

Lemma wedge_pr1_inr {X Y} : wedge_pr1 o* (@wedge_inr X Y) ==* pconst.
Proof.
  snapply Build_pHomotopy.
  1: reflexivity.
  symmetry; simpl.
  do 2 lhs napply concat_p1.
  lhs napply (ap_V _ wglue).
  exact (inverse2 (wedge_rec_beta_wglue pmap_idmap pconst)).
Defined. (* data: a map, a homotopy or a path, computed with *)

Lemma wedge_pr2_inl {X Y} : wedge_pr2 o* (@wedge_inl X Y) ==* pconst.
Proof.
  reflexivity.
Defined. (* data: a map, a homotopy or a path, computed with *)

Lemma wedge_pr2_inr {X Y} : wedge_pr2 o* (@wedge_inr X Y) ==* pmap_idmap.
Proof.
  snapply Build_pHomotopy.
  1: reflexivity.
  symmetry; simpl.
  do 2 lhs napply concat_p1.
  lhs napply (ap_V _ wglue).
  exact (inverse2 (wedge_rec_beta_wglue pconst pmap_idmap)).
Defined. (* data: a map, a homotopy or a path, computed with *)
