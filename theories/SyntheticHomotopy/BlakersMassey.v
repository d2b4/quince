(** The classical Blakers–Massey theorem and the Freudenthal
    suspension theorem. For a family [Q : X -> Y -> Type] whose total
    spaces over each [x] are [m+1]-connected and over each [y]
    [n+1]-connected, the glue maps of its span pushout are
    [n +2+ m]-connected; for a pushout of an [m+1]-connected map and an
    [n]-connected map, the gap map into the pullback of the pushout
    square is [(n +2+ m) - 1]-connected; and for an [n+1]-connected type
    [X], [merid : X -> North = South] is [n +2+ n]-connected.

    Re-proved from Coq-HoTT (commit fd312335), module
    Homotopy.BlakersMassey, lines 525–end; the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), loaded by the kernel and not importable;
    its generalized theorem is SyntheticHomotopy/BlakersMasseyGBM. The
    join's connectivity [isconnected_join] is SyntheticHomotopy/
    JoinTrunc's.

    Contents:
    1. The classical Blakers–Massey theorem
    2. Pushouts of connected maps
    3. The Freudenthal suspension theorem
    4. Examples

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.BlakersMassey (lines 525–end:
    blakers_massey_connected_paths, blakers_massey, blakers_massey',
    blakers_massey_total_map, blakers_massey_po, blakers_massey_po',
    freudenthal); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 101
    upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber.
From HoTT Require Import Colimits.Pushout Colimits.SpanPushout Limits.Pullback.

From HoTT Require Import Truncations.Core Truncations.Connectedness.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.
From Quince.SyntheticHomotopy Require Import JoinTrunc BlakersMasseyGBM.

(** * 1. The classical Blakers–Massey theorem *)

(** We first state a version that gracefully extends to the bottom by assuming that path types in [{ x : X & Q x y }] are connected rather than the types themselves. *)
Definition blakers_massey_connected_paths `{Univalence}
  (m n : trunc_index) {X Y : Type} (Q : X -> Y -> Type)
  `{forall x, IsConnected m.+1 { y : Y & Q x y }}
  `{forall y x1 qx1y x2 qx2y, IsConnected n ((x1; qx1y) = (x2; qx2y) :> { x : X & Q x y })}
  (x : X) (y : Y)
  : IsConnMap (n +2+ m) (@spglue X Y Q x y)
  := contr_code_inhab Q (n +2+ m) _ x (merely_isconnected m _) (spushr Q y).
  (* Typeclass search finds [isconnected_join]. *)

(** Here is the classical statement where we instead assume that the types are connected.  [m] and [n] here match the usage in the previous result. *)
Global Instance blakers_massey `{Univalence}
  (m n : trunc_index) {X Y : Type} (Q : X -> Y -> Type)
  `{forall x, IsConnected m.+1 { y : Y & Q x y }}
  `{forall y, IsConnected n.+1 { x : X & Q x y }}
  (x : X) (y : Y)
  : IsConnMap (n +2+ m) (@spglue X Y Q x y)
  := blakers_massey_connected_paths m n Q x y.

(** We can in fact reduce [m] by one in both the statement and the conclusion.  When [m] is [-2], this is one step weaker than what [blakers_massey_connected_paths] gives, but it is convenient to have this uniform statement.  We'll use this convention for the later results as well. *)
Global Instance blakers_massey' `{Univalence}
  (m n : trunc_index) {X Y : Type} (Q : X -> Y -> Type)
  `{forall x, IsConnected m.+1 { y : Y & Q x y }}
  `{forall y, IsConnected n { x : X & Q x y }}
  (x : X) (y : Y)
  : IsConnMap (n +2+ m).-1 (@spglue X Y Q x y).
Proof.
  destruct n.
  - apply isconnmap_pred'.
    rapply blakers_massey_connected_paths.
  - rapply blakers_massey_connected_paths.
Qed.

(** * 2. Pushouts of connected maps *)

(** A sigma functor is connected if its fibers are, so we have the following. *)
Definition blakers_massey_total_map `{Univalence} (m n : trunc_index)
  {X Y : Type} (Q : X -> Y -> Type)
  `{forall x, IsConnected m.+1 { y : Y & Q x y } }
  `{forall y, IsConnected n { x : X & Q x y } }
  : IsConnMap (Tr (n +2+ m).-1) (spushout_sjoin_map Q)
  := _.

Definition blakers_massey_po `{Univalence} (m n : trunc_index)
  {X Y Z : Type} (f : X -> Y) (g : X -> Z)
  `{H1 : !IsConnMap m.+1 f} `{H2 : !IsConnMap n g}
  : IsConnMap (n +2+ m).-1 (pullback_corec (pglue (f:=f) (g:=g))).
Proof.
  (** We postcompose our map with an equivalence from the pullback of the pushout of [f] and [g] to the pullback of an equivalent [SPushout] over a family [Q]. *)
  pose (Q := fun y z => {x : X & f x = y /\ g x = z}).
  snapply cancelL_equiv_conn_map.
  1: exact (Pullback (spushl Q) (spushr Q)).
  1: by snapply (equiv_pullback (equiv_pushout_spushout _ _)).
  (** Next we precompose with the equivalence from the total space of [Q] to [X]. *)
  rapply (cancelR_conn_map _ (equiv_double_fibration_replacement f g)^-1%equiv).
  (** Next we prove that this composition is homotopic to [spushout_sjoin_map Q]. *)
  snapply (conn_map_homotopic _ (spushout_sjoin_map Q)).
  { intros [y [z [x [[] []]]]].
    snapply (path_sigma' _ 1 (path_sigma' _ 1 _)); simpl; symmetry.
    lhs napply concat_1p.
    lhs napply concat_p1.
    lhs napply functor_coeq_beta_cglue.
    lhs napply concat_p1.
    napply concat_1p. }
  rapply blakers_massey_total_map.
  (** What's left is to check that the partial total spaces of [Q] are connected, which we get since [f] and [g] are connected maps. We just have to strip off the irrelevant parts of [Q] to get the hfiber in each case. *)
  - intros y.
    nrefine (isconnected_equiv' _ _ _ (H1 y)).
    make_equiv_contr_basedpaths.
  - intros z.
    nrefine (isconnected_equiv' _ _ _ (H2 z)).
    make_equiv_contr_basedpaths.
Qed.

(** A version that requires [g] to be surjective instead of [f]. *)
Definition blakers_massey_po' `{Univalence} (m n : trunc_index)
  {X Y Z : Type} (f : X -> Y) (g : X -> Z)
  `{H1 : !IsConnMap m f} `{H2 : !IsConnMap n.+1 g}
  : IsConnMap (n +2+ m).-1 (pullback_corec (pglue (f:=f) (g:=g))).
Proof.
  rewrite trunc_index_add_comm.
  (* We will postcompose with an equivalence to the symmetrical pullback. *)
  snapply cancelL_equiv_conn_map.
  (* And we'll show that the composite is homotopic to the symmetrical [pullback_corec] map, which we already know is connected. *)
  3: rapply (conn_map_homotopic _ _ _ _ (blakers_massey_po n m g f)).
  - (* We give the equivalence between the pullbacks. *)
    refine (_ oE equiv_pullback_symm _ _).
    snapply (equiv_pullback pushout_sym equiv_idmap equiv_idmap (fun _ => 1) (fun _ => 1)).
  - (* We show that the composite is homotopic to the symmetrical [pullback_corec] map. *)
    intro x; cbn; unfold pullback_corec, functor_sigma; cbn.
    apply (ap (fun w => (g x; f x; w))).
    symmetry; lhs napply concat_1p; lhs napply concat_p1.
    lhs napply (ap_V pushout_sym_map (pglue x)).
    rhs_V napply inv_V.
    apply inverse2.
    napply Pushout_rec_beta_pglue.
Qed.

(** * 3. The Freudenthal suspension theorem *)

(** The Freudenthal suspension theorem is a fairly trivial corollary of the Blakers-Massey theorem.  It says that [merid : X -> North = South] is highly connected. *)
Global Instance freudenthal `{Univalence} (n : trunc_index)
           (X : Type@{u}) `{IsConnected n.+1 X}
  : IsConnMap (n +2+ n) (@merid X).
Proof.
  (* If we post-compose [merid : X -> North = South] with an equivalence [North = South <~> P], where [P] is the pullback of the inclusions [Unit -> Susp X] hitting [North] and [South], we get the canonical comparison map [X -> P] whose connectivity follows from the Blakers-Massey theorem. *)
  rapply (cancelL_equiv_conn_map _ _ (equiv_pullback_unit_unit_paths _ _)^-1%equiv).
  rapply (blakers_massey_po n n.+1).
Qed.

(** * 4. Examples *)

(** The suspension of a contractible type: [merid] is [n +2+ n]-connected
    for every [n], here at [n = 0]. *)
Example freudenthal_unit `{Univalence}
  : IsConnMap (0 +2+ 0) (@merid Unit)
  := _.

(** The glue maps of the span pushout of the constant family [Unit] over
    [Unit] and [Unit], whose total spaces are contractible. *)
Example blakers_massey_unit `{Univalence} (x y : Unit)
  : IsConnMap (0 +2+ 0) (@spglue Unit Unit (fun _ _ => Unit) x y)
  := _.
