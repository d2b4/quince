(** Functoriality and connectivity of cofibers. A commuting square from
    [f : X -> Y] to [f' : X' -> Y'] induces a map of cofibers
    ([functor_cofiber]), homotopies of squares give homotopies of the
    induced maps ([functor_cofiber_homotopy]), and the action preserves
    identities and composites ([functor_cofiber_idmap],
    [functor_cofiber_compose]). The cofiber of an [n]-connected map is
    [n.+1]-connected ([isconnected_cofiber]). A point in the fibre of
    [f] over [y] gives a path from [cofib f y] to the apex
    ([fiber_to_path_cofiber]); by Blakers–Massey this comparison is
    [(m +2+ n).-1]-connected when [X] is [m.+1]-connected and [f] is
    [n]-connected ([isconnected_fiber_to_cofiber]), and for a
    1-connected [X] an [n.+1]-connected cofiber makes [f] [n]-connected
    ([isconnmap_isconnected_cofiber]).

    Re-proved from Coq-HoTT (commit fd312335), module Homotopy.Cofiber,
    lines 61–162; the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md); its definition
    and eliminators, lines 1–60, are SyntheticHomotopy/Cofiber's, and
    [blakers_massey_po'] is SyntheticHomotopy/BlakersMassey's.

    Contents:
    1. Functoriality
    2. Connectivity of cofibers
    3. Comparison of fibres and cofibres

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Cofiber (lines 61–162:
    functor_cofiber, functor_cofiber_homotopy, functor_cofiber_idmap,
    functor_cofiber_compose, isconnected_cofiber, fiber_to_path_cofiber,
    isconnected_fiber_to_cofiber, isconnmap_isconnected_cofiber); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 90 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber Colimits.Pushout Limits.Pullback.
From HoTT Require Import Truncations.Core Truncations.Connectedness.
From Quince.SyntheticHomotopy Require Import Cofiber BlakersMassey.

(** * 1. Functoriality *)

(** A commuting square from [f] to [f'] induces a map of cofibers. *)
Definition functor_cofiber {X Y X' Y' : Type} {f : X -> Y} {f' : X' -> Y'}
  (g : X -> X') (h : Y -> Y') (p : h o f == f' o g)
  : Cofiber f -> Cofiber f'
  := functor_pushout g h idmap p (fun _ => idpath).

Example functor_cofiber_cofib {X Y X' Y' : Type} {f : X -> Y} {f' : X' -> Y'}
  (g : X -> X') (h : Y -> Y') (p : h o f == f' o g) (y : Y)
  : functor_cofiber g h p (cofib f y) = cofib f' (h y)
  := idpath.

Example functor_cofiber_apex {X Y X' Y' : Type} {f : X -> Y} {f' : X' -> Y'}
  (g : X -> X') (h : Y -> Y') (p : h o f == f' o g)
  : functor_cofiber g h p (cf_apex f) = cf_apex f'
  := idpath.

(** Homotopic squares induce homotopic maps. *)
Definition functor_cofiber_homotopy {X Y X' Y' : Type} {f : X -> Y} {f' : X' -> Y'}
  {g g' : X -> X'} {h h' : Y -> Y'} {p : h o f == f' o g} {p' : h' o f == f' o g'}
  (u : g == g') (v : h == h')
  (r : forall x, p x @ ap f' (u x) = v (f x) @ p' x)
  : functor_cofiber g h p == functor_cofiber g' h' p'.
Proof.
  snapply (functor_pushout_homotopic u v (fun _ => 1) r).
  intro x; exact (concat_1p _ @ ap_const _ _).
Qed.

(** The identity homotopies of a square give a self-homotopy of its map
    (the kernel's [functor_coeq_homotopy] being opaque, nothing computes
    further). *)
Example functor_cofiber_homotopy_refl {X Y X' Y' : Type} {f : X -> Y} {f' : X' -> Y'}
  (g : X -> X') (h : Y -> Y') (p : h o f == f' o g)
  : functor_cofiber g h p == functor_cofiber g h p
  := functor_cofiber_homotopy (fun _ => 1) (fun _ => 1)
       (fun x => concat_p1 (p x) @ (concat_1p (p x))^).

(** The identity square induces the identity. *)
Definition functor_cofiber_idmap {X Y : Type} (f : X -> Y)
  : functor_cofiber (f:=f) idmap idmap (fun _ => 1) == idmap
  := functor_pushout_idmap.

Example functor_cofiber_idmap_cofib {X Y : Type} (f : X -> Y) (y : Y)
  : functor_cofiber_idmap f (cofib f y) = idpath
  := idpath.

(** Pasting squares along parallel edges induces the composite. *)
Definition functor_cofiber_compose {X Y X' Y' X'' Y'' : Type}
  {f : X -> Y} {f' : X' -> Y'} {f'' : X'' -> Y''}
  {g : X -> X'} {g' : X' -> X''} {h : Y -> Y'} {h' : Y' -> Y''}
  (p : h o f == f' o g) (p' : h' o f' == f'' o g')
  : functor_cofiber (g' o g) (h' o h) (fun x => ap h' (p x) @ p' (g x))
    == functor_cofiber g' h' p' o functor_cofiber g h p
  := functor_pushout_compose g h idmap g' h' idmap p (fun _ => 1) p' (fun _ => 1).

(** * 2. Connectivity of cofibers *)

(** The cofiber of an [n]-connected map is [n.+1]-connected. *)
Definition isconnected_cofiber (n : trunc_index) {X Y : Type} (f : X -> Y)
  {fc : IsConnMap n f}
  : IsConnected n.+1 (Cofiber f).
Proof.
  apply isconnected_from_elim.
  intros C H' g.
  exists (g (cf_apex _)).
  snapply cofiber_ind; cbn beta.
  - rapply (conn_map_elim n f).
    intros x.
    exact (ap g (cfglue f x)).
  - exists idpath.
    intros x.
    transport_paths Fl.
    rhs napply concat_p1.
    napply conn_map_comp.
Qed.

(** * 3. Comparison of fibres and cofibres *)

(** A point of the fibre of [f] over [y] gives a path from [cofib f y]
    to the apex. *)
Definition fiber_to_path_cofiber {X Y : Type} (f : X -> Y) (y : Y)
  : hfiber f y -> cofib f y = cf_apex f.
Proof.
  intros [x p].
  lhs_V napply (ap (cofib f) p).
  apply cfglue.
Defined. (* computes: [fiber_to_path_cofiber_idpath] *)

Example fiber_to_path_cofiber_idpath {X Y : Type} (f : X -> Y) (x : X)
  : fiber_to_path_cofiber f (f x) (x; idpath) = 1 @ cfglue f x
  := idpath.

(** By Blakers–Massey the comparison is highly connected, for a merely
    inhabited [X]. *)
Definition isconnected_fiber_to_cofiber `{Univalence}
  (n m : trunc_index) {X Y : Type} {ac : IsConnected m.+1 X}
  (f : X -> Y) {fc : IsConnMap n f} (y : Y)
  : IsConnMap (m +2+ n).-1 (fiber_to_path_cofiber f y).
Proof.
  (* It is enough to check the map on total spaces. *)
  revert y; snapply conn_map_fiber.
  (* Precompose with [X <~> { y : Y & hfiber f y }]. *)
  rapply (cancelR_conn_map _ (equiv_fibration_replacement _)).
  (* The total space of the codomain is the fibre of [cofib f], the
     pullback of the cospan of the cofiber's pushout square. *)
  snapply (cancelL_equiv_conn_map _ _ (equiv_pullback_unit_hfiber _ _)^-1%equiv).
  (* The composite is [blakers_massey_po']'s map up to a [1 @ _]. *)
  snapply conn_map_homotopic.
  3: rapply blakers_massey_po'.
  intros x.
  apply (ap (fun z => (f x; tt; z))).
  unfold fiber_to_path_cofiber; simpl.
  symmetry; apply concat_1p.
Qed.

(** A converse to [isconnected_cofiber] for a 1-connected [X]. *)
Definition isconnmap_isconnected_cofiber `{Univalence}
  (n : trunc_index) {X Y : Type} `{IsConnected 1%trunc X}
  (f : X -> Y) `{IsConnected n.+1 (Cofiber f)}
  : IsConnMap n f.
Proof.
  simple_induction n n IHn.
  - exact _.
  - intros conn_cof y.
    rapply (isconnected_conn_map_isconnected (n.+1) (fiber_to_path_cofiber f y)).
    rapply (isconnected_fiber_to_cofiber n 0).
Qed.
