(** Galois connections between partial orders: [is_galois_connection l
    u] says l x ≤ y iff x ≤ u y for every x and y; both maps are
    monotone, x ≤ u (l x) and l (u y) ≤ y, the two triple identities
    l u l = l and u l u = u, each adjoint determines the other, identity
    and composition, the flipped connection for the opposite orders,
    and the bundled record [GaloisConnection].

    Original. Statement list from Mathlib Order.GaloisConnection.Basic
    (monotone_l, monotone_u, le_u_l, l_u_le, l_u_l_eq_l, u_l_u_eq_u,
    u_unique, l_unique, id, compose, dual), nothing copied; the
    predicates are over Hierarchy/Orders' [IsPartialOrder].

    Contents:
    1. The definition, a proposition under Funext
    2. Monotonicity, the unit and counit, the triple identities,
       uniqueness
    3. Identity, composition, the opposite order
    4. The record; an example

    Layer: OrderTheory.
    Dependencies: Hierarchy Operations, Notations, Orders, HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders.
Local Open Scope hierarchy_scope.

(** * 1. The definition *)

Definition is_galois_connection {X Y : Type} `{Le X} `{Le Y} (l : X -> Y) (u : Y -> X) : Type
  := forall (x : X) (y : Y), (l x ≤ y) <-> (x ≤ u y).

Global Instance ishprop_is_galois_connection `{Funext} {X Y : Type} `{Le X} `{Le Y}
  `{!IsPartialOrder X} `{!IsPartialOrder Y} (l : X -> Y) (u : Y -> X)
  : IsHProp (is_galois_connection l u).
Proof. unfold is_galois_connection; exact _. Qed.

(** * 2. Consequences *)

Section Laws.

  Context {X Y : Type} `{Le X} `{Le Y} `{!IsPartialOrder X} `{!IsPartialOrder Y}
    (l : X -> Y) (u : Y -> X) (gc : is_galois_connection l u).

  Definition gc_le_u_l (x : X) : x ≤ u (l x) := fst (gc x (l x)) (reflexivity (l x)).

  Definition gc_l_u_le (y : Y) : l (u y) ≤ y := snd (gc (u y) y) (reflexivity (u y)).

  Lemma gc_monotone_l (x x' : X) (p : x ≤ x') : l x ≤ l x'.
  Proof. exact (snd (gc x (l x')) (transitivity p (gc_le_u_l x'))). Qed.

  Lemma gc_monotone_u (y y' : Y) (p : y ≤ y') : u y ≤ u y'.
  Proof. exact (fst (gc (u y) y') (transitivity (gc_l_u_le y) p)). Qed.

  Lemma gc_l_u_l (x : X) : l (u (l x)) = l x.
  Proof.
    exact (antisymmetry le _ _ (gc_l_u_le (l x)) (gc_monotone_l _ _ (gc_le_u_l x))).
  Qed.

  Lemma gc_u_l_u (y : Y) : u (l (u y)) = u y.
  Proof.
    exact (antisymmetry le _ _ (gc_monotone_u _ _ (gc_l_u_le y)) (gc_le_u_l (u y))).
  Qed.

  (** Each adjoint determines the other. *)
  Lemma gc_upper_unique (u' : Y -> X) (gc' : is_galois_connection l u') (y : Y) : u y = u' y.
  Proof.
    apply (antisymmetry le).
    - exact (fst (gc' (u y) y) (gc_l_u_le y)).
    - exact (fst (gc (u' y) y) (snd (gc' (u' y) y) (reflexivity (u' y)))).
  Qed.

  Lemma gc_lower_unique (l' : X -> Y) (gc' : is_galois_connection l' u) (x : X) : l x = l' x.
  Proof.
    apply (antisymmetry le).
    - exact (snd (gc x (l' x)) (fst (gc' x (l' x)) (reflexivity (l' x)))).
    - exact (snd (gc' x (l x)) (gc_le_u_l x)).
  Qed.

End Laws.

(** * 3. Identity, composition, the opposite order *)

Definition is_galois_connection_id {X : Type} `{Le X} : is_galois_connection idmap idmap
  := fun x y => (idmap, idmap).

Lemma is_galois_connection_compose {X Y Z : Type} `{Le X} `{Le Y} `{Le Z}
  (l : X -> Y) (u : Y -> X) (l' : Y -> Z) (u' : Z -> Y)
  (gc : is_galois_connection l u) (gc' : is_galois_connection l' u')
  : is_galois_connection (l' o l) (u o u').
Proof.
  intros x z. split.
  - intro p. exact (fst (gc x (u' z)) (fst (gc' (l x) z) p)).
  - intro p. exact (snd (gc' (l x) z) (snd (gc x (u' z)) p)).
Qed.

(** The opposite order, as a definition rather than an instance. *)
Definition le_flip {A : Type} (R : Le A) : Le A := fun x y => R y x.

Definition ispartialorder_le_flip {A : Type} {LeA : Le A} `{!IsPartialOrder A}
  : @IsPartialOrder A (le_flip le).
Proof.
  constructor.
  - constructor.
    + intros x y. exact (@preorder_mere A LeA _ y x).
    + intro x. exact (@reflexivity A LeA _ x).
    + intros x y z p q. exact (@transitivity A LeA _ z y x q p).
  - intros x y p q. exact (@antisymmetry A LeA _ x y q p).
Defined.

(** An adjunction read backwards is an adjunction between the opposite
    orders. *)
Definition is_galois_connection_flip {X Y : Type} `{Le X} `{Le Y}
  (l : X -> Y) (u : Y -> X) (gc : is_galois_connection l u)
  : @is_galois_connection Y X (le_flip le) (le_flip le) u l
  := fun y x => (snd (gc x y), fst (gc x y)).

(** * 4. The record *)

Record GaloisConnection (X Y : Type) `{Le X} `{Le Y} := Build_GaloisConnection {
  gc_lower : X -> Y ;
  gc_upper : Y -> X ;
  gc_adjoint : is_galois_connection gc_lower gc_upper }.

Arguments gc_lower {X Y _ _} _ _.
Arguments gc_upper {X Y _ _} _ _.
Arguments gc_adjoint {X Y _ _} _.

Definition galois_connection_id (X : Type) `{Le X} : GaloisConnection X X
  := {| gc_lower := idmap ; gc_upper := idmap ; gc_adjoint := is_galois_connection_id |}.

Section Example.

  #[local] Instance le_unit_example : Le Unit := fun _ _ => Unit.
  #[local] Instance le_bool_example : Le Bool := fun a b => implb a b = true.

  (** The bottom element is left adjoint to the map to the point. *)
  Example is_galois_connection_bot
    : is_galois_connection (fun _ : Unit => false) (fun _ : Bool => tt)
    := fun _ _ => (fun _ => tt, fun _ => idpath).

  Example galois_connection_bot : GaloisConnection Unit Bool
    := {| gc_lower := fun _ => false ; gc_upper := fun _ => tt ;
          gc_adjoint := is_galois_connection_bot |}.

  Example gc_bot_lower : gc_lower galois_connection_bot tt = false := idpath.

End Example.
