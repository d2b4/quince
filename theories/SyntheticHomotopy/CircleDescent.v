(** Descent for the circle. Descent data for the circle is a type [X]
    with an automorphism [e : X <~> X]. By univalence and the universal
    property of the circle, a type family over the circle is the same as
    descent data: the family of [(X, e)] has fibre [X] over [base], and
    transport along [loop] in it is [e] ([transport_circle_family_loop]);
    the descent data of a family [P] is [(P base, transport P loop)];
    and the two are inverse ([equiv_circle_family],
    [path_circle_family_descent_data], [path_circle_descent_data_family]).
    So each [(X, e)] is the descent data of exactly one family
    ([contr_circle_family_for_descent_data]). Paths of descent data are
    the equivalences of their types that commute with the automorphisms
    ([equiv_path_circle_descent_data]).

    Adapted from agda-unimath (commit 75518656), module
    synthetic-homotopy-theory.descent-circle ([descent-data-circle],
    [descent-data-family-circle], [family-for-descent-data-circle],
    [equiv-descent-data-circle], [is-equiv-equiv-eq-descent-data-circle],
    [unique-family-property-circle]); Fredrik Bakke, Egbert Rijke,
    Vojtěch Štěpančík and the agda-unimath contributors. Upstream states
    descent for any type with a free loop satisfying the universal
    property of the circle; here it is stated for the kernel's
    [Circle], whose universal property is the kernel's
    [equiv_Circle_rec]. Upstream's uniqueness
    ([unique-family-property-circle]) pairs a family with an
    equivalence of descent data; [contr_circle_family_for_descent_data]
    pairs it with a path, which [equiv_path_circle_descent_data] turns
    into such an equivalence.

    Contents:
    1. Descent data and the family of descent data
    2. Families over the circle are descent data
    3. Paths of descent data

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module synthetic-homotopy-theory.descent-circle
    (`descent-data-circle`, `descent-data-family-circle`,
    `family-for-descent-data-circle`, `equiv-descent-data-circle`,
    `is-equiv-equiv-eq-descent-data-circle`, `unique-family-property-circle`);
    commit 75518656f287c203b41cb7f71df46e02b987a084; 412 upstream lines;
    reproved.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Spaces.Circle Spaces.Int.

(** * 1. Descent data and the family of descent data *)

(** A type with an automorphism. *)
Definition CircleDescentData := {X : Type & X <~> X}.

Example circle_descent_data_int : CircleDescentData
  := (Int; Build_Equiv _ _ int_succ _).

Section Descent.

  Context `{Univalence}.

  (** The family over the circle whose fibre over [base] is [X], glued
      along [loop] by [e]. *)
  Definition circle_family (D : CircleDescentData) : Circle -> Type
    := Circle_rec Type D.1 (path_universe D.2).

  Example circle_family_base (D : CircleDescentData)
    : circle_family D base = D.1
    := idpath.

  (** The kernel's code family of the circle is the family of
      [(Int, int_succ)]. *)
  Example circle_family_int : circle_family circle_descent_data_int = Circle_code
    := idpath.

  Definition transport_circle_family_loop (D : CircleDescentData) (x : D.1)
    : transport (circle_family D) loop x = D.2 x.
  Proof.
    refine (transport_compose idmap (circle_family D) loop x @ _).
    refine (ap (fun q => transport idmap q x) (Circle_rec_beta_loop _ _ _) @ _).
    apply transport_path_universe.
  Qed.

  (** The descent data of a family: its fibre over [base], with
      transport along [loop]. *)
  Definition circle_descent_data (P : Circle -> Type) : CircleDescentData
    := (P base; equiv_transport P loop).

  Example circle_descent_data_const (X : Type)
    : (circle_descent_data (fun _ => X)).1 = X
    := idpath.

  (** * 2. Families over the circle are descent data *)

  (** The universal property of the circle at the universe, with
      univalence on the loop. *)
  Definition equiv_circle_family : CircleDescentData <~> (Circle -> Type)
    := equiv_Circle_rec Type oE equiv_functor_sigma_id (fun X => equiv_path_universe X X).

  Example equiv_circle_family_apply (D : CircleDescentData)
    : equiv_circle_family D = circle_family D
    := idpath.

  Example equiv_circle_family_inverse (P : Circle -> Type)
    : equiv_circle_family^-1 P = (P base; equiv_path _ _ (ap P loop))
    := idpath.

  Definition path_circle_descent_data_inv (P : Circle -> Type)
    : circle_descent_data P = equiv_circle_family^-1 P.
  Proof.
    apply (path_sigma' _ idpath).
    apply path_equiv, path_forall; intro x.
    exact (transport_idmap_ap P loop x).
  Qed.

  Definition path_circle_family_descent_data (P : Circle -> Type)
    : circle_family (circle_descent_data P) = P
    := ap equiv_circle_family (path_circle_descent_data_inv P)
       @ eisretr equiv_circle_family P.

  Definition path_circle_descent_data_family (D : CircleDescentData)
    : circle_descent_data (circle_family D) = D.
  Proof.
    apply (path_sigma' _ idpath).
    apply path_equiv, path_forall; intro x.
    exact (transport_circle_family_loop D x).
  Qed.

  Instance isequiv_circle_descent_data : IsEquiv circle_descent_data
    := isequiv_adjointify circle_descent_data circle_family
         path_circle_descent_data_family path_circle_family_descent_data.

  (** Each descent data is the descent data of exactly one family. *)
  Definition contr_circle_family_for_descent_data (D : CircleDescentData)
    : Contr (hfiber circle_descent_data D)
    := _.

  (** * 3. Paths of descent data *)

  (** An equivalence of the types commuting with the automorphisms. *)
  Definition CircleDescentEquiv (D E : CircleDescentData)
    := {f : D.1 <~> E.1 & f o D.2 == E.2 o f}.

  Example circle_descent_equiv_id (D : CircleDescentData) : CircleDescentEquiv D D
    := (equiv_idmap; fun _ => idpath).

  Definition equiv_transport_aut {X Y : Type} (p : X = Y) (e : X <~> X) (e' : Y <~> Y)
    : (transport (fun Z => Z <~> Z) p e = e')
      <~> (equiv_path X Y p o e == e' o equiv_path X Y p).
  Proof.
    destruct p; cbn.
    exact (equiv_apD10 _ _ _ oE (equiv_path_equiv e e')^-1).
  Defined. (* computes: [equiv_path_circle_descent_data_idpath] reduces through it *)

  Definition equiv_path_circle_descent_data (D E : CircleDescentData)
    : (D = E) <~> CircleDescentEquiv D E.
  Proof.
    refine (_ oE (equiv_path_sigma _ D E)^-1).
    exact (equiv_functor_sigma' (equiv_equiv_path D.1 E.1)
             (fun p => equiv_transport_aut p D.2 E.2)).
  Defined. (* computes: [equiv_path_circle_descent_data_idpath] reduces through it *)

  Example equiv_path_circle_descent_data_idpath (D : CircleDescentData) (x : D.1)
    : ((equiv_path_circle_descent_data D D idpath).1 x = x)
      * ((equiv_path_circle_descent_data D D idpath).2 x = idpath)
    := (idpath, idpath).

End Descent.
