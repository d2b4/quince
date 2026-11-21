(** The groupoid laws of equivalences of types, up to function
    extensionality: the identity is a unit for composition of
    equivalences, composition is associative, an equivalence composed
    with its inverse is the identity, the inverse of a composite is the
    composite of the inverses, inversion is an involution, and the
    moving lemmas of the kernel's [PathGroupoids], for paths of
    equivalences.

    Categories/WildEquiv has such laws up to 2-cells, for equivalences
    in a wild category; these are paths of the universe's [Equiv], by
    [path_equiv].

    Adapted from Coq-HoTT (commit fd312335), module EquivGroupoids
    (lines 1–222); the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.EquivGroupoids; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 222 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.Overture Basics.Equivalences Types.Equiv.

Local Open Scope equiv_scope.

(** See PathGroupoids.v for the naming conventions *)

Section AssumeFunext.
  Context `{Funext}.
  (** ** The 1-dimensional groupoid structure. *)

  (** The identity equivalence is a right unit. *)
  Lemma ecompose_e1 {A B} (e : A <~> B) : e oE 1 = e.
  Proof.
    apply path_equiv; reflexivity.
  Qed.

  (** The identity is a left unit. *)
  Lemma ecompose_1e {A B} (e : A <~> B) : 1 oE e = e.
  Proof.
    apply path_equiv; reflexivity.
  Qed.

  (** Composition is associative. *)
  Definition ecompose_e_ee {A B C D} (e : A <~> B) (f : B <~> C) (g : C <~> D)
  : g oE (f oE e) = (g oE f) oE e.
  Proof.
    apply path_equiv; reflexivity.
  Qed.

  Definition ecompose_ee_e {A B C D} (e : A <~> B) (f : B <~> C) (g : C <~> D)
  : (g oE f) oE e = g oE (f oE e).
  Proof.
    apply path_equiv; reflexivity.
  Qed.

  (** The left inverse law. *)
  Lemma ecompose_eV {A B} (e : A <~> B) : e oE e^-1 = 1.
  Proof.
    apply path_equiv; apply path_forall; intro; apply eisretr.
  Qed.

  (** The right inverse law. *)
  Lemma ecompose_Ve {A B} (e : A <~> B) : e^-1 oE e = 1.
  Proof.
    apply path_equiv; apply path_forall; intro; apply eissect.
  Qed.

  (** Several auxiliary theorems about canceling inverses across associativity.  These are somewhat redundant, following from earlier theorems.  *)

  Definition ecompose_V_ee {A B C} (e : A <~> B) (f : B <~> C)
  : f^-1 oE (f oE e) = e.
  Proof.
    apply path_equiv; apply path_forall; intro; simpl; apply eissect.
  Qed.

  Definition ecompose_e_Ve {A B C} (e : A <~> B) (f : C <~> B)
  : e oE (e^-1 oE f) = f.
  Proof.
    apply path_equiv; apply path_forall; intro; simpl; apply eisretr.
  Qed.

  Definition ecompose_ee_V {A B C} (e : A <~> B) (f : B <~> C)
  : (f oE e) oE e^-1 = f.
  Proof.
    apply path_equiv; apply path_forall; intro; simpl; apply ap; apply eisretr.
  Qed.

  Definition ecompose_eV_e {A B C} (e : B <~> A) (f : B <~> C)
  : (f oE e^-1) oE e = f.
  Proof.
    apply path_equiv; apply path_forall; intro; simpl; apply ap; apply eissect.
  Qed.

  (** Inverse distributes over composition *)
  Definition einv_ee {A B C} (e : A <~> B) (f : B <~> C)
  : (f oE e)^-1 = e^-1 oE f^-1.
  Proof.
    apply path_equiv; reflexivity.
  Qed.

  Definition einv_Ve {A B C} (e : A <~> C) (f : B <~> C)
  : (f^-1 oE e)^-1 = e^-1 oE f.
  Proof.
    apply path_equiv; reflexivity.
  Qed.

  Definition einv_eV {A B C} (e : C <~> A) (f : C <~> B)
  : (f oE e^-1)^-1 = e oE f^-1.
  Proof.
    apply path_equiv; reflexivity.
  Qed.

  Definition einv_VV {A B C} (e : A <~> B) (f : B <~> C)
  : (e^-1 oE f^-1)^-1 = f oE e.
  Proof.
    apply path_equiv; reflexivity.
  Qed.

  (** Inverse is an involution. *)
  Definition einv_V {A B} (e : A <~> B)
  : (e^-1)^-1 = e.
  Proof.
    apply path_equiv; reflexivity.
  Qed.

  (** *** Theorems for moving things around in equations. *)
  Definition emoveR_Me {A B C} (e : B <~> A) (f : B <~> C) (g : A <~> C)
  : e = g^-1 oE f -> g oE e = f.
  Proof.
    intro h.
    exact (ap (fun e => g oE e) h @ ecompose_e_Ve _ _).
  Qed.

  Definition emoveR_eM {A B C} (e : B <~> A) (f : B <~> C) (g : A <~> C)
  : g = f oE e^-1 -> g oE e = f.
  Proof.
    intro h.
    exact (ap (fun g => g oE e) h @ ecompose_eV_e _ _).
  Qed.

  Definition emoveR_Ve {A B C} (e : B <~> A) (f : B <~> C) (g : C <~> A)
  : e = g oE f -> g^-1 oE e = f.
  Proof.
    intro h.
    exact (ap (fun e => g^-1 oE e) h @ ecompose_V_ee _ _).
  Qed.

  Definition emoveR_eV {A B C} (e : A <~> B) (f : B <~> C) (g : A <~> C)
  : g = f oE e -> g oE e^-1 = f.
  Proof.
    intro h.
    exact (ap (fun g => g oE e^-1) h @ ecompose_ee_V _ _).
  Qed.

  Definition emoveL_Me {A B C} (e : A <~> B) (f : A <~> C) (g : B <~> C)
  : g^-1 oE f = e -> f = g oE e.
  Proof.
    intro h.
    exact ((ecompose_e_Ve _ _)^ @ ap (fun e => g oE e) h).
  Qed.

  Definition emoveL_eM {A B C} (e : A <~> B) (f : A <~> C) (g : B <~> C)
  : f oE e^-1 = g -> f = g oE e.
  Proof.
    intro h.
    exact ((ecompose_eV_e _ _)^ @ ap (fun g => g oE e) h).
  Qed.

  Definition emoveL_Ve {A B C} (e : A <~> C) (f : A <~> B) (g : B <~> C)
  : g oE f = e -> f = g^-1 oE e.
  Proof.
    intro h.
    exact ((ecompose_V_ee _ _)^ @ ap (fun e => g^-1 oE e) h).
  Qed.

  Definition emoveL_eV {A B C} (e : A <~> B) (f : B <~> C) (g : A <~> C)
  : f oE e = g -> f = g oE e^-1.
  Proof.
    intro h.
    exact ((ecompose_ee_V _ _)^ @ ap (fun g => g oE e^-1) h).
  Qed.

  Definition emoveL_1M {A B} (e f : A <~> B)
  : e oE f^-1 = 1 -> e = f.
  Proof.
    intro h.
    exact ((ecompose_eV_e _ _)^ @ ap (fun ef => ef oE f) h @ ecompose_1e _).
  Qed.

  Definition emoveL_M1 {A B} (e f : A <~> B)
  : f^-1 oE e = 1 -> e = f.
  Proof.
    intro h.
    exact ((ecompose_e_Ve _ _)^ @ ap (fun fe => f oE fe) h @ ecompose_e1 _).
  Qed.

  Definition emoveL_1V {A B} (e : A <~> B) (f : B <~> A)
  : e oE f = 1 -> e = f^-1.
  Proof.
    intro h.
    exact ((ecompose_ee_V _ _)^ @ ap (fun ef => ef oE f^-1) h @ ecompose_1e _).
  Qed.

  Definition emoveL_V1 {A B} (e : A <~> B) (f : B <~> A)
  : f oE e = 1 -> e = f^-1.
  Proof.
    intro h.
    exact ((ecompose_V_ee _ _)^ @ ap (fun fe => f^-1 oE fe) h @ ecompose_e1 _).
  Qed.

  Definition emoveR_M1 {A B} (e f : A <~> B)
  : 1 = e^-1 oE f -> e = f.
  Proof.
    intro h.
    exact ((ecompose_e1 _)^ @ ap (fun ef => e oE ef) h @ ecompose_e_Ve _ _).
  Qed.

  Definition emoveR_1M {A B} (e f : A <~> B)
  : 1 = f oE e^-1 -> e = f.
  Proof.
    intro h.
    exact ((ecompose_1e _)^ @ ap (fun fe => fe oE e) h @ ecompose_eV_e _ _).
  Qed.

  Definition emoveR_1V {A B} (e : A <~> B) (f : B <~> A)
  : 1 = f oE e -> e^-1 = f.
  Proof.
    intro h.
    exact ((ecompose_1e _)^ @ ap (fun fe => fe oE e^-1) h @ ecompose_ee_V _ _).
  Qed.

  Definition emoveR_V1 {A B} (e : A <~> B) (f : B <~> A)
  : 1 = e oE f -> e^-1 = f.
  Proof.
    intro h.
    exact ((ecompose_e1 _)^ @ ap (fun ef => e^-1 oE ef) h @ ecompose_V_ee _ _).
  Qed.

  (** We could package these up into tactics, much the same as the [with_rassoc] and [rewrite_move*] of [PathGroupoids.v].  I have not done so yet because there is currently no place where we would use these tactics.  If there is a use case, they are easy enough to copy from [PathGroupoids.v]. *)
End AssumeFunext.
