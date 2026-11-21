(** The structure of Hatcher's acyclic type. Hatcher's acyclic type is
    presented by a point, two loops [a] and [b], and two 2-cells
    [a⁵ = b³] and [b³ = (ab)²]. Its structure on a pointed type [B]
    ([HatcherStructure]) is a pair of loops of [B] with those two
    identifications, powers of a loop being [loop_power]. On a double
    loop space the structure is unique ([contr_hatcher_loops]): there
    loops commute (Eckmann–Hilton, [interchange_loops2]), so
    [b³ = (ab)²] says [b = a²], and then [a⁵ = a⁶] says [a = 1]. This
    is what makes the initial algebra acyclic
    (SyntheticHomotopy/HatcherAcyclic).

    Adapted from agda-unimath (commit 75518656), modules
    synthetic-homotopy-theory.hatchers-acyclic-type
    ([structure-Hatcher-Acyclic-Type],
    [is-contr-structure-Hatcher-Acyclic-Type-Ω]) and
    synthetic-homotopy-theory.powers-of-loops ([power-nat-Ω],
    [map-power-nat-Ω]); Fredrik Bakke, Tom de Jong, Egbert Rijke,
    Vojtěch Štěpančík and the agda-unimath contributors. Here
    [loop_power (S n) p] is [p @ loop_power n p], where upstream
    multiplies on the right; the contractibility proof cancels by
    Eckmann–Hilton directly rather than through upstream's laws of
    powers.

    Contents:
    1. Powers of loops
    2. The structure of Hatcher's acyclic type
    3. Double loop spaces carry a unique structure

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module
    synthetic-homotopy-theory.hatchers-acyclic-type
    (`structure-Hatcher-Acyclic-Type`,
    `is-contr-structure-Hatcher-Acyclic-Type-Ω`),
    synthetic-homotopy-theory.powers-of-loops (`power-nat-Ω`,
    `map-power-nat-Ω`); commit 75518656f287c203b41cb7f71df46e02b987a084; 504,
    135 upstream lines; adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops.
From Quince.Algebra Require Import OoGroup.

Local Open Scope pointed_scope.

(** * 1. Powers of loops *)

Fixpoint loop_power {A : Type} {x : A} (n : nat) (p : x = x) : x = x
  := match n with
     | O => idpath
     | S n => p @ loop_power n p
     end.

Example loop_power_two {A : Type} {x : A} (p : x = x)
  : loop_power 2%nat p = p @ (p @ 1)
  := idpath.

(** A pointed map commutes with powers of loops. *)
Definition loops_fun_power {X Y : pType} (f : X ->* Y) (n : nat) (p : loops X)
  : loops_fun f (loop_power n p) = loop_power n (loops_fun f p).
Proof.
  induction n as [|n IH].
  - exact (ap _ (concat_1p _) @ concat_Vp _).
  - exact (loops_fun_pp f p _ @ ap (concat (loops_fun f p)) IH).
Defined. (* data: the homomorphism condition of SyntheticHomotopy/HatcherAcyclic is stated with it *)

(** [(a a)³ = a⁵ a], by associativity alone. *)
Definition loop_power_three_double {A : Type} {x : A} (a : x = x)
  : loop_power 3%nat (a @ a) = loop_power 5%nat a @ a.
Proof.
  cbn. rewrite !concat_p1, !concat_pp_p. reflexivity.
Qed.

(** Double loops interchange, by Eckmann–Hilton. *)
Definition interchange_loops2 {X : pType} (a b c d : loops (loops X))
  : (a @ b) @ (c @ d) = (a @ c) @ (b @ d).
Proof.
  refine (concat_pp_p _ _ _ @ _ @ concat_p_pp _ _ _).
  apply whiskerL.
  refine (concat_p_pp _ _ _ @ _ @ concat_pp_p _ _ _).
  apply whiskerR. apply eckmann_hilton.
Qed.

(** * 2. The structure of Hatcher's acyclic type *)

Definition HatcherStructure (B : pType) : Type
  := {a : loops B & {b : loops B &
       ((loop_power 5%nat a = loop_power 3%nat b)
        * (loop_power 3%nat b = loop_power 2%nat (a @ b)))%type}}.

(** Every pointed type carries the trivial structure, both loops
    constant. *)
Example hatcher_structure_trivial (B : pType) : HatcherStructure B
  := (1; (1; (idpath, idpath))).

(** * 3. Double loop spaces carry a unique structure *)

(** For double loops, [b³ = (ab)²] says [b = a²]: [(ab)² = a² b²]. *)
Definition equiv_hatcher_second {X : pType} (a b : loops (loops X))
  : (loop_power 3%nat b = loop_power 2%nat (a @ b)) <~> (b = a @ a).
Proof.
  refine (equiv_cancelR b (a @ a) (b @ b) oE _).
  refine (equiv_concat_l (ap (concat b) (ap (concat b) (concat_p1 b)^)) _ oE _).
  refine (equiv_concat_r _ _).
  exact (ap (concat (a @ b)) (concat_p1 _) @ interchange_loops2 a b a b).
Defined. (* data: an equivalence used to build the next one *)

(** [a⁵ = (a²)³] says [a = 1]. *)
Definition equiv_hatcher_first {A : Type} {x : A} (a : x = x)
  : (loop_power 5%nat a = loop_power 3%nat (a @ a)) <~> (idpath = a).
Proof.
  refine (equiv_cancelL (loop_power 5%nat a) _ _ oE _).
  refine (equiv_concat_l (concat_p1 _) _ oE _).
  exact (equiv_concat_r (loop_power_three_double a) _).
Defined. (* data: an equivalence used to build the next one *)

Theorem contr_hatcher_loops (X : pType) : Contr (HatcherStructure (loops X)).
Proof.
  unfold HatcherStructure.
  refine (contr_equiv' {a : loops (loops X) & idpath = a} _).
  apply equiv_functor_sigma_id; intro a.
  apply equiv_inverse.
  refine (equiv_hatcher_first a oE _).
  refine (_ oE equiv_functor_sigma_id (fun b => equiv_functor_prod_l (equiv_hatcher_second a b))).
  snapply equiv_adjointify.
  - intros [b [p q]]. exact (transport (fun b => loop_power 5%nat a = loop_power 3%nat b) q p).
  - intro p. exact (a @ a; (p, idpath)).
  - intro p. reflexivity.
  - intros [b [p q]]. destruct q. reflexivity.
Qed.
