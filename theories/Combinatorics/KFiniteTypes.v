(** Kuratowski-finite types: a Kuratowski structure on a type is a
    natural number [n] with a surjection from [Fin n]; a type is
    K-finite when it merely has one. Structures pass along surjections
    and equivalences, exist on contractible types, and are closed under
    binary sums, binary products and sigmas over [Fin n]; a finite type
    is K-finite.

    Translated from UniMath.Combinatorics.KFiniteTypes (Michael
    Lindgren, Calin-Marian Diacicov) into the Coq-HoTT foundation.
    Differences: the structure is the record [KFinStruct] with named
    projections, where upstream nests sigma types; surjections are the
    kernel's [IsSurjection]; the counting equivalences are FinArith.v's;
    the decidable-paths result [iskfinite_dec_to_isfinite] is
    KFiniteDecidable.v.

    Contents:
    1. Surjections
    2. Kuratowski structures
    3. Closure: contractible types, sums, products, sigmas over [Fin n]
    4. K-finite types
    5. Examples

    Layer: Combinatorics.

    Provenance: UniMath; module UniMath.Combinatorics.KFiniteTypes
    (kfinstruct, iskfinite and their closure); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 331 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Combinatorics Require Import FiniteTypes FinArith.
Local Open Scope nat_scope.

(** * 1. Surjections *)

Definition surj_hfiber {A B : Type} (f : A -> B) `{s : IsSurjection f} (b : B)
  : merely (hfiber f b)
  := @center _ (s b).

Global Instance issurj_compose {A B C : Type} (f : A -> B) (g : B -> C)
  `{IsSurjection f} `{IsSurjection g} : IsSurjection (g o f).
Proof.
  apply BuildIsSurjection. intro c.
  pose proof (surj_hfiber g c) as h. strip_truncations. destruct h as [b p].
  pose proof (surj_hfiber f b) as h. strip_truncations. destruct h as [a q].
  exact (tr (a; ap g q @ p)).
Qed.

Global Instance issurj_isequiv {A B : Type} (f : A -> B) `{IsEquiv A B f}
  : IsSurjection f.
Proof. apply BuildIsSurjection. intro b. exact (tr (f^-1 b; eisretr f b)). Qed.

Definition issurj_functor_sum {A A' B B' : Type} (f : A -> A') (g : B -> B')
  `{IsSurjection f} `{IsSurjection g} : IsSurjection (functor_sum f g).
Proof.
  apply BuildIsSurjection. intros [a | b].
  - exact (Trunc_functor (-1) (fun h => (inl h.1; ap inl h.2)) (surj_hfiber f a)).
  - exact (Trunc_functor (-1) (fun h => (inr h.1; ap inr h.2)) (surj_hfiber g b)).
Qed.

Definition issurj_functor_prod {A A' B B' : Type} (f : A -> A') (g : B -> B')
  `{IsSurjection f} `{IsSurjection g} : IsSurjection (functor_prod f g).
Proof.
  apply BuildIsSurjection. intros [a b].
  pose proof (surj_hfiber f a) as ha. pose proof (surj_hfiber g b) as hb.
  strip_truncations. apply tr.
  exact ((ha.1, hb.1); path_prod' ha.2 hb.2).
Qed.

Definition issurj_functor_sigma_id {A : Type} {P Q : A -> Type}
  (g : forall a, P a -> Q a) `{forall a, IsSurjection (g a)}
  : IsSurjection (functor_sigma idmap g).
Proof.
  apply BuildIsSurjection. intros [a q].
  exact (Trunc_functor (-1) (fun h => ((a; h.1); ap (exist Q a) h.2)) (surj_hfiber (g a) q)).
Qed.

(** * 2. Kuratowski structures *)

Record KFinStruct (X : Type) := Build_KFinStruct {
  kfin_card : nat ;
  kfin_map : Fin kfin_card -> X ;
  kfin_surj : IsSurjection kfin_map }.

Arguments Build_KFinStruct {X} kfin_card kfin_map {kfin_surj}.
Arguments kfin_card {X} _.
Arguments kfin_map {X} _ _.
Arguments kfin_surj {X} _ _.
Global Existing Instance kfin_surj.

Definition kfin_from_surjection {X Y : Type} (g : X -> Y) `{IsSurjection g}
  (f : KFinStruct X) : KFinStruct Y
  := Build_KFinStruct (kfin_card f) (g o kfin_map f).

Definition kfin_equiv {X Y : Type} (w : X <~> Y) : KFinStruct X -> KFinStruct Y
  := kfin_from_surjection w.

Definition kfin_equiv_inv {X Y : Type} (w : X <~> Y) : KFinStruct Y -> KFinStruct X
  := kfin_from_surjection w^-1.

(** The structure of a [Fin n] in equivalence with [X]. *)
Definition kfin_of_equiv_fin {X : Type} (n : nat) (e : Fin n <~> X) : KFinStruct X
  := Build_KFinStruct n e.

Definition kfin_fin (n : nat) : KFinStruct (Fin n)
  := kfin_of_equiv_fin n (equiv_idmap _).

(** * 3. Closure *)

Definition kfin_contr {X : Type} `{Contr X} : KFinStruct X
  := Build_KFinStruct 1 (fun _ => center X)
       (kfin_surj := BuildIsSurjection _ (fun x => tr (inr tt; contr x))).

Definition kfin_sum {X Y : Type} (f : KFinStruct X) (g : KFinStruct Y)
  : KFinStruct (X + Y)
  := Build_KFinStruct (kfin_card f + kfin_card g)
       (functor_sum (kfin_map f) (kfin_map g) o (equiv_fin_add (kfin_card f) (kfin_card g))^-1)
       (kfin_surj := @issurj_compose _ _ _ _ _ _ (issurj_functor_sum _ _)).

Definition kfin_prod {X Y : Type} (f : KFinStruct X) (g : KFinStruct Y)
  : KFinStruct (X * Y)
  := Build_KFinStruct (kfin_card f * kfin_card g)
       (functor_prod (kfin_map f) (kfin_map g) o (equiv_fin_mul (kfin_card f) (kfin_card g))^-1)
       (kfin_surj := @issurj_compose _ _ _ _ _ _ (issurj_functor_prod _ _)).

(** A sigma over [Fin n] of types with structures. *)
Definition kfin_sigma_fin {n : nat} (P : Fin n -> Type)
  (index : forall k, KFinStruct (P k)) : KFinStruct { k : Fin n & P k }.
Proof.
  pose (J := fun k => kfin_card (index k)).
  pose proof (issurj_functor_sigma_id (P := fun k => Fin (J k))
                (fun k => kfin_map (index k))).
  exact (kfin_from_surjection (functor_sigma idmap (fun k => kfin_map (index k)))
           (kfin_equiv_inv (equiv_fin_sigma n J) (kfin_fin _))).
Defined. (* data: its value is computed with *)

(** * 4. K-finite types *)

Definition IsKFinite (X : Type) : Type := merely (KFinStruct X).

Definition iskfinite_from_surjection {X Y : Type} (g : X -> Y) `{IsSurjection g}
  : IsKFinite X -> IsKFinite Y
  := Trunc_functor (-1) (kfin_from_surjection g).

Definition iskfinite_equiv {X Y : Type} (w : X <~> Y) : IsKFinite X -> IsKFinite Y
  := Trunc_functor (-1) (kfin_equiv w).

Definition iskfinite_equiv_inv {X Y : Type} (w : X <~> Y) : IsKFinite Y -> IsKFinite X
  := Trunc_functor (-1) (kfin_equiv_inv w).

Definition iskfinite_contr (X : Type) `{Contr X} : IsKFinite X := tr kfin_contr.

Definition iskfinite_sum {X Y : Type} (hX : IsKFinite X) (hY : IsKFinite Y)
  : IsKFinite (X + Y).
Proof. strip_truncations. exact (tr (kfin_sum hX hY)). Defined. (* data: its value is computed with *)

Definition iskfinite_prod {X Y : Type} (hX : IsKFinite X) (hY : IsKFinite Y)
  : IsKFinite (X * Y).
Proof. strip_truncations. exact (tr (kfin_prod hX hY)). Defined. (* data: its value is computed with *)

(** A finite type is K-finite. *)
Definition iskfinite_finite (X : Type) `{Finite X} : IsKFinite X
  := Trunc_functor (-1) (fun e => kfin_of_equiv_fin (fcard X) e^-1) (merely_equiv_fin X).

(** * 5. Examples *)

Definition kfin_unit : KFinStruct Unit := kfin_contr.

Definition bool_of_fin2 (k : Fin 2) : Bool
  := match k with inl _ => false | inr _ => true end.

Definition issurj_bool_of_fin2 : IsSurjection bool_of_fin2.
Proof.
  apply BuildIsSurjection. intros [|].
  - exact (tr (inr tt; idpath)).
  - exact (tr (inl (inr tt); idpath)).
Qed.

Definition kfin_bool : KFinStruct Bool
  := Build_KFinStruct 2 bool_of_fin2 (kfin_surj := issurj_bool_of_fin2).

Definition iskfinite_unit : IsKFinite Unit := tr kfin_unit.
Definition iskfinite_bool : IsKFinite Bool := tr kfin_bool.

Example kfin_bool_card : kfin_card kfin_bool = 2 := idpath.
Example kfin_bool_last : kfin_map kfin_bool fin_last = true := idpath.
Example kfin_unit_card : kfin_card kfin_unit = 1 := idpath.
Example kfin_sum_card : kfin_card (kfin_sum kfin_bool kfin_unit) = 3 := idpath.
Example kfin_prod_card : kfin_card (kfin_prod kfin_bool kfin_bool) = 4 := idpath.
Example kfin_prod_map
  : kfin_map (kfin_prod kfin_bool kfin_bool) fin_last = (true, true) := idpath.
Example kfin_sigma_card
  : kfin_card (kfin_sigma_fin (n := 2) (fun _ => Bool) (fun _ => kfin_bool)) = 4
  := idpath.
Example kfin_fin_card (n : nat) : kfin_card (kfin_fin n) = n := idpath.
