(** Simple types over a set of base types. A simple type is a base type
    or an arrow [A ⇒ A'] of two simple types. Over a set the simple types
    form a set: the code of two simple types, a path of base types for
    two base types, a pair of codes for two arrows and nothing
    otherwise, is a reflexive relation of propositions that gives paths.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Proposition 7 (page 27): the types of the free simply
    typed category with families with function types over a set [B].
    The codes are those of the encode-decode argument for paths in a
    coproduct, HoTT Book, section 2.12; Hedberg's criterion through a
    reflexive relation of propositions, HoTT Book, Theorem 7.2.2,
    concludes.

    Contents:
    1. Simple types
    2. Codes of paths
    3. The set of simple types

    Layer: TypeTheory.
    Dependencies: HoTT Basics, Types, Universes.HSet.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Universes.HSet.

(** * 1. Simple types *)

Inductive stype (B : Type) : Type :=
| tbase : B -> stype B
| tarr : stype B -> stype B -> stype B.

Arguments tbase {B} b.
Arguments tarr {B} A A'.

(** [(b ⇒ b) ⇒ b], the type of the Church numeral over [b]. *)
Example stype_church {B : Type} (b : B) : stype B := tarr (tarr (tbase b) (tbase b)) (tarr (tbase b) (tbase b)).

(** * 2. Codes of paths *)

Section Code.

  Context {B : Type}.

  Fixpoint stype_code (A A' : stype B) : Type
    := match A, A' with
       | tbase b, tbase b' => b = b'
       | tarr A1 A2, tarr A1' A2' => stype_code A1 A1' * stype_code A2 A2'
       | _, _ => Empty
       end.

  Fixpoint stype_code_refl (A : stype B) : stype_code A A
    := match A with
       | tbase b => idpath
       | tarr A1 A2 => (stype_code_refl A1, stype_code_refl A2)
       end.

  Fixpoint stype_decode (A A' : stype B) : stype_code A A' -> A = A'
    := match A, A' with
       | tbase b, tbase b' => fun c => ap tbase c
       | tarr A1 A2, tarr A1' A2' => fun c =>
           ap011 tarr (stype_decode A1 A1' (fst c)) (stype_decode A2 A2' (snd c))
       | tbase _, tarr _ _ => fun c => Empty_rec c
       | tarr _ _, tbase _ => fun c => Empty_rec c
       end.

  (** The code of a path: of two arrows, codes of their sources and targets. *)
  Definition stype_encode {A A' : stype B} (q : A = A') : stype_code A A'
    := transport (stype_code A) q (stype_code_refl A).

  Example stype_encode_base (b : B) : stype_encode (idpath (tbase b)) = idpath := idpath.

  Global Instance ishprop_stype_code `{IsHSet B} (A A' : stype B) : IsHProp (stype_code A A').
  Proof.
    revert A'. induction A as [b | A1 IH1 A2 IH2]; intros [b' | A1' A2']; cbn; exact _.
  Qed.

End Code.

(** * 3. The set of simple types *)

Global Instance ishset_stype {B : Type} `{IsHSet B} : IsHSet (stype B).
Proof.
  exact (@ishset_hrel_subpaths _ stype_code stype_code_refl ishprop_stype_code stype_decode).
Qed.

Definition stype_hset (B : HSet) : HSet := Build_HSet (stype B).

Example stype_hset_arrow (B : HSet) (b : B) : stype_hset B := tarr (tbase b) (tbase b).
