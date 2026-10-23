(** Decidable propositions. [DProp] is a decidable type that is a
    proposition under Funext, so it can usually be used without Funext;
    [DHProp] is a decidable proposition outright. Both coerce to
    [Bool], and under univalence [DProp] is equivalent to [Bool]
    ([equiv_dprop_to_bool]) and is a set. [True] and [False] are the
    decidable propositions [Unit] and [Empty].

    Re-proved from Coq-HoTT (commit fd312335), module Universes.DProp
    (lines 1-143); the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md). Its operations
    and computation classes are DPropOps.

    Contents:
    1. Definitions
    2. The type of decidable propositions
    3. Examples

    Layer: Hierarchy.
    Dependencies: HoTT Basics, Types, Universes.TruncType, Universes.HProp,
    Truncations.Core, Modalities.ReflectiveSubuniverse.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Universes.TruncType Universes.HProp.
From HoTT Require Import Truncations.Core Modalities.ReflectiveSubuniverse.

Local Open Scope path_scope.

(** * 1. Definitions *)

(** A decidable proposition is, morally speaking, an HProp that is decidable.  However, we only require that it be an HProp under the additional assumption of [Funext]; this enables decidable propositions to usually be used without [Funext] hypotheses. *)

Record DProp := {
  dprop_type : Type ;
  ishprop_dprop :: Funext -> IsHProp dprop_type ;
  dec_dprop :: Decidable dprop_type
}.

(** A fancier definition, which would have the property that negation is judgmentally involutive, would be

<<
Record DProp :=
  { dprop_holds : Type ;
    ishprop_holds : Funext -> IsHProp dprop_holds ;
    dprop_denies : Type ;
    ishprop_denies : Funext -> IsHProp dprop_denies ;
    holds_or_denies : dprop_holds + dprop_denies ;
    denies_or_holds : dprop_denies + dprop_holds ;
    not_holds_and_denies : dprop_holds -> dprop_denies -> Empty
  }.
>>

At some point we may want to go that route, but it would be more work.  In particular, [Instance]s of [Decidable] wouldn't be automatically computed for us, and the characterization of the homotopy type of [DProp] itself would be a lot harder. *)

Coercion dprop_type : DProp >-> Sortclass.

(** Sometimes, however, we have decidable props that are hprops without funext, and we want to remember that. *)

Record DHProp :=
  { dhprop_hprop : HProp ;
    dec_dhprop :: Decidable dhprop_hprop
  }.

Coercion dhprop_hprop : DHProp >-> HProp.

Definition dhprop_to_dprop : DHProp -> DProp
  := fun P => Build_DProp P (fun _ => _) _.

Coercion dhprop_to_dprop : DHProp >-> DProp.

(** In particular, [True] and [False] are always hprops. *)

Definition True : DHProp
  := Build_DHProp Unit_hp (inl tt).

Definition False : DHProp
  := Build_DHProp False_hp (inr idmap).

(** Decidable props can be coerced to [Bool]. *)

Definition dprop_to_bool (P : DProp) : Bool
  := if dec P then true else false.

Coercion dprop_to_bool : DProp >-> Bool.

(** And back again, but we don't declare that as a coercion. *)

Definition bool_to_dhprop (b : Bool) : DHProp
  := if b then True else False.

(** * 2. The type of decidable propositions *)
Definition issig_dprop
  : { X : Type & { _ : Funext -> IsHProp X & Decidable X } } <~> DProp.
Proof.
  issig.
Defined. (* data: an equivalence *)

Definition equiv_path_dprop `{Funext} (P Q : DProp)
: (P = Q :> Type) <~> (P = Q :> DProp).
Proof.
  destruct P as [P hP dP]. destruct Q as [Q hQ dQ].
  refine (((equiv_ap' issig_dprop^-1 _ _)^-1)
            oE _); cbn.
  refine ((equiv_ap' (equiv_sigma_assoc' _ _)^-1
                     ((P;hP);dP) ((Q;hQ);dQ))
            oE _).
  refine (equiv_path_sigma_hprop _ _ oE _); cbn.
  { intros [X hX]; exact _. }
  exact (equiv_path_sigma_hprop (P;hP) (Q;hQ)).
Defined. (* data: an equivalence *)

Definition path_dprop `{Funext} {P Q : DProp}
: (P = Q :> Type) -> (P = Q :> DProp)
  := equiv_path_dprop P Q.

Definition issig_dhprop
  : { X : HProp & Decidable X } <~> DHProp.
Proof.
  issig.
Defined. (* data: an equivalence *)

Definition equiv_path_dhprop' `{Funext} (P Q : DHProp)
: (P = Q :> HProp) <~> (P = Q :> DHProp).
Proof.
  destruct P as [P dP]. destruct Q as [Q dQ].
  refine (((equiv_ap' issig_dhprop^-1 _ _)^-1)
            oE _); cbn.
  exact ((equiv_path_sigma_hprop (P; dP) (Q; dQ))).
Defined. (* data: an equivalence *)

Definition equiv_path_dhprop `{Univalence} (P Q : DHProp)
: (P = Q :> Type) <~> (P = Q :> DHProp).
Proof.
  assert (eq_type_hprop : (P = Q :> Type) <~> (P = Q :> HProp)) by apply equiv_path_trunctype'.
  assert (eq_hprop_dhprop : (P = Q :> HProp) <~> (P = Q :> DHProp)) by apply equiv_path_dhprop'.
  exact (eq_hprop_dhprop oE eq_type_hprop).
Defined. (* data: an equivalence *)

Definition path_dhprop `{Univalence} {P Q : DHProp}
: (P = Q :> Type) -> (P = Q :> DHProp)
  := equiv_path_dhprop P Q.

Instance ishset_dprop `{Univalence} : IsHSet DProp.
Proof.
  apply istrunc_S; intros P Q.
  exact (istrunc_equiv_istrunc _ (n := -1) (equiv_path_dprop P Q)).
Qed.

Instance isequiv_dprop_to_bool `{Univalence}
: IsEquiv dprop_to_bool.
Proof.
  refine (isequiv_adjointify dprop_to_bool bool_to_dhprop _ _).
  - intros []; reflexivity.
  - intros P; unfold dprop_to_bool.
    destruct (dec P); symmetry; apply path_dprop, path_universe_uncurried.
    + apply if_hprop_then_equiv_Unit; [ exact _ | assumption ].
    + apply if_not_hprop_then_equiv_Empty; assumption.
Defined. (* data: an equivalence *)

Definition equiv_dprop_to_bool `{Univalence}
: DProp <~> Bool
  := Build_Equiv _ _ dprop_to_bool _.

(** * 3. Examples *)

(** [True] coerces to [true] and [False] to [false]. *)
Example dprop_to_bool_True : dprop_to_bool True = true := idpath.

Example dprop_to_bool_False : dprop_to_bool False = false := idpath.

(** [bool_to_dhprop] sends [true] to [True]. *)
Example bool_to_dhprop_true : bool_to_dhprop true = True := idpath.

(** A decidable type that is a proposition is a [DHProp]; [Bool]'s
    equality [true = false] decides to [false]. *)
Example dprop_to_bool_true_false
  : dprop_to_bool (Build_DProp (true = false) _ _) = false
  := idpath.

(** The underlying proposition of [True] is [Unit]. *)
Example dhprop_hprop_True : (dhprop_hprop True : Type) = Unit := idpath.

(** [issig_dprop] repackages a triple. *)
Example issig_dprop_True `{Funext}
  : dprop_type (issig_dprop (Unit; (fun _ => _); inl tt)) = Unit
  := idpath.

(** The equivalence with [Bool] sends [False] to [false]. *)
Example equiv_dprop_to_bool_False `{Univalence}
  : equiv_dprop_to_bool False = false
  := idpath.

(** [issig_dhprop] repackages a pair. *)
Example issig_dhprop_True
  : dhprop_hprop (issig_dhprop (Unit_hp; inl tt)) = Unit_hp
  := idpath.
