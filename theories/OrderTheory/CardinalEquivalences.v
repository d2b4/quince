(** Paths between types that Sierpiński's theorem ([GCHtoAC]) computes
    with, under Univalence. Maps out of a sum are pairs of maps; sums
    are associative; [X + X] is [Bool × X]; [Unit + nat] is [nat]; [X]
    is [Unit → X]. Under excluded middle, [HProp] is [Bool], so the
    subsets of [Unit] are [Bool], and a type is the sum of the parts
    where a predicate holds and fails. The range of an injection into
    a set is its domain. For an infinite set [X], [Unit + X] is [X], and
    so two copies of the power set of [X] are one.

    Re-proved from Coq-HoTT Sets.GCHtoAC ([path_sum_prod],
    [path_sum_assoc], [path_sum_bool], [path_unit_nat],
    [path_unit_fun], [path_bool_prop], [path_bool_subsingleton],
    [path_pred_sum], [ran], [path_ran], [path_infinite_unit],
    [path_infinite_power]); Dominik Kirst. The paths are built from the
    kernel's equivalences, [infinite] is the kernel's from Spaces.Card,
    and unique choice Hierarchy/UniqueChoice's [iota].

    Contents:
    1. Paths of types
    2. Paths under excluded middle
    3. Infinite sets

    Layer: OrderTheory.
    Dependencies: Hierarchy UniqueChoice; HoTT Basics, Types,
    Universes.TruncType, Truncations.Core, ExcludedMiddle,
    Spaces.Nat.Core, OrderTheory/Cardinal.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.TruncType Truncations.Core
  ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import UniqueChoice.
From Quince.OrderTheory Require Import Cardinal.

Section Paths.
  Context `{Univalence}.

  (** * 1. Paths of types *)

  Lemma path_sum_prod (X Y Z : Type) : ((X -> Z) * (Y -> Z)) = (X + Y -> Z).
  Proof. apply path_universe_uncurried. apply equiv_sum_distributive. Qed.

  Lemma path_sum_assoc (X Y Z : Type) : X + (Y + Z) = (X + Y) + Z.
  Proof. symmetry. apply path_universe_uncurried. apply equiv_sum_assoc. Qed.

  (** Two copies of [X], tagged by a boolean. *)
  Definition sum_to_bool_prod (X : Type) (z : X + X) : Bool * X
    := match z with inl x => (true, x) | inr x => (false, x) end.

  Example sum_to_bool_prod_inr : sum_to_bool_prod nat (inr (S O)) = (false, S O)
    := idpath.

  Lemma path_sum_bool (X : Type) : X + X = Bool * X.
  Proof.
    apply path_universe_uncurried. srapply (equiv_adjointify (sum_to_bool_prod X)).
    - exact (fun x => match x with (true, x) => inl x | (false, x) => inr x end).
    - intros [[] x]; reflexivity.
    - intros []; reflexivity.
  Qed.

  Lemma path_unit_nat : Unit + nat = nat.
  Proof.
    apply path_universe_uncurried. srapply equiv_adjointify.
    - exact (fun x => match x with inl _ => O | inr n => S n end).
    - exact (fun n => match n with O => inl tt | S n => inr n end).
    - intros []; reflexivity.
    - intros [[]|n]; reflexivity.
  Qed.

  Lemma path_unit_fun (X : Type) : X = (Unit -> X).
  Proof. apply path_universe_uncurried. apply equiv_unit_rec. Qed.

  (** * 2. Paths under excluded middle *)

  Context `{ExcludedMiddle}.

  Lemma path_bool_prop : HProp = Bool.
  Proof.
    apply path_universe_uncurried. srapply equiv_adjointify.
    - exact (fun P => if LEM P _ then true else false).
    - exact (fun b : Bool => if b then Unit_hp else False_hp).
    - intros []; destruct (LEM _ _) as [h|h].
      + reflexivity.
      + destruct (h tt).
      + destruct h.
      + reflexivity.
    - intros P. destruct (LEM P _) as [h|h]; apply path_iff_hprop.
      + exact (fun _ => h).
      + exact (fun _ => tt).
      + exact Empty_rec.
      + exact h.
  Qed.

  Lemma path_bool_subsingleton : (Unit -> HProp) = Bool.
  Proof. exact ((path_unit_fun HProp)^ @ path_bool_prop). Qed.

  Lemma path_pred_sum (X : Type) (p : X -> HProp)
    : X = ({x : X & p x} + {x : X & ~ p x}).
  Proof.
    apply path_universe_uncurried. srapply equiv_adjointify.
    - intros x. destruct (LEM (p x) _) as [h|h]; [left | right]; exact (x; h).
    - intros [[x _]|[x _]]; exact x.
    - intros [[x h]|[x h]]; cbn; destruct (LEM (p x) _) as [h'|h'].
      + apply ap, ap, path_ishprop.
      + destruct (h' h).
      + destruct (h h').
      + apply ap, ap, path_ishprop.
    - intros x. cbn. destruct (LEM (p x) _); reflexivity.
  Qed.

  (** The range of a map, as a subset of its codomain. *)
  Definition ran {X Y : Type} (f : X -> Y) : Y -> HProp
    := fun y => merely {x : X & f x = y}.

  Example ran_idmap_true : ran (idmap : Bool -> Bool) true := tr (true; idpath).

  Lemma path_ran {X : Type} {Y : HSet} (f : X -> Y)
    : IsInjective f -> {y : Y & ran f y} = X.
  Proof.
    intros hf.
    assert (u : forall y, ran f y -> hunique (fun x => f x = y)).
    { intros y h. split; [exact h|]. intros x x' e e'. apply hf. exact (e @ e'^). }
    apply path_universe_uncurried. srapply equiv_adjointify.
    - intros [y h]. exact (iota (fun x => f x = y) _ (u y h)).1.
    - intros x. exact (f x; tr (x; idpath)).
    - intros x. cbn. destruct (iota _ _ _) as [x' e]. exact (hf _ _ e).
    - intros [y h]. apply path_sigma_hprop. cbn.
      destruct (iota _ _ _) as [x' e]. exact e.
  Qed.

  (** * 3. Infinite sets *)

  Lemma path_infinite_unit (X : HSet) : infinite X -> Unit + X = X.
  Proof.
    intros [f hf].
    refine (ap (fun T => Unit + T) (path_pred_sum X (ran f)) @ _ @ (path_pred_sum X (ran f))^).
    refine (ap (fun T => Unit + (T + _)) (path_ran f hf) @ _).
    refine (path_sum_assoc _ _ _ @ _).
    refine (ap (fun T => T + _) path_unit_nat @ _).
    exact (ap (fun T => T + _) (path_ran f hf)^).
  Qed.

  Theorem path_infinite_power (X : HSet)
    : infinite X -> ((X -> HProp) + (X -> HProp)) = (X -> HProp).
  Proof.
    intros h.
    refine (path_sum_bool _ @ _).
    refine (ap (fun T => T * (X -> HProp)) path_bool_subsingleton^ @ _).
    refine (path_sum_prod _ _ _ @ _).
    exact (ap (fun T => T -> HProp) (path_infinite_unit X h)).
  Qed.
End Paths.
