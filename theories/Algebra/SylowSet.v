(** The Sylow [p]-subgroups of a finite group, as a finite type. A
    subgroup of [G] is a family [A -> Type], which no finite type holds;
    but over a finite group a subgroup with finitely many elements is
    decidable, so it is the predicate [b x = true] of a map
    [b : A -> Bool], and the maps [A -> Bool] are finitely many. Being a
    subgroup is a proposition, decided over a finite group, and a
    subgroup of order [pᴺ], [N] the exponent of [p] in [|G|], is a
    Sylow subgroup; so the Sylow subgroups form a finite set, on which
    [G] acts by conjugation, [g · b = b (g⁻¹ - g)]. A Sylow subgroup
    [A -> Type] has its Boolean form, with the same elements.

    Original. The type is Mathlib's [Sylow p G] (GroupTheory.Sylow) and
    the action its [Sylow.pointwiseMulAction], with a subgroup by its
    decidable membership; nothing is copied.

    Contents:
    1. Being a subgroup is a proposition
    2. Subgroups as maps to [Bool]
    3. The finite set of Sylow subgroups
    4. Conjugation
    5. The Boolean form of a Sylow subgroup

    Layer: Algebra.
    Dependencies: Subgroup, NormalSubgroup, LeftCoset, Lagrange, GroupAction, Sylow,
    ConjugateSubgroup;
    Combinatorics ClassCount; Hierarchy Operations, Notations, Monoid,
    AlgebraStructures; HoTT Basics, Types, Truncations, Spaces.Nat,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Finite.Finite.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Combinatorics Require Import ClassCount.
From Quince.Algebra Require Import Subgroup NormalSubgroup LeftCoset Lagrange GroupAction Sylow
  ConjugateSubgroup.

Local Open Scope nat_scope.

(** * 1. Being a subgroup is a proposition *)

Section Subgroups.
  Context `{Funext} {A : Type} (op : A -> A -> A) (e : A) (inv : A -> A).

  Definition issig_issubgroup (P : A -> Type) : _ <~> IsSubgroup op e inv P := ltac:(issig).

  Example issig_issubgroup_unit (P : A -> Type) (s : IsSubgroup op e inv P)
    : ((issig_issubgroup P)^-1 s).2.1 = subgroup_unit P := idpath.

  Global Instance ishprop_issubgroup (P : A -> Type) : IsHProp (IsSubgroup op e inv P).
  Proof. exact (istrunc_equiv_istrunc _ (issig_issubgroup P)). Qed.

  (** A family with the same elements as a subgroup is a subgroup. *)
  Definition issubgroup_iff (P Q : A -> Type) `{!IsSubgroup op e inv P}
    `{forall x, IsHProp (Q x)} (h : forall x, P x <-> Q x) : IsSubgroup op e inv Q.
  Proof.
    srefine (Build_IsSubgroup _ _ _ _ _ _ _ _ _).
    - exact (fst (h e) (subgroup_unit P)).
    - intros x y qx qy. exact (fst (h _) (subgroup_op P x y (snd (h x) qx) (snd (h y) qy))).
    - intros x qx. exact (fst (h _) (subgroup_inv P x (snd (h x) qx))).
  Defined. (* data: an instance whose fields are computed with *)

  (** * 2. Subgroups as maps to [Bool] *)

  Definition bool_pred (b : A -> Bool) (x : A) : Type := b x = true.

  Example bool_pred_apply (b : A -> Bool) (x : A) : bool_pred b x = (b x = true) := idpath.

  (** The map to [Bool] deciding a decidable family. *)
  Definition bool_of (P : A -> Type) `{forall x, Decidable (P x)} (x : A) : Bool
    := if dec (P x) then true else false.

  Lemma bool_of_iff (P : A -> Type) `{forall x, Decidable (P x)} (x : A)
    : bool_pred (bool_of P) x <-> P x.
  Proof.
    unfold bool_pred, bool_of. destruct (dec (P x)) as [h|n]; split; intro c.
    - exact h.
    - reflexivity.
    - exact (Empty_rec (false_ne_true c)).
    - exact (Empty_rec (n c)).
  Qed.

  Example bool_of_unit (x : A) : bool_of (fun _ => Unit) x = true := idpath.

  (** Two maps to [Bool] true at the same points are equal. *)
  Lemma path_bool_pred (b c : A -> Bool) (h : forall x, bool_pred b x <-> bool_pred c x)
    : b = c.
  Proof.
    apply path_forall. intro x. pose proof (h x) as [f g]. unfold bool_pred in f, g.
    destruct (b x), (c x).
    - reflexivity.
    - exact (Empty_rec (false_ne_true (f idpath))).
    - exact (Empty_rec (false_ne_true (g idpath))).
    - reflexivity.
  Qed.

  Context `{!Finite A}.

  Global Instance decidable_issubgroup_bool (b : A -> Bool)
    : Decidable (IsSubgroup op e inv (bool_pred b)).
  Proof.
    unfold bool_pred.
    refine (decidable_iff (A := (b e = true)
                                * (forall x y, b x = true -> b y = true -> b (op x y) = true)
                                * (forall x, b x = true -> b (inv x) = true)) _ _).
    2: pose (fun u v : Bool => finite_decidable_hprop (u = v)); exact (decidable_finite_hprop _).
    split.
    - intros [[u m] i]. exact (Build_IsSubgroup _ _ _ _ _ _ u m i).
    - intro s. exact (subgroup_unit (op := op) (inv := inv) (bool_pred b),
                      subgroup_op (e := e) (inv := inv) (bool_pred b),
                      subgroup_inv (op := op) (e := e) (bool_pred b)).
  Defined. (* computes: the decision *)

  Example decidable_issubgroup_true : Decidable (IsSubgroup op e inv (bool_pred (fun _ => true)))
    := decidable_issubgroup_bool (fun _ => true).
End Subgroups.

Arguments bool_pred {A} b x.

(** * 3. The finite set of Sylow subgroups *)

(** [Bool] is [Unit + Unit]. *)
Definition equiv_bool_unit_sum : Unit + Unit <~> Bool.
Proof.
  srapply (equiv_adjointify (fun u => match u with inl _ => true | inr _ => false end)
                            (fun b : Bool => if b then inl tt else inr tt)).
  - intros []; reflexivity.
  - intros [[]|[]]; reflexivity.
Defined. (* data: its value is computed with *)

Global Instance finite_bool : Finite Bool := finite_equiv' _ equiv_bool_unit_sum _.

Example fcard_bool : fcard Bool = 2 := idpath.

Section SylowSet.
  Context {ua : Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A} (p : Prime).

  (** [N], the exponent of [p] in [|G|]. *)
  Definition sylow_exponent : nat
    := (max_prime_power p (gt_one_isprime (n := p)) (fcard A) (fcard_pos e)).1.

  Example sylow_exponent_divides : (nat_pow p sylow_exponent | fcard A)
    := fst (max_prime_power p _ (fcard A) (fcard_pos e)).2.

  Definition IsSylowBool (b : A -> Bool) : Type
    := IsSubgroup op e inv (bool_pred b)
       * (fcard (subgroup_carrier (bool_pred b)) = nat_pow p sylow_exponent).

  Example issylowbool_fcard (b : A -> Bool) (s : IsSylowBool b)
    : fcard (subgroup_carrier (bool_pred b)) = nat_pow p sylow_exponent := snd s.

  Definition SylowSet : Type := {b : A -> Bool & IsSylowBool b}.

  Example sylowset_issubgroup (s : SylowSet) : IsSubgroup op e inv (bool_pred s.1) := fst s.2.

  Global Instance finite_sylowset : Finite SylowSet.
  Proof. unfold SylowSet, IsSylowBool. exact _. Defined. (* data: an instance computed with *)

  Lemma path_sylowset (s t : SylowSet) (h : forall x, bool_pred s.1 x <-> bool_pred t.1 x)
    : s = t.
  Proof. apply path_sigma_hprop. exact (path_bool_pred _ _ h). Qed.

  Lemma sylowset_issylow (s : SylowSet) : IsSylow p (bool_pred s.1).
  Proof.
    exact (sylow_exponent; (snd s.2, snd (max_prime_power p _ (fcard A) (fcard_pos e)).2)).
  Qed.

  (** * 4. Conjugation *)

  (** [g · b = b (g⁻¹ - g)], the conjugate [gPg⁻¹]. *)
  Definition sylow_conj (g : A) (s : SylowSet) : SylowSet.
  Proof.
    pose proof (fst s.2). exists (fun x => s.1 (op (inv g) (op x g))). split.
    - exact (issubgroup_conj g (bool_pred s.1)).
    - refine (_ @ fcard_conj_subgroup g (bool_pred s.1) @ snd s.2).
      exact (ap (fun fY => @fcard _ fY) (path_ishprop _ _)).
  Defined. (* data: its value is computed with *)

  Example sylow_conj_apply (g x : A) (s : SylowSet)
    : (sylow_conj g s).1 x = s.1 (op (inv g) (op x g)) := idpath.

  Global Instance isaction_sylow_conj : IsAction op e sylow_conj.
  Proof.
    constructor.
    - exact _.
    - intro s. apply path_sigma_hprop, path_forall. intro x. cbn. apply ap. group_paths op e inv.
    - intros g h s. apply path_sigma_hprop, path_forall. intro x. cbn. apply ap.
      group_paths op e inv.
  Qed.

  (** * 5. The Boolean form of a Sylow subgroup *)

  (** A Sylow subgroup has order [pᴺ]. *)
  Lemma issylow_exponent (P : A -> Type) `{!IsSubgroup op e inv P}
    `{!Finite (subgroup_carrier P)} (s : IsSylow p P) : s.1 = sylow_exponent.
  Proof.
    unfold sylow_exponent. destruct (max_prime_power p _ (fcard A) (fcard_pos e)) as [N [dN nN]].
    apply leq_antisym; apply leq_iff_not_gt; intro l.
    - apply nN. refine (nat_divides_trans (nat_pow_divides_le p _ _ l) _).
      rewrite <- (fst s.2). exact (divides_fcard_subgroup (op := op) (e := e) (inv := inv) P).
    - apply (snd s.2). exact (nat_divides_trans (nat_pow_divides_le p _ _ l) dN).
  Qed.

  Section Form.
    Context (P : A -> Type) `{!IsSubgroup op e inv P} `{!Finite (subgroup_carrier P)}
      (sP : IsSylow p P).

    Local Instance decidable_P (x : A) : Decidable (P x)
      := decidable_subgroup (op := op) (e := e) (inv := inv) P x.

    Definition sylow_bool : SylowSet.
    Proof.
      exists (bool_of P). split.
      - exact (issubgroup_iff op e inv P _ (fun x => (snd (bool_of_iff P x), fst (bool_of_iff P x)))).
      - refine (fcard_equiv' (equiv_functor_sigma_id
                                (fun x => equiv_iff_hprop_uncurried (bool_of_iff P x))) @ _).
        exact (fst sP.2 @ ap (nat_pow p) (issylow_exponent P sP)).
    Defined. (* data: its value is computed with *)

    Example sylow_bool_apply (x : A) : sylow_bool.1 x = bool_of P x := idpath.

    Lemma sylow_bool_iff (x : A) : bool_pred sylow_bool.1 x <-> P x.
    Proof. exact (bool_of_iff P x). Qed.
  End Form.
End SylowSet.
