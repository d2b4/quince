(** The step of Sylow's first theorem. Let [H] be a subgroup of a finite
    group [G] with [pⁿ] elements, [p] prime, and let [pⁿ⁺¹] divide
    [|G|]. Acting on the cosets [G/H] by left multiplication, [H] fixes
    the coset [gH] exactly when [g] normalises [H], so the fixed cosets
    are the quotient group [N(H)/H]. As [H] is a [p]-group, [G/H] and its
    fixed points are congruent modulo [p], and [p] divides [|G/H|]; so
    [p] divides [|N(H)/H|]. Cauchy's theorem gives an element of order
    [p] there; the preimage in [N(H)] of the [p] powers it has, read in
    [G], is a subgroup of [pⁿ⁺¹] elements containing [H].

    Original. The statement and the proof plan are Mathlib's
    [Sylow.exists_subgroup_card_pow_succ], through
    [fixedPointsMulLeftCosetsEquivQuotient] and
    [prime_dvd_card_quotient_normalizer] (GroupTheory.Sylow); nothing is
    copied.

    Contents:
    1. A subgroup acting
    2. The fixed cosets are [N(H)/H]
    3. [p] divides the order of [N(H)/H]
    4. A subgroup of order [pⁿ⁺¹] above [H]

    Layer: Algebra.
    Dependencies: Subgroup, NormalSubgroup, NormalClosure, QuotientGroup,
    LeftCoset, Lagrange, GroupAction, OrbitStabiliser, OrbitCount,
    PGroup, Cauchy, PrimeCyclic, SubgroupLift, Normaliser; Combinatorics
    ClassCount; Hierarchy Operations, Notations, Monoid, Power,
    AlgebraStructures; HoTT Basics, Types, Truncations, Universes,
    Colimits.Quotient, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet Colimits.Quotient
  Spaces.Nat.Core Spaces.Finite.Finite.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Power AlgebraStructures.
From Quince.Combinatorics Require Import ClassCount.
From Quince.Algebra Require Import Subgroup NormalSubgroup NormalClosure QuotientGroup LeftCoset
  Lagrange GroupAction OrbitStabiliser OrbitCount PGroup Cauchy PrimeCyclic SubgroupLift Normaliser.

Local Open Scope nat_scope.

(** * 1. A subgroup acting *)

Section SubgroupAct.
  Context {A X : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (Q : A -> Type) `{!IsSubgroup op e inv Q} (act : A -> X -> X) `{!IsAction op e act}.

  (** The group of [Q] acting through [act]. *)
  Definition subgroup_act (u : subgroup_carrier Q) : X -> X := act u.1.

  (** Not an instance: with [action_set] it would send the search for
      [IsHSet X] round a loop, as [isaction_trivial] would. *)
  Definition isaction_subgroup_act : IsAction (subgroup_mul Q) (subgroup_one Q) subgroup_act.
  Proof.
    constructor.
    - exact (action_set (act := act)).
    - exact (action_unit act).
    - intros u v. exact (action_op act u.1 v.1).
  Defined. (* data: an instance whose fields are computed with *)

  Example subgroup_act_apply (u : subgroup_carrier Q) (x : X) : subgroup_act u x = act u.1 x
    := idpath.
End SubgroupAct.

(** A subgroup with [k] elements. *)
Definition subgroup_of_order {A : Type} (op : A -> A -> A) (e : A) (inv : A -> A) (k : nat) : Type
  := {K : A -> Type & {_ : IsSubgroup op e inv K
                       & {_ : Finite (subgroup_carrier K) & fcard (subgroup_carrier K) = k}}}.

Example subgroup_of_order_fcard {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {k : nat}
  (K : subgroup_of_order op e inv k) : @fcard (subgroup_carrier K.1) K.2.2.1 = k
  := K.2.2.2.

Section Extend.
  Context {ua : Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A} (H : A -> Type) `{!IsSubgroup op e inv H}
    `{!Finite (subgroup_carrier H)}.

  Local Notation C := (left_cosets (op := op) (inv := inv) H).
  Local Notation lc := (lcoset (op := op) (inv := inv) H).
  Local Notation NH := (normaliser (op := op) (inv := inv) H).
  Local Notation N := (subgroup_carrier NH).
  Local Notation R := (normaliser_restrict (op := op) (inv := inv) H).
  Local Notation Q := (quotient (op := subgroup_mul NH) (inv := subgroup_neg NH) R).
  Local Notation qc := (qclass (op := subgroup_mul NH) (inv := subgroup_neg NH) R).

  Local Instance decidable_H (x : A) : Decidable (H x)
    := decidable_subgroup (op := op) (e := e) (inv := inv) H x.

  Local Notation hact := (subgroup_act H (coset_act (e := e) H)).

  Local Instance isaction_hact : IsAction (subgroup_mul H) (subgroup_one H) hact
    := isaction_subgroup_act H (coset_act (e := e) H).

  Example hact_class (u : subgroup_carrier H) (x : A) : hact u (lc x) = lc (op u.1 x) := idpath.

  (** * 2. The fixed cosets are [N(H)/H] *)

  Definition fixed_of_normaliser : Q -> {c : C & fixed hact c}.
  Proof.
    srapply Quotient_rec.
    - intro u. refine (lc u.1; _). intros [h hh].
      apply lcoset_path.
      pose proof (snd (subgroup_inv NH u.1 u.2 (inv h)) (subgroup_inv H h hh)) as c.
      refine (transport H _ c). unfold conj_by. group_paths op e inv.
    - intros u w r. apply path_sigma_hprop. apply lcoset_path. exact r.
  Defined. (* data: its value is computed with *)

  Example fixed_of_normaliser_class (u : N) : (fixed_of_normaliser (qc u)).1 = lc u.1 := idpath.

  Theorem isequiv_fixed_of_normaliser : IsEquiv fixed_of_normaliser.
  Proof.
    apply isequiv_surj_emb.
    - apply BuildIsSurjection. intros [c f]. revert c f. srapply Quotient_ind_hprop. intros g f.
      assert (s : forall h, H h -> H (op (inv g) (op h g))).
      { intros h hh.
        pose proof (related_quotient_paths (coset (op := op) (inv := inv) H) _ _
                      (f (inv h; subgroup_inv H h hh))) as r.
        refine (transport H _ r). unfold coset. group_paths op e inv. }
      refine (tr (qc (g; normaliser_of_sub H g s); _)).
      exact (path_sigma_hprop (fixed_of_normaliser (qc (g; normaliser_of_sub H g s)))
               (class_of (coset H) g; f) idpath).
    - apply isembedding_isinj_hset. srapply Quotient_ind2_hprop. intros u w q.
      apply qglue. exact (related_quotient_paths (coset (op := op) (inv := inv) H) _ _ (ap pr1 q)).
  Qed.

  Definition equiv_fixed_normaliser : Q <~> {c : C & fixed hact c}
    := Build_Equiv _ _ fixed_of_normaliser isequiv_fixed_of_normaliser.

  (** * 3. [p] divides the order of [N(H)/H] *)

  Lemma fcard_restrict : fcard (subgroup_carrier R) = fcard (subgroup_carrier H).
  Proof.
    apply fcard_equiv'. srapply equiv_adjointify.
    - intro u. exact (u.1.1; u.2).
    - intro x. exact ((x.1; subgroup_normaliser H x.1 x.2); x.2).
    - intro x. reflexivity.
    - intro u. apply path_sigma_hprop. apply path_sigma_hprop. reflexivity.
  Qed.

  Context (p : Prime) (n : nat) (hH : fcard (subgroup_carrier H) = nat_pow p n)
    (d : (nat_pow p (S n) | fcard A)).

  Lemma prime_divides_index : (p | fcard C).
  Proof.
    destruct d as [s hs]. exists s.
    assert (l : 0 < nat_pow p n).
    { rewrite <- hH. exact (fcard_pos (e; subgroup_unit H)). }
    apply (isinj_nat_mul_r _ l).
    refine ((nat_mul_assoc _ _ _)^ @ hs @ lagrange H @ _).
    exact (ap (fun k => _ * k) hH).
  Qed.

  Lemma prime_divides_quotient : (p | fcard Q).
  Proof.
    pose proof (fst (pgroup_fixed_divides hact p (n; hH)) prime_divides_index) as f.
    refine (transport (fun k => (p | k)) _ f).
    exact (fcard_equiv' equiv_fixed_normaliser)^.
  Qed.

  (** * 4. A subgroup of order [pⁿ⁺¹] above [H] *)

  Theorem sylow_extend
    : merely {K : subgroup_of_order op e inv (nat_pow p (S n)) & forall x, H x -> K.1 x}.
  Proof.
    (* An element of order [p] in [N(H)/H], by Cauchy's theorem. *)
    pose proof (cauchy (A := Q) (op := qmul R) (e := qone R) (inv := qinv R) p p.2
                  prime_divides_quotient) as cc.
    strip_truncations. destruct cc as [c [cne cp]].
    assert (pm : {m : nat & S m = p}).
    { destruct p as [[|m] hp]. 1: exact (Empty_rec (not_isprime_zero hp)). exact (m; idpath). }
    destruct pm as [m pm].
    pose (cp' := ap (npow c) pm @ cp).
    pose (hp' := transport IsPrime pm^ p.2).
    pose (qm := qmul (op := subgroup_mul NH) (e := subgroup_one NH) (inv := subgroup_neg NH) R).
    pose (q1 := qone (op := subgroup_mul NH) (e := subgroup_one NH) (inv := subgroup_neg NH) R).
    pose (qi := qinv (op := subgroup_mul NH) (e := subgroup_one NH) (inv := subgroup_neg NH) R).
    (* Its powers, a subgroup of [p] elements. *)
    pose (S0 := powers (op := qm) (e := q1) c).
    pose (iS := issubgroup_powers (inv := qi) m c cp' : IsSubgroup qm q1 qi S0).
    pose (fS := finite_powers (inv := qi) m c cp' hp' cne : Finite (subgroup_carrier S0)).
    pose (dS := fun z => decidable_subgroup (op := qm) (e := q1) (inv := qi) S0 z).
    (* Their preimage in [N(H)], lifted to [G]. *)
    pose (K' := fun u : N => S0 (qc u)).
    pose (iK' := issubgroup_preimage (opB := qm) (eB := q1) (invB := qi) qc S0
                 : IsSubgroup (subgroup_mul NH) (subgroup_one NH) (subgroup_neg NH) K').
    pose (fK' := finite_sigma K' : Finite (subgroup_carrier K')).
    pose (K := lift_subgroup NH K').
    pose (iK := issubgroup_lift NH K' : IsSubgroup op e inv K).
    pose (fK := finite_lift_subgroup NH K' : Finite (subgroup_carrier K)).
    apply tr. srefine ((K; (iK; (fK; _))); _).
    - refine (fcard_lift_subgroup NH K' (fQ := fK') @ _).
      refine (fcard_preimage_qclass R S0 @ _).
      refine (ap011 nat_mul _ (fcard_restrict @ hH) @ ap (fun k => k * _) pm).
      refine (_ @ fcard_powers (inv := qi) m c cp' hp' cne).
      exact (ap (fun fY => @fcard _ fY) (path_ishprop _ _)).
    - intros x hx. exists (subgroup_normaliser H x hx).
      refine (transport S0 (qclass_normal R (x; subgroup_normaliser H x hx) hx)^ _).
      exact (powers_unit c).
  Qed.

End Extend.
