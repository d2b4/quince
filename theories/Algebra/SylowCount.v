(** Sylow's third theorem. Let [nₚ] be the number of Sylow [p]-subgroups
    of a finite group [G], counted in the finite set [SylowSet]. A Sylow
    subgroup [P] acts on them by conjugation; it fixes itself, and a
    Sylow subgroup [Q] it fixes is normalised by [P], so contains [P]
    ([SylowNormalising]) and, of the same order, is [P]. A [p]-group
    acting on a finite set fixes as many points as there are, modulo
    [p]; so [nₚ ≡ 1 (mod p)]. By Sylow's second theorem [G] acts
    transitively, so [nₚ] is the size of one orbit and divides [|G|],
    which is [|P|] times the index of [P]; [nₚ] being prime to [p] and
    [|P|] a power of [p], [nₚ] divides the index.

    Original. The statements are Mathlib's [card_sylow_modEq_one],
    [not_dvd_card_sylow] and [Sylow.card_dvd_index] (GroupTheory.Sylow),
    the last proved here by the orbit's size and [p] prime to [nₚ]
    rather than by the normaliser's index; nothing is copied.

    Contents:
    1. Dividing out a power of a prime
    2. The fixed points of a Sylow subgroup
    3. [nₚ ≡ 1 (mod p)]
    4. [nₚ] divides the index

    Layer: Algebra.
    Dependencies: Subgroup, NormalSubgroup, NormalClosure, LeftCoset,
    Lagrange, GroupAction, OrbitStabiliser, OrbitCount, PGroup, Sylow,
    SylowExtend, ConjugateSubgroup, Normaliser, SylowConjugate, SylowSet,
    SylowNormalising; Combinatorics ClassCount; Hierarchy Operations,
    Notations, Monoid, AlgebraStructures; HoTT Basics, Types,
    Truncations, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Finite.Finite.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Combinatorics Require Import ClassCount.
From Quince.Algebra Require Import Subgroup NormalSubgroup NormalClosure LeftCoset Lagrange
  GroupAction OrbitStabiliser OrbitCount PGroup Sylow ConjugateSubgroup Normaliser
  SylowExtend SylowConjugate SylowSet SylowNormalising.

Local Open Scope nat_scope.

(** * 1. Dividing out a power of a prime *)

Lemma divides_cancel_prime (p : Prime) (m c : nat) (nd : ~ (p | m)) (d : (m | c * p))
  : (m | c).
Proof.
  destruct d as [j hj].
  destruct (nat_divides_prime_l p j m (c; hj^)) as [[i hi]|dm].
  2: exact (Empty_rec (nd dm)).
  exists i. apply (isinj_nat_mul_r p (lt_zero_prime p)). cbn.
  refine (_ @ ap (fun k => k * m) hi @ hj).
  refine ((nat_mul_assoc _ _ _)^ @ ap (nat_mul i) (nat_mul_comm _ _) @ nat_mul_assoc _ _ _).
Qed.

Lemma divides_cancel_prime_pow (p : Prime) (m a n : nat) (nd : ~ (p | m))
  (d : (m | a * nat_pow p n)) : (m | a).
Proof.
  revert d. induction n as [|n IH]; intro d.
  - exact (transport (fun k => (m | k)) (nat_mul_one_r a) d).
  - apply IH, (divides_cancel_prime p m _ nd).
    refine (transport (fun k => (m | k)) _ d).
    refine (ap (nat_mul a) (nat_mul_comm _ _) @ nat_mul_assoc _ _ _).
Qed.

Example divides_cancel_prime_pow_6 : (3 | 2 * nat_pow 2 0 * 3) := (2; idpath).

(** The offset [k] of [n = 1 + k m] is unique for [m > 0]. *)
Lemma ishprop_offset (n m : nat) (hm : 0 < m) : IsHProp {k : nat & n = 1 + k * m}.
Proof.
  apply hprop_allpath. intros [k hk] [l hl]. apply path_sigma_hprop. cbn.
  exact (isinj_nat_mul_r m hm k l (ap nat_pred (hk^ @ hl))).
Qed.

(** Divisibility by a positive number is a proposition. *)
Lemma ishprop_divides_pos (m n : nat) (hm : 0 < m) : IsHProp (m | n).
Proof.
  apply hprop_allpath. intros [k hk] [l hl]. apply path_sigma_hprop. cbn.
  exact (isinj_nat_mul_r m hm k l (hk @ hl^)).
Qed.

Section SylowCount.
  Context {ua : Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A} (p : Prime).

  Local Notation S := (SylowSet (op := op) (e := e) (inv := inv) p).
  Local Notation cj := (sylow_conj (op := op) (e := e) (inv := inv) p).

  (** * 2. The fixed points of a Sylow subgroup *)

  Section Fixed.
    Context (P : A -> Type) `{!IsSubgroup op e inv P} `{!Finite (subgroup_carrier P)}
      (sP : IsSylow p P).

    Local Notation pact := (subgroup_act P cj).
    Local Notation sb := (sylow_bool p P sP).

    Local Instance isaction_pact : IsAction (subgroup_mul P) (subgroup_one P) pact
      := isaction_subgroup_act P cj.

    Lemma sylow_bool_fixed : fixed pact sb.
    Proof.
      intros [g pg]. apply path_sylowset. intro x. cbn.
      refine (iff_compose (sylow_bool_iff p P sP _) _).
      refine (iff_compose _ (iff_inverse (sylow_bool_iff p P sP x))). split; intro h.
      - refine (transport P _ (subgroup_op P _ _ (subgroup_op P _ _ pg h) (subgroup_inv P _ pg))).
        group_paths op e inv.
      - exact (subgroup_op P _ _ (subgroup_inv P _ pg) (subgroup_op P _ _ h pg)).
    Qed.

    Lemma fixed_sylow (s : S) (f : fixed pact s) : s = sb.
    Proof.
      pose proof (fst s.2) as iS.
      assert (nP : forall x, P x -> normaliser (op := op) (inv := inv) (bool_pred s.1) x).
      { intros x px y. pose proof (ap (fun t => t.1 y) (f (inv x; subgroup_inv P x px))) as h.
        cbn in h. unfold bool_pred, conj_by.
        refine (transport (fun c => c = true <-> s.1 y = true) (_ @ h)^ (idmap, idmap)).
        apply ap. group_paths op e inv. }
      pose proof (pgroup_normalising_le_sylow p (bool_pred s.1) (sylowset_issylow p s) P
                    (sP.1; fst sP.2) nP) as le.
      pose proof (fun y => decidable_subgroup (op := op) (e := e) (inv := inv) P y) as dP.
      apply path_sylowset. intro x.
      refine (iff_compose _ (iff_inverse (sylow_bool_iff p P sP x))). split.
      - refine (subset_fcard_eq (bool_pred s.1) P le _ x).
        refine (_ @ sylow_fcard_eq p _ P (sylowset_issylow p s) sP @ _);
          exact (ap (fun fY => @fcard _ fY) (path_ishprop _ _)).
      - exact (le x).
    Qed.
  End Fixed.

  Theorem sylow_count_congruence_at (P : A -> Type) `{!IsSubgroup op e inv P}
    `{!Finite (subgroup_carrier P)} (sP : IsSylow p P)
    : {k : nat & fcard S = 1 + k * p}.
  Proof.
    pose proof (isaction_subgroup_act P cj).
    destruct (pgroup_fixed_congruence (op := subgroup_mul P) (e := subgroup_one P)
                (inv := subgroup_neg P) (subgroup_act P cj) p (sP.1; fst sP.2)) as [k hk].
    exists k. refine (hk @ ap (fun n => n + k * p) _).
    match goal with |- fcard ?X = 1 => assert (c : Contr X) end.
    { srefine (Build_Contr _ (sylow_bool p P sP; sylow_bool_fixed P sP) _).
      intros [s f]. apply path_sigma_hprop. exact (fixed_sylow P sP s f)^. }
    exact (fcard_equiv' equiv_contr_unit).
  Qed.

  (** * 3. [nₚ ≡ 1 (mod p)] *)

  (** Sylow's third theorem, the congruence. *)
  Theorem sylow_count_mod : {k : nat & fcard S = 1 + k * p}.
  Proof.
    pose proof (ishprop_offset (fcard S) p (lt_zero_prime p)).
    pose proof (sylow_exists (op := op) (e := e) (inv := inv) p) as s. strip_truncations.
    destruct s as [P [iP [fP sP]]]. exact (sylow_count_congruence_at P sP).
  Qed.

  Corollary sylow_count_not_divides : ~ (p | fcard S).
  Proof.
    destruct sylow_count_mod as [k hk]. rewrite hk. intro d.
    pose proof (nat_divides_add_l p 1 (k * p) (nat_divides_mul_r' k p) d) as d1.
    pose proof (nat_divides_antisym p 1 d1 (nat_divides_one_l p)) as c.
    pose proof (gt_one_isprime (n := p)) as l. rewrite c in l. exact (lt_irrefl _ l).
  Qed.

  (** * 4. [nₚ] divides the index *)

  Lemma sylow_transitive (s t : S) : OrbitStabiliser.orbit cj s t.
  Proof.
    pose proof (fst s.2). pose proof (fst t.2).
    pose proof (sylow_conjugate p (bool_pred s.1) (sylowset_issylow p s) (bool_pred t.1)
                  (sylowset_issylow p t)) as c.
    strip_truncations. destruct c as [g h]. apply tr. exists g.
    apply path_sylowset. intro x. exact (iff_inverse (h x)).
  Qed.

  Theorem sylow_count_divides_order : (fcard S | fcard A).
  Proof.
    destruct sylow_count_mod as [k hk].
    pose proof (ishprop_divides_pos (fcard S) (fcard A) (transport (fun n => (0 < n)%nat) hk^ (leq_succ (leq_zero_l _)))).
    pose proof (sylow_exists (op := op) (e := e) (inv := inv) p) as s. strip_truncations.
    destruct s as [P [iP [fP sP]]].
    pose proof (fun t => contr_inhabited_hprop _ (sylow_transitive (sylow_bool p P sP) t)).
    refine (transport (fun k => (k | fcard A)) _ (orbit_card_divides cj (sylow_bool p P sP))).
    refine (orbit_card_class cj _ @ _).
    exact (fcard_equiv' (equiv_sigma_contr _)).
  Qed.

  (** Sylow's third theorem, the divisibility. *)
  Theorem sylow_count_divides_index (P : A -> Type) `{!IsSubgroup op e inv P}
    `{!Finite (subgroup_carrier P)} (sP : IsSylow p P)
    : (fcard S | index (op := op) (e := e) (inv := inv) P).
  Proof.
    apply (divides_cancel_prime_pow p _ _ sP.1 sylow_count_not_divides).
    rewrite <- (fst sP.2), <- (lagrange P). exact sylow_count_divides_order.
  Qed.
End SylowCount.
