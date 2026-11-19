(** Two-sided Dedekind cuts over the rationals: a pair of predicates
    [lower], [upper] : Q -> HProp, each merely inhabited, the lower one
    rounded downward and the upper one upward, disjoint, and located
    (for q < r, merely q is lower or r is upper). From these, the lower
    predicate is downward closed, the upper upward closed, and every
    lower bound lies strictly below every upper bound. Two cuts are
    equal when their predicates are logically equivalent
    ([path_cut], under [PropExt] and [Funext]), and cuts form a set. Every rational
    gives a cut ([Q_cut]).

    The cuts live one universe above their predicates; no resizing is
    used. They are a model of Reals/Axioms to be built in the rows of
    concept-map section 2 that follow, not a replacement for it: R
    itself stays an axiom, so nothing downstream changes. Neither the
    HoTT Book's Cauchy reals, a higher inductive-inductive type, nor a
    private inductive is used, and nothing is ported from UniMath.

    Original. The definition is the HoTT Book's (section 11.2,
    definition 11.2.1), cited for its statements only; the proofs are
    written fresh against Numbers/.

    Contents:
    1. The record [Cut]
    2. Closure and order of the predicates
    3. Paths between cuts
    4. Rational cuts

    Layer: Numbers.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Universes.HProp
  Universes.HSet.
From Quince.Hierarchy Require Export PropExt.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing
 RationalsOrderedField RationalsTactic.
Local Open Scope hierarchy_scope.

(** * 1. The record [Cut] *)

Record Cut := {
  lower : Q -> HProp ;
  upper : Q -> HProp ;
  cut_lower_inhabited : merely {q : Q & lower q} ;
  cut_upper_inhabited : merely {r : Q & upper r} ;
  cut_lower_rounded : forall q : Q, lower q <-> merely {r : Q & prod (q < r) (lower r)} ;
  cut_upper_rounded : forall r : Q, upper r <-> merely {q : Q & prod (q < r) (upper q)} ;
  cut_disjoint : forall q : Q, lower q -> upper q -> Empty ;
  cut_located : forall q r : Q, q < r -> merely (lower q + upper r) }.

(** * 2. Closure and order of the predicates *)

Lemma lower_down (x : Cut) (q r : Q) : q < r -> lower x r -> lower x q.
Proof. intros p l. exact (snd (cut_lower_rounded x q) (tr (r; (p, l)))). Qed.

Lemma upper_up (x : Cut) (q r : Q) : q < r -> upper x q -> upper x r.
Proof. intros p u. exact (snd (cut_upper_rounded x r) (tr (q; (p, u)))). Qed.

Lemma lower_lt_upper (x : Cut) (q r : Q) : lower x q -> upper x r -> q < r.
Proof.
  intros l u. destruct (Q_trichotomy q r) as [[p | e] | p].
  - exact p.
  - destruct e. exact (Empty_rec (cut_disjoint x q l u)).
  - exact (Empty_rec (cut_disjoint x r (lower_down x r q p l) u)).
Qed.

(** * 3. Paths between cuts *)

Section Paths.

  Context `{PropExt} `{Funext}.

  Lemma path_cut (x y : Cut)
    : (forall q, lower x q <-> lower y q) -> (forall q, upper x q <-> upper y q) -> x = y.
  Proof.
    intros hl hu.
    destruct x as [L U a b c d e f], y as [L' U' a' b' c' d' e' f']; cbn in *.
    assert (pL : L = L').
    { apply path_forall. intro q. exact (path_iff_propext (fst (hl q)) (snd (hl q))). }
    assert (pU : U = U').
    { apply path_forall. intro q. exact (path_iff_propext (fst (hu q)) (snd (hu q))). }
    destruct pL, pU.
    destruct (path_ishprop a a'), (path_ishprop b b'), (path_ishprop c c'),
      (path_ishprop d d'), (path_ishprop e e'), (path_ishprop f f').
    reflexivity.
  Qed.

  Definition issig_cut
    : {L : Q -> HProp & {U : Q -> HProp & {_ : merely {q : Q & L q}
       & {_ : merely {r : Q & U r}
       & {_ : forall q : Q, L q <-> merely {r : Q & prod (q < r) (L r)}
       & {_ : forall r : Q, U r <-> merely {q : Q & prod (q < r) (U q)}
       & {_ : forall q : Q, L q -> U q -> Empty
       & forall q r : Q, q < r -> merely (L q + U r)}}}}}}} <~> Cut
    := ltac:(issig).

  (** The cuts form a set: logical equivalence of their predicates is a
      reflexive relation, a proposition, that implies equality (HoTT Book,
      lemma 7.2.2, which Coq-HoTT gives as [ishset_hrel_subpaths]). *)
  Global Instance ishset_cut : IsHSet Cut.
  Proof.
    refine (@ishset_hrel_subpaths Cut (fun x y : Cut =>
      prod (forall q, lower x q <-> lower y q) (forall q, upper x q <-> upper y q)) _ _ _).
    - intro z. exact (fun q => (idmap, idmap), fun q => (idmap, idmap)).
    - intros z w [hl hu]. exact (path_cut z w hl hu).
  Qed.

End Paths.

(** * 4. Rational cuts *)

Lemma Q_lt_minus_one (q : Q) : q + neg 1 < q.
Proof.
  refine (transport (fun w => q + neg 1 < w) (Q_plus_0_r q) _).
  exact (strict_ordered_ring_plus_lt_l q (neg 1) 0 idpath).
Qed.

Lemma Q_lt_plus_one (q : Q) : q < q + 1.
Proof.
  refine (transport (fun w => w < q + 1) (Q_plus_0_r q) _).
  exact (strict_ordered_ring_plus_lt_l q 0 1 idpath).
Qed.

Definition Q_cut (q : Q) : Cut.
Proof.
  srapply (Build_Cut (fun s => Build_HProp (s < q)) (fun s => Build_HProp (q < s))); cbn.
  - apply tr. exists (q + neg 1). exact (Q_lt_minus_one q).
  - apply tr. exists (q + 1). exact (Q_lt_plus_one q).
  - intro s. split.
    + intro p. apply tr. exists (Q_mid s q). exact (Q_mid_lt_l s q p, Q_mid_lt_r s q p).
    + intro h. refine (Trunc_rec _ h). intros [r [p p']]. exact (Q_lt_trans _ _ _ p p').
  - intro r. split.
    + intro p. apply tr. exists (Q_mid q r). exact (Q_mid_lt_r q r p, Q_mid_lt_l q r p).
    + intro h. refine (Trunc_rec _ h). intros [s [p p']]. exact (Q_lt_trans _ _ _ p' p).
  - intros s p p'. exact (Q_lt_irrefl s (Q_lt_trans _ _ _ p p')).
  - intros s r p. apply tr. destruct (Q_trichotomy s q) as [[l | e] | g].
    + exact (inl l).
    + destruct e. exact (inr p).
    + exact (inr (Q_lt_trans _ _ _ g p)).
Defined. (* data: its value is computed with *)

Example Q_cut_lower_zero : lower (Q_cut 1) 0 := idpath.

Example Q_cut_upper_zero : upper (Q_cut 0) 1 := idpath.

Lemma Q_cut_lower_lt_upper (q s r : Q) : lower (Q_cut q) s -> upper (Q_cut q) r -> s < r.
Proof. exact (lower_lt_upper (Q_cut q) s r). Qed.
