(** Suprema of subsets of the extended non-negative reals. Under
    excluded middle every predicate [P] on [[0, ∞]] has a least upper
    bound: [0] when [P] is empty, [∞] when the finite values of [P] are
    unbounded or [∞] satisfies [P], and otherwise the supremum in [R] of
    the values of [P], by the completeness of the reals. The proof is
    that of [sup_exists] in ExtendedSup with a predicate in place of the
    range of a sequence. The infimum of a sequence is the supremum of its
    lower bounds, and its lower limit the supremum of the infima of its
    tails.

    Original; Folland, *Real Analysis*, section 0.5 (suprema in the
    extended reals), for the statements.

    Contents:
    1. Suprema of predicates
    2. Suprema exist, under excluded middle
    3. Infima and lower limits of sequences

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Order Completeness.
From Quince.Measure Require Import ExtendedReal ExtendedSup.

Local Open Scope hierarchy_scope.

(** * 1. Suprema of predicates *)

Definition is_sup_set (P : ennreal -> Type) (s : ennreal) : Type
  := prod (forall a, P a -> a ≤ s) (forall t, (forall a, P a -> a ≤ t) -> s ≤ t).

Example is_sup_set_at (P : ennreal -> Type) (s : ennreal)
  : is_sup_set P s = prod (forall a, P a -> a ≤ s) (forall t, (forall a, P a -> a ≤ t) -> s ≤ t)
  := idpath.

Lemma sup_set_unique `{ua : Univalence} (P : ennreal -> Type) (s s' : ennreal) (h : is_sup_set P s)
  (h' : is_sup_set P s') : s = s'.
Proof. exact (antisymmetry _ _ _ (snd h s' (fst h')) (snd h' s (fst h))). Qed.

Global Instance ishprop_sup_set `{ua : Univalence} `{Funext} (P : ennreal -> Type)
  : IsHProp {s : ennreal & is_sup_set P s}.
Proof.
  apply hprop_allpath. intros [s h] [s' h'].
  refine (path_sigma_hprop (s; h) (s'; h') (sup_set_unique P s s' h h')).
Qed.

(** * 2. Suprema exist, under excluded middle *)

Section Exists.

  Theorem sup_set_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (P : ennreal -> Type) : {s : ennreal & is_sup_set P s}.
  Proof.
    destruct (LEM (merely {a : ennreal & P a}) _) as [ne | em].
    2:{ refine (0; (fun a p => _, fun t _ => zero_le t)). elim (em (tr (a; p))). }
    destruct (LEM (merely {b : R & forall a, P a -> below a b}) _) as [bd | nb].
    - strip_truncations. destruct bd as [b hb]. destruct ne as [a0 p0].
      pose (E := fun r : R => Build_HProp (merely {a : ennreal & (P a * value_is a r)%type})).
      pose (v0 := value_exists a0 b (hb a0 p0)).
      assert (bE : is_upper_bound E b).
      { intros r hr. strip_truncations. destruct hr as [a [pa v]].
        pose proof (hb a pa) as hba.
        destruct a as [x | []]; [| destruct v]. exact (transport (fun t => t ≤ b) v hba). }
      destruct (completeness E (tr (b; bE)) (tr (v0.1; tr (a0; (p0, v0.2))))) as [m [ub least]].
      pose (hm := Rle_trans _ _ _ (value_nonneg _ _ v0.2) (ub v0.1 (tr (a0; (p0, v0.2))))).
      refine (fin m hm; (fun a pa => _, fun t ht => _)).
      + exact (le_fin_of_values a b (hb a pa) m hm (fun r v => ub r (tr (a; (pa, v))))).
      + destruct t as [[y hy] | []]; [| exact tt].
        refine (least y (fun r hr => _)). strip_truncations. destruct hr as [a [pa v]].
        exact (value_le a y hy (ht a pa) r v).
    - refine (infty; (fun a _ => le_infty _, fun t ht => _)).
      destruct t as [[y hy] | []]; [| exact tt].
      elim (nb (tr (y; fun a pa => below_le a y hy (ht a pa)))).
  Qed.

  Definition sup_set `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (P : ennreal -> Type) : ennreal := (sup_set_exists P).1.

  Example sup_set_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (P : ennreal -> Type) : sup_set P = (sup_set_exists P).1 := idpath.

  Lemma le_sup_set `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (P : ennreal -> Type) (a : ennreal) (p : P a) : a ≤ sup_set P.
  Proof. exact (fst (sup_set_exists P).2 a p). Qed.

  Lemma sup_set_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (P : ennreal -> Type) (t : ennreal) (h : forall a, P a -> a ≤ t)
    : sup_set P ≤ t.
  Proof. exact (snd (sup_set_exists P).2 t h). Qed.

  Lemma sup_set_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext}
      (P Q : ennreal -> Type) (h : forall a, P a -> merely {b : ennreal & (Q b * (a ≤ b))%type})
    : sup_set P ≤ sup_set Q.
  Proof.
    apply sup_set_le. intros a pa. pose proof (h a pa) as hb. strip_truncations.
    destruct hb as [b [qb ab]]. exact (transitivity ab (le_sup_set Q b qb)).
  Qed.

  (** * 3. Infima and lower limits of sequences *)

  (** The infimum, as the supremum of the lower bounds. *)
  Definition inf_e `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (u : nat -> ennreal) : ennreal := sup_set (fun a => forall n, a ≤ u n).

  Example inf_e_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (u : nat -> ennreal) : inf_e u = sup_set (fun a => forall n, a ≤ u n)
    := idpath.

  Lemma inf_e_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (u : nat -> ennreal) (n : nat) : inf_e u ≤ u n.
  Proof. exact (sup_set_le _ _ (fun a h => h n)). Qed.

  Lemma le_inf_e `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (u : nat -> ennreal) (t : ennreal) (h : forall n, t ≤ u n) : t ≤ inf_e u.
  Proof. exact (le_sup_set _ t h). Qed.

  Lemma inf_e_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (u v : nat -> ennreal) (h : forall n, u n ≤ v n) : inf_e u ≤ inf_e v.
  Proof. exact (le_inf_e v _ (fun n => transitivity (inf_e_le u n) (h n))). Qed.

  Definition liminf_e `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (u : nat -> ennreal) : ennreal
    := sup_seq (fun n => inf_e (fun k => u (k + n)%nat)).

  Example liminf_e_at `{lem : ExcludedMiddle} `{ua : Univalence} `{H : Funext} (u : nat -> ennreal)
    : liminf_e u = sup_seq (fun n => inf_e (fun k => u (k + n)%nat)) := idpath.

End Exists.
