(** Finite groups have composition series. The size of a subgroup, as a
    map to [Bool], is the number of its elements, and a subgroup
    strictly inside another is strictly smaller. Inside a subgroup [t],
    a proper normal subgroup [u] lies in a maximal normal one: either no
    proper normal subgroup of [t] lies strictly above [u], and [u] is
    maximal normal, or one does, and it is larger, so the search ends
    within [|t|] steps. Every subgroup [t] other than the trivial one so
    has a maximal normal subgroup [s], which is smaller, and by
    induction on the size a series of maximal normal steps from the
    trivial subgroup to [s] extends to [t]. At [t] the whole group it is
    a composition series.

    The existence is mere: [Finite] gives an enumeration of the group
    only merely, so whether some subgroup lies strictly above [u] is
    decided only for the propositional truncation, and the series is
    found under it.

    Original. Mathlib states the existence for modules of finite length
    ([exists_compositionSeries_of_isNoetherian_isArtinian],
    RingTheory.FiniteLength); the statement here is the classical one
    for finite groups; nothing is copied.

    Contents:
    1. The size of a subgroup
    2. Maximal normal subgroups exist
    3. Composition series exist

    Layer: Algebra.
    Dependencies: Subgroup, NormalSubgroup, NormalClosure, SylowSet,
    SubgroupLattice, SubgroupNormalising, MaximalNormal,
    CompositionSeries, JordanHolderGroup, SubgroupFactor; Hierarchy
    Operations, Notations, Monoid, AlgebraStructures, FinSets;
    Combinatorics FiniteTypes, FiniteSumTypes; HoTT Basics, Types, Truncations,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid
  AlgebraStructures.
From Quince.Combinatorics Require Import FiniteTypes FiniteSumTypes.
From Quince.Algebra Require Import Subgroup NormalSubgroup NormalClosure SylowSet SubgroupLattice
  SubgroupNormalising MaximalNormal CompositionSeries JordanHolderGroup SubgroupFactor.

Local Open Scope nat_scope.
Local Open Scope type_scope.

Section CompositionExists.
  Context `{Funext} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A}.

  Local Notation SB := (@SubgroupBool A op e inv).

  (** * 1. The size of a subgroup *)

  Definition sb_size (s : SB) : nat := fcard {a : A & bool_pred s.1 a}.

  Example sb_size_top : sb_size subgroup_top = fcard A.
  Proof.
    apply fcard_equiv'. refine (equiv_adjointify pr1 (fun a => (a; idpath)) _ _).
    - intro a. reflexivity.
    - intros [a p]. apply path_sigma_hprop. reflexivity.
  Qed.

  (** A subgroup strictly inside another is smaller. *)
  Lemma sb_size_lt (s t : SB) (h : sb_sub s t) (n : s <> t) : sb_size s < sb_size t.
  Proof.
    pose (T := {a : A & bool_pred t.1 a}).
    pose (P := fun u : T => bool_pred s.1 u.1).
    assert (es : {u : T & P u} <~> {a : A & bool_pred s.1 a}).
    { refine (equiv_adjointify (fun u : {u : T & P u} => (u.1.1; u.2) : {a : A & bool_pred s.1 a})
                (fun v => ((v.1; h v.1 v.2); v.2)) _ _).
      - intros [a p]. reflexivity.
      - intros [[a p] q]. apply path_sigma_hprop. apply path_sigma_hprop. reflexivity. }
    assert (c : sb_size t = (sb_size s + fcard {u : T & ~ P u})%nat).
    { unfold sb_size. refine (fcard_equiv' (equiv_decidable_sum P) @ _).
      refine (fcard_sum _ _ @ _). exact (ap (fun k => (k + _)%nat) (fcard_equiv' es)). }
    rewrite c. pose proof (merely_equiv_fin {u : T & ~ P u}) as q. strip_truncations.
    revert q. generalize (fcard {u : T & ~ P u}). intros [|k] q.
    - elim n. apply path_subgroupbool; [exact h |].
      intros a ha. destruct (dec (bool_pred s.1 a)) as [p | p]; [exact p |].
      elim (q ((a; ha); p)).
    - rewrite nat_add_succ_r. exact _.
  Qed.

  Lemma sb_size_le (s t : SB) (h : sb_sub s t) : sb_size s <= sb_size t.
  Proof.
    destruct (dec (s = t)) as [p | p].
    - destruct p. reflexivity.
    - exact (leq_lt (sb_size_lt s t h p)).
  Qed.

  (** * 2. Maximal normal subgroups exist *)

  (** A proper normal subgroup of [t] strictly above [u]. *)
  Definition AboveNormal (u t : SB) : Type
    := {v : SB & IsNormalIn v t * sb_sub u v * (v <> u) * (v <> t)}.

  Global Instance finite_abovenormal (u t : SB) : Finite (AboveNormal u t).
  Proof. unfold AboveNormal. exact _. Defined. (* data: an instance computed with *)

  Lemma maximal_of_not_above (u t : SB) (hu : IsNormalIn u t) (nu : u <> t)
    (r : ~ merely (AboveNormal u t))
    : IsMaximalNormal u t.
  Proof.
    refine (hu, nu, _). intros v hv sv.
    destruct (dec (v = u)) as [p | p]; [exact (inl p) |].
    destruct (dec (v = t)) as [q | q]; [exact (inr q) |].
    elim (r (tr (v; (hv, sv, p, q)))).
  Qed.

  (** Every proper normal subgroup of [t] lies in a maximal normal one. *)
  Lemma maximal_above (t : SB) (n : nat) : forall u : SB, IsNormalIn u t -> u <> t
    -> sb_size t <= n + sb_size u -> merely {s : SB & IsMaximalNormal s t * sb_sub u s}.
  Proof.
    induction n as [|n IH]; intros u hu nu hs;
      (destruct (decidable_merely_finite (AboveNormal u t)) as [w | r];
       [| exact (tr (u; (maximal_of_not_above u t hu nu r, fun a ha => ha)))]);
      strip_truncations; destruct w as [v [[[hv sv] pv] qv]].
    - pose proof (sb_size_lt u v sv (fun p => pv p^)) as l1.
      pose proof (sb_size_le v t (fst hv)) as l2.
      elim (lt_irrefl (sb_size u) (leq_trans l1 (leq_trans l2 hs))).
    - pose proof (sb_size_lt u v sv (fun p => pv p^)) as l1.
      pose proof (leq_trans hs (transport (fun k => k <= n + sb_size v) (nat_add_succ_r n (sb_size u))
                                  (nat_add_l_monotone n l1))) as l2.
      pose proof (IH v hv qv l2) as w. strip_truncations. destruct w as [s [ms ss]].
      exact (tr (s; (ms, fun a ha => ss a (sv a ha)))).
  Qed.

  (** The trivial subgroup is normal in every subgroup. *)
  Lemma normalin_bot (t : SB) : IsNormalIn subgroup_bot t.
  Proof.
    split.
    - intros a ha. apply bool_of_iff in ha. rewrite ha. exact (subgroup_unit (bool_pred t.1)).
    - intros g hg k hk. apply bool_of_iff in hk. apply bool_of_iff. rewrite hk.
      unfold conj_by. group_paths op e inv.
  Qed.

  (** * 3. Composition series exist *)

  Lemma normalseries_exists (n : nat)
    : forall t : SB, sb_size t <= n -> merely (NormalSeries subgroup_bot t).
  Proof.
    induction n as [|n IH]; intros t ht;
      (destruct (dec (subgroup_bot = t)) as [p | p]; [destruct p; exact (tr (normalseries_nil _)) |]);
      pose proof (maximal_above t (sb_size t) subgroup_bot (normalin_bot t) p _) as w;
      strip_truncations; destruct w as [s [ms _]];
      pose proof (sb_size_lt s t (fst (fst (fst ms))) (snd (fst ms))) as l.
    - elim (not_lt_zero_r _ (leq_trans l ht)).
    - pose proof (IH s (leq_pred' (leq_trans l ht))) as w. strip_truncations. exact (tr (series_snoc s t w ms)).
  Qed.

  (** Every finite group merely has a composition series. *)
  Theorem compositionseries_exists : merely CompositionSeries.
  Proof. exact (normalseries_exists _ subgroup_top (leq_refl _)). Qed.

End CompositionExists.
