(** Completeness of the Dedekind cuts, under [ExcludedMiddle]: a
    predicate [E] on cuts that is merely bounded above and merely
    inhabited has a least upper bound, the statement of
    Reals/Completeness for the model. A rational is below the bound
    when it is below some member of [E], and above it when some smaller
    rational is above every member. The two predicates quantify over
    cuts, one universe above the cuts' own predicates; excluded middle
    decides them to [Unit] or [Empty], which brings them back down
    without a resizing axiom. Locatedness of the bound also uses
    excluded middle.

    Original. The statement is the least upper bound property of
    Reals/Completeness, not a result of the HoTT Book: the Book's
    Dedekind completeness (first edition, section 11.2.3, Corollary
    11.2.16, p. 383) is the different statement that every real-valued
    Dedekind cut is given by a unique real, proved there without
    excluded middle. Deciding propositions to [Unit] or [Empty] follows
    the Book's remark (iii) on p. 377 (excluded middle makes Omega the
    booleans). The proof is written fresh.

    Contents:
    1. Deciding a proposition into the lowest universe
    2. Upper bounds and least upper bounds of predicates on cuts
    3. The least upper bound

    Layer: Numbers.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Numbers Require Import Rationals
 RationalsOrderedField RationalsTactic RationalsMinMax Linarith Cuts CutsOrder.
Local Open Scope hierarchy_scope.

Section Complete.

  Context `{ExcludedMiddle}.

  (** * 1. Deciding a proposition into the lowest universe *)

  Definition decide_prop (P : Type) `{IsHProp P} : HProp
    := Build_HProp (match LEM P _ with inl _ => Unit | inr _ => Empty end).

  Lemma decide_prop_in (P : Type) `{IsHProp P} : P -> decide_prop P.
  Proof.
    intro p. unfold decide_prop; cbn. destruct (LEM P _) as [_ | n]; [exact tt | exact (n p)].
  Qed.

  Lemma decide_prop_out (P : Type) `{IsHProp P} : decide_prop P -> P.
  Proof. unfold decide_prop; cbn. destruct (LEM P _) as [p | _]; [exact (fun _ => p) | exact Empty_rec]. Qed.

  (** * 2. Upper bounds and least upper bounds of predicates on cuts *)

  Definition is_upper_bound_cut (E : Cut -> HProp) (m : Cut) : Type
    := forall x : Cut, E x -> cut_le x m.

  Definition is_lub_cut (E : Cut -> HProp) (m : Cut) : Type
    := is_upper_bound_cut E m * (forall b : Cut, is_upper_bound_cut E b -> cut_le m b).

  (** * 3. The least upper bound *)

  Definition lub_lower (E : Cut -> HProp) (q : Q) : HProp
    := decide_prop (merely {x : Cut & prod (E x) (lower x q)}).

  Definition lub_upper (E : Cut -> HProp) (r : Q) : HProp
    := decide_prop (merely {s : Q & prod (s < r) (forall x : Cut, E x -> upper x s)}).

  Definition lub_cut (E : Cut -> HProp) (hb : merely {m : Cut & is_upper_bound_cut E m})
    (hi : merely {x : Cut & E x}) : Cut.
  Proof.
    snapply (Build_Cut (lub_lower E) (lub_upper E)).
    - refine (Trunc_rec _ hi). intros [x ex].
      refine (Trunc_functor (-1) _ (cut_lower_inhabited x)). intros [q l].
      exact (q; decide_prop_in _ (tr (x; (ex, l)))).
    - refine (Trunc_rec _ hb). intros [m hm].
      refine (Trunc_functor (-1) _ (cut_upper_inhabited m)). intros [s u].
      exists (s + 1). apply decide_prop_in. apply tr. exists s.
      refine (_, fun x ex => cut_le_upper x m s (hm x ex) u). linarith.
    - intro q. split.
      + intro h. refine (Trunc_rec _ (decide_prop_out _ h)). intros [x [ex l]].
        refine (Trunc_functor (-1) _ (fst (cut_lower_rounded x q) l)). intros [r [p l']].
        exact (r; (p, decide_prop_in _ (tr (x; (ex, l'))))).
      + intro h. refine (Trunc_rec _ h). intros [r [p h']].
        apply decide_prop_in. refine (Trunc_functor (-1) _ (decide_prop_out _ h')).
        intros [x [ex l]]. exact (x; (ex, lower_down x q r p l)).
    - intro r. split.
      + intro h. refine (Trunc_rec _ (decide_prop_out _ h)). intros [s [p hs]].
        apply tr. exists (Q_mid s r). split.
        { exact (Q_mid_lt_r _ _ p). }
        { exact (decide_prop_in _ (tr (s; (Q_mid_lt_l _ _ p, hs)))). }
      + intro h. refine (Trunc_rec _ h). intros [q [p h']].
        apply decide_prop_in. refine (Trunc_functor (-1) _ (decide_prop_out _ h')).
        intros [s [ps hs]]. exact (s; (Q_lt_trans _ _ _ ps p, hs)).
    - intros q hl hu.
      refine (Trunc_rec _ (decide_prop_out _ hl)). intros [x [ex l]].
      refine (Trunc_rec _ (decide_prop_out _ hu)). intros [s [p hs]].
      exact (Q_lt_irrefl q (Q_lt_trans _ _ _ (lower_lt_upper x q s l (hs x ex)) p)).
    - intros q r p. apply tr.
      destruct (LEM (merely {x : Cut & prod (E x) (lower x q)}) _) as [y | n].
      + left. exact (decide_prop_in _ y).
      + right. apply decide_prop_in. apply tr. exists (Q_mid q r).
        refine (Q_mid_lt_r _ _ p, fun x ex => _).
        refine (Trunc_rec _ (cut_located x q (Q_mid q r) (Q_mid_lt_l _ _ p))).
        intros [l | u]; [exact (Empty_rec (n (tr (x; (ex, l))))) | exact u].
  Defined. (* data: its value is computed with *)

  Theorem lub_cut_is_lub (E : Cut -> HProp) (hb : merely {m : Cut & is_upper_bound_cut E m})
    (hi : merely {x : Cut & E x}) : is_lub_cut E (lub_cut E hb hi).
  Proof.
    split.
    - intros x ex q l. exact (decide_prop_in _ (tr (x; (ex, l)))).
    - intros b hb' q l. refine (Trunc_rec _ (decide_prop_out _ l)). intros [x [ex l']].
      exact (hb' x ex q l').
  Qed.

  Theorem cut_completeness (E : Cut -> HProp)
    : merely {m : Cut & is_upper_bound_cut E m} -> merely {x : Cut & E x}
      -> {m : Cut & is_lub_cut E m}.
  Proof. intros hb hi. exact (lub_cut E hb hi; lub_cut_is_lub E hb hi). Qed.

  Example decide_prop_unit : decide_prop Unit := decide_prop_in Unit tt.

End Complete.
