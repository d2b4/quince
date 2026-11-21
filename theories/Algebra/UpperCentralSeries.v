(** The centre and the upper central series. The centre is a normal
    subgroup, so, under Univalence, a group whose quotient by its centre
    is nilpotent is nilpotent. The upper central series [ζₙ] starts at
    the trivial subgroup, and [ζₙ₊₁] holds the [x] whose commutators
    [[x, y]] all lie in [ζₙ]; each term is a normal subgroup, the first
    is the centre, and each lies in the next. A group is nilpotent, its
    lower central series [γₙ] merely trivial at some [n], exactly when
    its upper central series merely reaches the whole group: if [γₘ₊₁]
    lies in [ζₖ] then [γₘ] lies in [ζₖ₊₁], and if [γₘ] lies in [ζₖ₊₁]
    then [γₘ₊₁] lies in [ζₖ], each by the definitions.

    Original. The statements are Mathlib's [upperCentralSeriesStep],
    [upperCentralSeries], [upperCentralSeries_one],
    [mem_upperCentralSeries_succ_iff], the successor step of
    [upperCentralSeries_mono], [nilpotent_iff_lowerCentralSeries] and
    [of_quotient_center_nilpotent] (GroupTheory.Nilpotent); nothing is
    copied, and the proofs are not Mathlib's, which go through
    ascending and descending central series. Mathlib defines
    [Group.IsNilpotent] by the upper central series and proves it
    equivalent to the lower; here [Nilpotent.IsNilpotent] is by the
    lower, so [nilpotent_iff_lowerCentralSeries] is read in reverse.
    Mathlib's terms are subgroups and characteristic; here they are
    normal subgroups, and characteristicity is not proved.

    Contents:
    1. The centre
    2. The upper central series
    3. Nilpotence by the upper central series

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import Commutator Subgroup NormalSubgroup NormalClosure QuotientGroup
  CommutatorSubgroup LowerCentralSeries Nilpotent ClassEquation.

Local Open Scope type_scope.

(** * 1. The centre *)

Section Centre.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  (** A conjugate of a central element is that element. *)
  Global Instance isnormal_centre `{Funext} : IsNormalSubgroup op e inv (centre (op := op)).
  Proof.
    srefine (Build_IsNormalSubgroup _ _ _).
    intros g n hn. refine (transport (centre (op := op)) _ hn).
    transitivity (op (op n g) (inv g)).
    - group_paths op e inv.
    - rewrite <- (hn g). group_paths op e inv.
  Qed.

  Theorem isnilpotent_of_quotient_centre `{Univalence}
    (s : IsNilpotent (qmul (op := op) (inv := inv) (centre (op := op)))
           (qone (op := op) (e := e) (inv := inv) (centre (op := op)))
           (qinv (op := op) (inv := inv) (centre (op := op))))
    : IsNilpotent op e inv.
  Proof. exact (isnilpotent_central_extension (centre (op := op)) (fun x hx => hx) s). Qed.
End Centre.

(** * 2. The upper central series *)

Section UpperCentralSeries.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Local Notation "[ x , y ]" := (commutator (op := op) (inv := inv) x y).

  Fixpoint upper_central_series (n : nat) : A -> Type
    := match n with
       | O => fun x => x = e
       | S n => fun x => forall y, upper_central_series n [x, y]
       end.

  Example upper_central_series_succ_unfold (n : nat) (x : A)
    : upper_central_series (S n) x = forall y, upper_central_series n [x, y]
    := idpath.

  Global Instance isnormal_upper_central_series `{Funext} (n : nat)
    : IsNormalSubgroup op e inv (upper_central_series n).
  Proof.
    induction n as [|n IH]; [exact _ |].
    snapply Build_IsNormalSubgroup.
    - snapply Build_IsSubgroup.
      + intro x. apply istrunc_forall.
      + intro y. cbn. rewrite commutator_unit_l. exact (subgroup_unit _).
      + intros x z hx hz y. cbn. rewrite commutator_op_l. refine (subgroup_op (e := e) (inv := inv) _ _ _ _ _).
        * exact (normal_conj _ x _ (hz y)).
        * exact (hx y).
      + intros x hx y. cbn.
        assert (p : [inv x, y] = op (inv x) (op (inv [x, y]) (inv (inv x)))).
        { unfold commutator. group_paths op e inv. }
        rewrite p. exact (normal_conj _ _ _ (subgroup_inv (e := e) _ _ (hx y))).
    - intros g x hx y. cbn.
      assert (p : [op g (op x (inv g)), y]
                  = op g (op [x, op (inv g) (op y g)] (inv g))).
      { unfold commutator. group_paths op e inv. }
      rewrite p. exact (normal_conj _ g _ (hx _)).
  Qed.

  Global Instance ishprop_upper_central_series `{Funext} (n : nat) (x : A)
    : IsHProp (upper_central_series n x)
    := subgroup_hprop x.

  (** The first term is the centre. *)
  Lemma upper_central_series_one (x : A) : upper_central_series 1 x <-> centre (op := op) x.
  Proof.
    split.
    - intros c y. symmetry.
      rewrite (op_commutator_swap (op := op) (e := e) (inv := inv) x y), (c y).
      group_paths op e inv.
    - intros c y. exact (commutator_commutes x y (c y)^).
  Qed.

  (** Each term lies in the next. *)
  Lemma upper_central_series_succ (n : nat) (x : A)
    : upper_central_series n x -> upper_central_series (S n) x.
  Proof.
    revert x. induction n as [|n IH]; intros x hx y.
    - cbn in *. rewrite hx. exact (commutator_unit_l y).
    - exact (IH _ (hx y)).
  Qed.
End UpperCentralSeries.

Arguments upper_central_series {A} op e inv n _.

Example upper_central_series_xorb : upper_central_series xorb false idmap 1 true
  := fun y => match y with true => idpath | false => idpath end.

(** * 3. Nilpotence by the upper central series *)

Section Nilpotence.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Local Notation γ := (lower_central_series op e inv).
  Local Notation ζ := (upper_central_series op e inv).

  Lemma upper_of_lower_succ (m k : nat) (h : forall x, γ (S m) x -> ζ k x) (x : A)
    : γ m x -> ζ (S k) x.
  Proof. intros hx y. exact (h _ (commutator_subgroup_in hx tt)). Qed.

  Lemma lower_succ_of_upper `{Funext} (m k : nat) (h : forall x, γ m x -> ζ (S k) x) (x : A)
    : γ (S m) x -> ζ k x.
  Proof.
    apply (commutator_subgroup_rec (ζ k)). intros y z hy _. exact (h y hy z).
  Qed.

  (** If [γₘ] lies in [ζₖ], [ζₘ₊ₖ] is the whole group. *)
  Lemma upper_whole_of_lower (m k : nat) (h : forall x, γ m x -> ζ k x) (x : A)
    : ζ (m + k)%nat x.
  Proof.
    revert k h x. induction m as [|m IH]; intros k h x.
    - exact (h x tt).
    - refine (transport (fun n => ζ n x) (nat_add_succ_r m k) _).
      exact (IH (S k) (upper_of_lower_succ m k h) x).
  Qed.

  (** If [ζₘ₊ₖ] is the whole group, [γₘ] lies in [ζₖ]. *)
  Lemma lower_in_upper `{Funext} (m k : nat) (h : forall x, ζ (m + k)%nat x) (x : A)
    : γ m x -> ζ k x.
  Proof.
    revert k h x. induction m as [|m IH]; intros k h x hx.
    - exact (h x).
    - refine (lower_succ_of_upper m k (IH (S k) _) x hx).
      intro y. exact (transport (fun n => ζ n y) (nat_add_succ_r m k)^ (h y)).
  Qed.

  Theorem isnilpotent_iff_upper_central_series `{Funext}
    : IsNilpotent op e inv <-> merely {n : nat & forall x, ζ n x}.
  Proof.
    split; intro s; strip_truncations; destruct s as [n hn]; apply tr; exists n.
    - intro x. exact (transport (fun k => ζ k x) (nat_add_zero_r n) (upper_whole_of_lower n 0 hn x)).
    - intros x hx. refine (lower_in_upper n 0 _ x hx).
      intro y. exact (transport (fun k => ζ k y) (nat_add_zero_r n)^ (hn y)).
  Qed.
End Nilpotence.
