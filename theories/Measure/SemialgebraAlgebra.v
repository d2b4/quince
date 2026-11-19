(** The algebra of sets a semialgebra generates. For a family [C] of
    subsets, [finite_disjoint_unions C] holds the unions of finitely
    many disjoint members, each written as a disjoint sequence of
    members that is [⊥] from some index on. Two such sequences are
    joined end to end by Hierarchy/SeqApp's [seq_app]. For a semialgebra holding [⊥], the
    finite disjoint unions are closed under disjoint joins, meets and
    complements, so they form an algebra of sets
    ([issetalgebra_finite_disjoint_unions]) holding every member
    ([finite_disjoint_unions_member]).

    Original, following Durrett, *Probability: Theory and Examples*
    (5th edition, version of 11 January 2019), section 1.1, Lemma 1.1.7,
    p. 4: if [S] is a semialgebra, the finite disjoint unions of sets in
    [S] form an algebra. Durrett's proof takes [A ∩ B] as the disjoint
    union of the [Sᵢ ∩ Tⱼ] and a complement as the meet of the
    complements of the pieces, by induction; here the meet is the
    disjoint union over [j] of [A ∩ Tⱼ], and the complement goes by
    induction along [union_upto]. Durrett's semialgebra need not hold
    [∅]; here it does, since each piece of a split, [⊥] included, is a
    member.

    Contents:
    1. Finite disjoint unions
    2. Joins, meets and complements
    3. The algebra of finite disjoint unions

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Subsets SeqApp.
From Quince.Measure Require Import FiniteMeasure SetAlgebra SetSemialgebra.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Finite disjoint unions *)

(** [D] is a disjoint sequence of members of [C], [⊥] from [N] on, with union [U]. *)
Definition IsFiniteUnion {X : Type} (C : (X -> HProp) -> Type) (U : X -> HProp)
  (N : nat) (D : nat -> X -> HProp) : Type
  := ((forall n, C (D n)) * Disjoint D * (forall n, (N <= n)%nat -> D n = ⊥)
      * (forall x, sup D x <-> U x))%type.

(** Durrett's [S̄]: the unions of finitely many disjoint members of [C]. *)
Definition finite_disjoint_unions {X : Type} (C : (X -> HProp) -> Type) (U : X -> HProp) : Type
  := merely {N : nat & {D : nat -> X -> HProp & IsFiniteUnion C U N D}}.

(** The empty sequence of all subsets has union [⊥]. *)
Example isfiniteunion_empty {X : Type}
  : IsFiniteUnion (fun _ : X -> HProp => Unit) ⊥ 0 (fun _ => ⊥).
Proof.
  refine (fun _ => tt, _, fun _ _ => idpath, _).
  - intros m n x [].
  - intro x. split; [intro w; strip_truncations; exact w.2 | intros []].
Defined. (* data: the empty sequence's pieces *)

Example finite_disjoint_unions_bot {X : Type}
  : finite_disjoint_unions (fun _ : X -> HProp => Unit) ⊥
  := tr (0%nat; (fun _ => ⊥; isfiniteunion_empty)).

Section FiniteUnions.

  Context {X : Type} (C : (X -> HProp) -> Type) `{!IsSetSemialgebra C}
    (b : C ⊥).

  Local Notation fdu := (finite_disjoint_unions C).

  Lemma fdu_ext (U V : X -> HProp) (h : forall x, U x <-> V x) (fU : fdu U) : fdu V.
  Proof.
    strip_truncations. destruct fU as [N [D [[[sD dD] zD] eD]]].
    exact (tr (N; (D; (sD, dD, zD, fun x => iff_compose (eD x) (h x))))).
  Qed.

  Lemma fdu_bot : fdu ⊥.
  Proof.
    refine (tr (0%nat; (fun _ => ⊥; (fun _ => b, _, fun _ _ => idpath, _)))).
    - intros m n x [].
    - intro x. split; [intro w; strip_truncations; exact w.2 | intros []].
  Qed.

  (** A member is one piece followed by [⊥]. *)
  Lemma fdu_member (U : X -> HProp) (sU : C U) : fdu U.
  Proof.
    refine (tr (1%nat; (seq_app 1 (fun _ => U) (fun _ => ⊥); (_, _, _, _)))).
    - intros [| n]; [exact sU | exact b].
    - intros [| m] [| n] x u v; [reflexivity | destruct v | destruct u | destruct u].
    - intros [| n] l; [destruct (not_lt_zero_r _ l) | reflexivity].
    - intro x. split.
      + intro w. strip_truncations. destruct w as [[| n] w]; [exact w | destruct w].
      + intro u. exact (tr (0%nat; u)).
  Qed.

  (** A split of [U \ V] into finitely many members is a finite disjoint union. *)
  Lemma fdu_of_split (U V W : X -> HProp) (N : nat) (D : nat -> X -> HProp)
    (s : IsFiniteSplit C U V N D) (h : forall x, (U x * ~ V x)%type <-> W x)
    : fdu W.
  Proof.
    destruct s as [[[sD dD] eD] zD].
    exact (tr (N; (D; (sD, dD, zD, fun x => iff_compose (eD x) (h x))))).
  Qed.

  (** Two finite disjoint unions with disjoint unions joined end to end. *)
  Lemma isfiniteunion_app (U V : X -> HProp) (N M : nat) (D E : nat -> X -> HProp)
    (fD : IsFiniteUnion C U N D) (fE : IsFiniteUnion C V M E)
    (d : forall x, U x -> V x -> Empty)
    : IsFiniteUnion C (U ⊔ V) (N + M) (seq_app N D E).
  Proof.
    destruct fD as [[[sD dD] zD] eD], fE as [[[sE dE] zE] eE].
    refine (_, _, _, _).
    - intro k. destruct (seq_app_cases N D E k) as [[_ p] | [j [_ p]]]; rewrite p; [exact (sD k) | exact (sE j)].
    - intros k l x u v.
      destruct (seq_app_cases N D E k) as [[_ p] | [j [q p]]], (seq_app_cases N D E l) as [[_ p'] | [j' [q' p']]];
        rewrite p in u; rewrite p' in v.
      + exact (dD k l x u v).
      + destruct (d x (fst (eD x) (tr (k; u))) (fst (eE x) (tr (j'; v)))).
      + destruct (d x (fst (eD x) (tr (l; v))) (fst (eE x) (tr (j; u)))).
      + exact (q^ @ ap (fun i => (N + i)%nat) (dE j j' x u v) @ q').
    - intros k l. destruct (seq_app_cases N D E k) as [[l' _] | [j [q p]]].
      + destruct (lt_irrefl _ (leq_trans l' (leq_trans (leq_add_r N M) l))).
      + refine (p @ zE j _). destruct q. exact (leq_reflects_add_l N l).
    - intro x. split.
      + intro w. strip_truncations. destruct w as [k w].
        destruct (seq_app_cases N D E k) as [[_ p] | [j [_ p]]]; rewrite p in w.
        * exact (tr (inl (fst (eD x) (tr (k; w))))).
        * exact (tr (inr (fst (eE x) (tr (j; w))))).
      + intro w. strip_truncations. destruct w as [u | v].
        * pose proof (snd (eD x) u) as w. strip_truncations. destruct w as [k w].
          destruct (leq_dichotomy N k) as [l | l].
          -- rewrite (zD k l) in w. destruct w.
          -- exact (tr (k; transport (fun W : X -> HProp => W x) (seq_app_left N D E k l)^ w)).
        * pose proof (snd (eE x) v) as w. strip_truncations. destruct w as [j w].
          exact (tr ((N + j)%nat; transport (fun W : X -> HProp => W x) (seq_app_right N D E j)^ w)).
  Qed.

  (** * 2. Joins, meets and complements *)

  Lemma fdu_join_disjoint (U V : X -> HProp) (d : forall x, U x -> V x -> Empty)
    (fU : fdu U) (fV : fdu V)
    : fdu (U ⊔ V).
  Proof.
    strip_truncations. destruct fU as [N [D fD]], fV as [M [E fE]].
    exact (tr ((N + M)%nat; (seq_app N D E; isfiniteunion_app U V N M D E fD fE d))).
  Qed.

  (** The union of a disjoint sequence of finite disjoint unions, [⊥] from [N] on. *)
  Lemma fdu_sup (N : nat) : forall (F : nat -> X -> HProp) (fF : forall j, fdu (F j))
    (dF : Disjoint F) (zF : forall n, (N <= n)%nat -> F n = ⊥), fdu (sup F).
  Proof.
    induction N as [| N IH]; intros F fF dF zF.
    - refine (fdu_ext ⊥ _ _ fdu_bot). intro x. split; [intros [] |].
      intro w. strip_truncations. destruct w as [n w]. rewrite (zF n (leq_zero_l n)) in w. destruct w.
    - refine (fdu_ext (F 0%nat ⊔ sup (fun n => F (S n))) _ _ _).
      + intro x. split.
        * intro w. strip_truncations. destruct w as [w | w]; [exact (tr (0%nat; w)) |].
          strip_truncations. exact (tr (S w.1; w.2)).
        * intro w. strip_truncations. destruct w as [[| n] w]; [exact (tr (inl w)) |].
          exact (tr (inr (tr (n; w)))).
      + refine (fdu_join_disjoint _ _ _ (fF 0%nat) (IH _ (fun n => fF (S n)) _ _)).
        * intros x u w. strip_truncations. destruct w as [n w].
          destruct (neq_nat_zero_succ n (dF _ _ x u w)).
        * intros m n x u v. exact (path_nat_succ _ _ (dF _ _ x u v)).
        * intros n l. exact (zF (S n) (leq_succ l)).
  Qed.

  Lemma fdu_meet_member (U V : X -> HProp) (fU : fdu U) (sV : C V) : fdu (U ⊓ V).
  Proof.
    strip_truncations. destruct fU as [N [D [[[sD dD] zD] eD]]].
    refine (tr (N; (fun n => D n ⊓ V; (fun n => setsemialg_meet _ _ (sD n) sV, _, _, _)))).
    - exact (fun m n x u v => dD m n x (fst u) (fst v)).
    - intros n l. rewrite (zD n l). apply path_subset; [intros x w; exact (fst w) | intros x []].
    - intro x. split.
      + intro w. strip_truncations. destruct w as [n [u v]]. exact (fst (eD x) (tr (n; u)), v).
      + intros [u v]. pose proof (snd (eD x) u) as w. strip_truncations. exact (tr (w.1; (w.2, v))).
  Qed.

  (** Durrett: [A ∩ B] is the disjoint union of the [A ∩ Tⱼ]. *)
  Lemma fdu_meet (U V : X -> HProp) (fU : fdu U) (fV : fdu V) : fdu (U ⊓ V).
  Proof.
    refine (Trunc_rec _ fV). intros [M [E [[[sE dE] zE] eE]]].
    refine (fdu_ext (sup (fun j => U ⊓ E j)) _ _ (fdu_sup M _ (fun j => fdu_meet_member U (E j) fU (sE j)) _ _)).
    - intro x. split.
      + intro w. strip_truncations. destruct w as [j [u e]]. exact (u, fst (eE x) (tr (j; e))).
      + intros [u v]. pose proof (snd (eE x) v) as w. strip_truncations. exact (tr (w.1; (u, w.2))).
    - exact (fun m n x u v => dE m n x (snd u) (snd v)).
    - intros n l. rewrite (zE n l). apply path_subset; [intros x w; exact (snd w) | intros x []].
  Qed.

  (** The complement of a member, by the semialgebra's split of [⊤ \ U]. *)
  Lemma fdu_complement_member (U : X -> HProp) (sU : C U) : fdu (complement U).
  Proof.
    pose proof (setsemialg_compl U sU) as w. strip_truncations. destruct w as [N [D s]].
    exact (fdu_of_split ⊤ U _ N D s (fun x => (snd, fun nu => (tt, nu)))).
  Qed.

  (** Durrett: the complement of [+ᵢ Sᵢ] is the meet of the complements, by induction. *)
  Lemma fdu_complement_sup (N : nat) : forall (D : nat -> X -> HProp) (sD : forall n, C (D n))
    (zD : forall n, (N <= n)%nat -> D n = ⊥), fdu (complement (sup D)).
  Proof.
    induction N as [| N IH]; intros D sD zD.
    - refine (fdu_ext (complement ⊥) _ _ (fdu_complement_member ⊥ b)). intro x. split.
      + intros _ w. strip_truncations. destruct w as [n w]. rewrite (zD n (leq_zero_l n)) in w. destruct w.
      + intros _ [].
    - refine (fdu_ext (complement (D 0%nat) ⊓ complement (sup (fun n => D (S n)))) _ _ _).
      + intro x. split.
        * intros [u v] w. strip_truncations. destruct w as [[| n] w]; [exact (u w) | exact (v (tr (n; w)))].
        * intro u. refine (fun w => u (tr (0%nat; w)), _). intro w. strip_truncations. exact (u (tr (S w.1; w.2))).
      + exact (fdu_meet _ _ (fdu_complement_member _ (sD 0%nat))
                 (IH _ (fun n => sD (S n)) (fun n l => zD (S n) (leq_succ l)))).
  Qed.

  Lemma fdu_complement (U V : X -> HProp) (fU : fdu U) (h : forall x, V x <-> ~ U x)
    : fdu V.
  Proof.
    strip_truncations. destruct fU as [N [D [[[sD dD] zD] eD]]].
    refine (fdu_ext _ _ _ (fdu_complement_sup N D sD zD)). intro x. split.
    - intro nw. apply (snd (h x)). exact (fun u => nw (snd (eD x) u)).
    - intros v w. exact (fst (h x) v (fst (eD x) w)).
  Qed.

  (** * 3. The algebra of finite disjoint unions *)

  (** Durrett's Lemma 1.1.7: [U ∪ V] is the disjoint union of [U] and [V \ U]. *)
  Global Instance issetalgebra_finite_disjoint_unions
    : IsSetAlgebra (finite_disjoint_unions C).
  Proof.
    snapply Build_IsSetAlgebra.
    - exact _.
    - exact fdu_bot.
    - exact fdu_complement.
    - intros U V fU fV.
      refine (fdu_ext (U ⊔ (V ⊓ complement U)) _ _ _).
      + intro x. split.
        * intro w. strip_truncations. destruct w as [u | [v _]]; [exact (tr (inl u)) | exact (tr (inr v))].
        * intro w. destruct (LEM (U x) _) as [u | nu]; [exact (tr (inl u)) |].
          strip_truncations. destruct w as [u | v]; [destruct (nu u) | exact (tr (inr (v, nu)))].
      + refine (fdu_join_disjoint _ _ (fun x u w => snd w u) fU (fdu_meet V _ fV _)).
        exact (fdu_complement _ _ fU (fun x => (idmap, idmap))).
  Qed.

  Corollary finite_disjoint_unions_member (U : X -> HProp) (sU : C U)
    : finite_disjoint_unions C U.
  Proof. exact (fdu_member U sU). Qed.

End FiniteUnions.

End Classical.
