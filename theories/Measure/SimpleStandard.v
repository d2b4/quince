(** Simple functions as representations. Every simple function is the
    value of a measurable representation: with its values listed as
    [c k] for [k < n], take the subsets [first_set g c k] where the
    function is [c k] and no earlier [c j]; at each point exactly one of
    them holds, the first [k] with [g x = c k].

    Original; Folland, *Real Analysis*, section 2.1 (the standard
    representation of a simple function), for the statements.

    Contents:
    1. The first-value representation
    2. Simple functions as representations

    Layer: Measure.
    Dependencies: ExtendedArith, SimpleRep, SimpleIntegral, SimpleFunction,
    MeasurableReal, SigmaAlgebra, Borel, MeasurableMap, ExtendedReal,
    ExtendedSeries; Reals Axioms, Derived, Order, Inequalities, MinMax;
    Hierarchy Operations, Notations, Orders, HPropLattice, CompleteLattice,
    Subsets, List; HoTT Basics, Types, Truncations, ExcludedMiddle,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Operations Notations Orders
  HPropLattice CompleteLattice Subsets.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra Borel MeasurableMap ExtendedReal
  ExtendedSeries MeasurableReal SimpleFunction SimpleIntegral SimpleRep.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.

Section Standard.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}.

  (** * 1. The first-value representation *)

  (** Where [g] is [c k] and no earlier [c j]. *)
  Definition first_set (g : X -> R) (c : nat -> R) (k : nat) : X -> HProp
    := fun x => Build_HProp ((g x = c k) * (forall j, (j < k)%nat -> g x <> c j))%type.

  Example first_set_at (g : X -> R) (c : nat -> R) (k : nat) (x : X)
    : first_set g c k x = Build_HProp ((g x = c k) * (forall j, (j < k)%nat -> g x <> c j))%type
    := idpath.

  Fixpoint first_rep (g : X -> R) (c : nat -> R) (N : nat) : srep X
    := match N with
       | O => nil
       | S N => ((Rmax 0 (c N); Rmax_l 0 (c N)), first_set g c N) :: first_rep g c N
       end.

  Example first_rep_zero (g : X -> R) (c : nat -> R) : first_rep g c 0 = nil := idpath.

  Lemma lt_succ_cases (k N : nat) (p : (k < S N)%nat) : ((k < N)%nat + (k = N))%type.
  Proof.
    destruct (dec (k = N)) as [e | ne]; [exact (inr e) |]. left.
    destruct (fst neq_iff_lt_or_gt ne) as [l | g]; [exact l |].
    elim (lt_irrefl N (leq_trans g (equiv_leq_succ _ _ p))).
  Qed.

  Lemma first_rep_value (g : X -> R) (c : nat -> R) (hg : forall x, 0 ≤ g x) (N : nat) (x : X)
    : ((merely {k : nat & ((k < N)%nat * (g x = c k))%type} -> srep_value (first_rep g c N) x
                                                       = of_real (g x))
       * ((forall k, (k < N)%nat -> g x <> c k) -> srep_value (first_rep g c N) x = 0))%type.
  Proof.
    induction N as [| N [IH1 IH2]].
    - split; [| intros _; reflexivity].
      intros m. strip_truncations. destruct m as [k [lk _]]. elim (not_lt_zero_r k lk).
    - cbn [first_rep srep_value].
      destruct (LEM (merely {k : nat & ((k < N)%nat * (g x = c k))%type}) _) as [m | nm].
      + assert (nb : ~ first_set g c N x).
        { intros [_ w]. strip_truncations. destruct m as [k [lk e]]. exact (w k lk e). }
        rewrite (indicator_out _ x nb), ennreal_mult_zero_r, ennreal_plus_zero_l. split.
        * intros _. exact (IH1 m).
        * intros w. strip_truncations. destruct m as [k [lk e]].
          elim (w k (lt_succ_r lk) e).
      + assert (nm' : forall k, (k < N)%nat -> g x <> c k).
        { intros k lk e. exact (nm (tr (k; (lk, e)))). }
        rewrite (IH2 nm').
        destruct (LEM (g x = c N) _) as [e | ne].
        * rewrite (indicator_in _ x (e, nm')), ennreal_mult_one_r, ennreal_plus_zero_r. split.
          -- intros _. rewrite (of_real_fin _ (hg x)). apply path_fin.
             rewrite <- e. exact (Rmax_right _ _ (hg x)).
          -- intros w. elim (w N _ e).
        * rewrite (indicator_out _ x (fun w => ne (fst w))), ennreal_mult_zero_r,
            ennreal_plus_zero_l.
          split; [| intros _; reflexivity].
          intros m. strip_truncations. destruct m as [k [lk e]].
          destruct (lt_succ_cases k N lk) as [l | p].
          -- elim (nm' k l e).
          -- elim (ne (e @ ap c p)).
  Qed.

  (** * 2. Simple functions as representations *)

  Lemma measurable_real_eq (g : X -> R) `{!IsMeasurableMap g} (r : R)
    : is_measurable (fun x => Build_HProp (g x = r)).
  Proof.
    refine (measurable_ext (preimage g (ray_le r) ⊓ complement (level_lt g r)) _ _ _
              (measurable_meet _ _ (measurable_real_le g r)
                 (measurable_compl _ (measurable_real_lt g r)))).
    - intros x [le nlt]. change (g x ≤ r) in le. change (~ (g x < r)) in nlt.
      destruct (Rle_lt_dec r (g x)) as [l | l]; [exact (Rle_antisym _ _ le l) | elim (nlt l)].
    - intros x e. split.
      + change (g x ≤ r). rewrite e. exact (Rle_refl r).
      + intros lt. change (g x < r) in lt. rewrite e in lt. exact (Rlt_irrefl r lt).
  Qed.

  Lemma measurable_first_set (g : X -> R) `{!IsMeasurableMap g} (c : nat -> R) (k : nat)
    : is_measurable (first_set g c k).
  Proof.
    refine (measurable_ext ((fun x => Build_HProp (g x = c k))
                            ⊓ inf_seq (fun j x => Build_HProp ((j < k)%nat -> g x <> c j)))
              (first_set g c k) _ _ _).
    - intros x w. exact (fst w, snd w).
    - intros x w. exact (fst w, snd w).
    - apply (measurable_meet _ _ (measurable_real_eq g _)).
      apply measurable_inf_seq. intros j.
      destruct (dec (j < k)%nat) as [l | nl].
      + refine (measurable_ext (complement (fun x => Build_HProp (g x = c j))) _ _ _
                  (measurable_compl _ (measurable_real_eq g _))).
        * intros x ne _. exact ne.
        * intros x w. exact (w l).
      + exact (measurable_ext ⊤ _ (fun x _ l => Empty_rec (nl l)) (fun _ _ => tt)
                 measurable_top).
  Qed.

  Theorem simple_srep (g : X -> R) `{!IsSimple g}
    : merely {l : srep X & srep_measurable l * (forall x, srep_value l x = of_real (g x))}%type.
  Proof.
    pose proof (simple_finite (g := g)) as fin. strip_truncations. destruct fin as [n [c hc]].
    refine (tr (first_rep g c n; (_, fun x => fst (first_rep_value g c simple_nonneg n x) (hc x)))).
    clear hc. induction n as [| n IH]; [exact tt |].
    exact (measurable_first_set g c n, IH).
  Qed.

End Standard.
