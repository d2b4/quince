(** The Jordan–Hölder theorem for a Jordan–Hölder lattice with decidable
    equality: any two composition series from [b] to [t] are equivalent,
    and so have one length. The step: given a series [s] to [t] and [x]
    maximal in [t] above [b], there is a series [s'] to [x], one shorter,
    with [s] equivalent to [s'] followed by [x ⊏ t]. If the last step of
    [s] is [y ⊏ t] with [y = x], take the rest of [s]; otherwise [x ⊓ y]
    is maximal in [y] and in [x], the rest of [s] gives a series to
    [x ⊓ y] by induction, and the two last factors [(x ⊓ y, y)] and
    [(y, t)] trade places with [(x, t)] and [(x ⊓ y, x)] by the second
    isomorphisms [(x, x ⊔ y) ~ (x ⊓ y, y)]. The theorem follows by
    induction on the length, taking [x] the last step but one of the
    other series.

    Original. The statements and the proof plan are Mathlib's
    [CompositionSeries.exists_last_eq_snoc_equivalent] and
    [CompositionSeries.jordan_holder] (Order.JordanHolder), over the
    chains of [CompositionSeries]; nothing is copied.

    Contents:
    1. Shortening a series to a maximal element
    2. The Jordan–Hölder theorem

    Layer: Algebra.
    Dependencies: JordanHolderLattice, CompositionSeries; Hierarchy
    Operations, Notations, Lattice, LatticeOrder; HoTT Basics, Types,
    Spaces.Nat, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Lattice LatticeOrder.
From Quince.Algebra Require Import JordanHolderLattice CompositionSeries.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** [S n = 0] is empty. *)
Definition succ_ne_zero {n : nat} (h : S n = O) : Empty
  := transport (fun k : nat => match k with O => Empty | S _ => Unit end) h tt.

Section JordanHolder.
  Context {X : Type} `{Meet X, Join X} {M : X -> X -> Type} `{!IsJordanHolder X M}
    `{DecidablePaths X}.

  (** * 1. Shortening a series to a maximal element *)

  Lemma exists_snoc_equiv {b t : X} (s : Series M b t) (x : X) (hm : M x t) (hb : b ≤ x)
    : {s' : Series M b x & ((S (series_length s') = series_length s)
                          * PermIso M (factors s) ((x, t) :: factors s'))%type}.
  Proof.
    revert x hm hb. induction s as [|y t s IH m]; intros x hm hb.
    - apply Empty_rec. apply (jh_ne_of_maximal x b hm).
      exact (antisymm_lattice_le _ _ (jh_le_of_maximal x b hm) hb).
    - destruct (dec (y = x)) as [e|n].
      + destruct e. exists s. split.
        * reflexivity.
        * exact (permiso_refl _).
      + pose proof (jh_maximal_of_eq_inf x y t (fun e => n e^) hm m) as imxs.
        destruct (IH (x ⊓ y) imxs (meet_le_case _ _ _ hb (series_le s))) as [s' [hl hp]].
        pose proof (transport (fun z => M z x) (meet_comm y x)
                      (jh_maximal_of_eq_inf y x t n m hm)) as hmtx.
        exists (series_snoc (x ⊓ y) x s' hmtx). split.
        * exact (ap S hl).
        * refine (permiso_trans _ _ _ (permiso_cons _ _ _ _ (jhiso_refl _) hp) _).
          apply permiso_swap_iso.
          -- exact (transport (fun z => JHIso M (y, t) (z, x)) (meet_comm y x)
                      (jhiso_second_of_eq y x t m (jh_sup_eq y x t m hm n))).
          -- exact (jhiso_symm _ _ (jhiso_second_of_eq x y t hm
                                      (jh_sup_eq x y t hm m (fun e => n e^)))).
  Qed.

  (** * 2. The Jordan–Hölder theorem *)

  Lemma jordan_holder_length (n : nat) {b t : X} (s1 s2 : Series M b t)
    (hn : series_length s1 = n) : SeriesEquiv s1 s2.
  Proof.
    unfold SeriesEquiv. revert t s1 s2 hn. induction n as [|n IH]; intros t s1 s2 hn.
    - revert s2. destruct s1 as [|y t s1 m1]; intro s2.
      + rewrite (factors_loop s2 idpath). exact permiso_nil.
      + exact (Empty_rec (succ_ne_zero hn)).
    - revert s1 hn. destruct s2 as [|y2 t s2 m2]; intros s1 hn.
      + unfold series_length in hn. rewrite (factors_loop s1 idpath) in hn.
        exact (Empty_rec (succ_ne_zero hn^)).
      + destruct (exists_snoc_equiv s1 y2 m2 (series_le s2)) as [s' [hl hp]].
        pose proof (IH _ s' s2 (ap nat_pred (hl @ hn))) as h.
        exact (permiso_trans _ _ _ hp (permiso_cons _ _ _ _ (jhiso_refl _) h)).
  Qed.

  (** The Jordan–Hölder theorem. *)
  Theorem jordan_holder {b t : X} (s1 s2 : Series M b t) : SeriesEquiv s1 s2.
  Proof. exact (jordan_holder_length _ s1 s2 idpath). Qed.

  Corollary jordan_holder_length_eq {b t : X} (s1 s2 : Series M b t)
    : series_length s1 = series_length s2.
  Proof. exact (seriesequiv_length s1 s2 (jordan_holder s1 s2)). Qed.
End JordanHolder.

Example succ_ne_zero_type : (S O = O) -> Empty := succ_ne_zero.
