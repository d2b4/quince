(** Submodules of a submodule. For a submodule [N] of a left module
    [M], under Univalence, a submodule [S] of the module [N] gives the
    submodule [submodule_push S] of [M] below [N], of the elements of [N] that lie
    in [S], and a submodule [P] of [M] restricts to [N]. The two are
    inverse between the submodules of [N] and those of [M] below [N]
    ([restrict_push], [push_restrict]), so covering steps pass both
    ways ([covers_push], [covers_restrict]) and a series of covering
    steps in [N] from zero to the whole of [N] becomes one in [M] from
    zero to [N] ([push_series]).

    Original; Mathlib reaches these through [Submodule.map] and
    [Submodule.comap] along [Submodule.subtype], as in
    [isFiniteLength_of_exists_compositionSeries]
    (RingTheory/FiniteLength.lean, at commit [56a00585]); nothing is
    copied.

    Contents:
    1. Pushing and restricting
    2. Covering steps
    3. Series

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Orders Lattice
  LatticeOfOrder.
From Quince.Algebra Require Import Subgroup Module ModuleHom Submodule SubmoduleLattice
  CompositionSeries ModuleCompositionExists.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.

#[local] Instance issubmodule_sm_pr1 {R : Type} `{IsRing R} {M : Type}
  `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M} (P : Submodules (R := R) (M := M))
  : IsSubmodule (R := R) P.1 := P.2.

Section SubmoduleRestrict.
  Context `{Univalence} {R : Type} `{IsRing R} {M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
    `{!IsLeftModule R M}.

  Local Notation SM := (Submodules (R := R) (M := M)).

  Context (N : SM).

  Local Notation C := (submodule_carrier N.1).
  Local Notation SC := (Submodules (R := R) (M := C)).

  (** * 1. Pushing and restricting *)

  (** The elements of [N] lying in [S] are a submodule of [M]. *)
  Definition push_pred (S : SC) (m : M) : Type := {n : N.1 m & S.1 (m; n)}.

  Lemma push_any (S : SC) (m : M) (n : N.1 m) : S.1 (m; n) -> push_pred S m.
  Proof. intro s. exact (n; s). Qed.

  Lemma push_at (S : SC) (m : M) (n : N.1 m) : push_pred S m -> S.1 (m; n).
  Proof.
    intros [n' s]. refine (transport (fun k => S.1 (m; k)) _ s). apply path_ishprop.
  Qed.

  Global Instance issubmodule_push (S : SC) : IsSubmodule (R := R) (push_pred S).
  Proof.
    srapply issubmodule_criterion.
    - exact (push_any S _ _ (subgroup_unit S.1)).
    - intros m m' [n s] [n' s']. exact (push_any S _ _ (subgroup_op S.1 (m; n) (m'; n') s s')).
    - intros r m [n s]. exact (push_any S _ _ (submodule_scalar S.1 r (m; n) s)).
  Defined. (* data: an instance whose fields are computed with *)

  Definition submodule_push (S : SC) : SM := (push_pred S; issubmodule_push S).

  Example push_apply (S : SC) (m : M) : (submodule_push S).1 m = {n : N.1 m & S.1 (m; n)} := idpath.

  (** A submodule of [M] restricted to [N]. *)
  Definition submodule_restrict (P : SM) : SC
    := (fun u : C => P.1 u.1;
        issubmodule_preimage (R := R) (pr1 : C -> M) P.1).

  Example restrict_apply (P : SM) (u : C) : (submodule_restrict P).1 u = P.1 u.1 := idpath.

  Lemma push_below (S : SC) : submodule_push S ≤ N.
  Proof. intros m [n _]. exact n. Qed.

  Lemma push_le (S S' : SC) : S ≤ S' -> submodule_push S ≤ submodule_push S'.
  Proof. intros h m [n s]. exact (n; h _ s). Qed.

  Lemma restrict_le (P P' : SM) : P ≤ P' -> submodule_restrict P ≤ submodule_restrict P'.
  Proof. intros h u p. exact (h _ p). Qed.

  Lemma restrict_push (S : SC) : submodule_restrict (submodule_push S) = S.
  Proof.
    apply path_submodules. intros [m n]. split.
    - exact (push_at S m n).
    - exact (push_any S m n).
  Qed.

  Lemma push_restrict (P : SM) (h : P ≤ N) : submodule_push (submodule_restrict P) = P.
  Proof.
    apply path_submodules. intro m. split.
    - intros [n p]. exact p.
    - intro p. exact (h m p; p).
  Qed.

  Lemma push_zero : submodule_push submodules_zero = submodules_zero.
  Proof.
    apply path_submodules. intro m. split.
    - intros [n p]. exact (ap pr1 p).
    - intro p. destruct p^. refine (subgroup_unit N.1; _). apply path_sigma_hprop. reflexivity.
  Qed.

  Lemma push_whole : submodule_push submodules_whole = N.
  Proof.
    apply path_submodules. intro m. split.
    - intros [n _]. exact n.
    - intro n. exact (n; tt).
  Qed.

  Lemma restrict_self : submodule_restrict N = submodules_whole.
  Proof.
    apply path_submodules. intro u. split.
    - intros _. exact tt.
    - intros _. exact u.2.
  Qed.

  (** * 2. Covering steps *)

  Theorem covers_push (y t : SC)
    : SubmoduleCovers y t -> SubmoduleCovers (submodule_push y) (submodule_push t).
  Proof.
    intros [[hle hne] hmax]. refine (push_le y t hle, _, _).
    - intro p. apply hne. exact ((restrict_push y)^ @ ap submodule_restrict p @ restrict_push t).
    - intros z hyz hzt.
      assert (hz : submodule_push (submodule_restrict z) = z).
      { apply push_restrict. intros m zm. exact (push_below t m (hzt m zm)). }
      destruct (hmax (submodule_restrict z)
                  (fun u yu => hyz u.1 (push_any y u.1 u.2 yu))
                  (fun u zu => push_at t u.1 u.2 (hzt u.1 zu))) as [p | p].
      + left. exact (hz^ @ ap submodule_push p).
      + right. exact (hz^ @ ap submodule_push p).
  Qed.

  (** [N] covering [y]: the whole of [N] covers [y] restricted. *)
  Theorem covers_restrict (y : SM)
    : SubmoduleCovers y N -> SubmoduleCovers (submodule_restrict y) submodules_whole.
  Proof.
    intros [[hle hne] hmax].
    refine (submodules_whole_greatest _, _, _).
    - intro p. apply hne.
      exact ((push_restrict y hle)^ @ ap submodule_push p @ push_whole).
    - intros z hyz _.
      destruct (hmax (submodule_push z)
                  (fun m ym => (hle m ym; hyz (m; hle m ym) ym))
                  (push_below z)) as [p | p].
      + left. exact ((restrict_push z)^ @ ap submodule_restrict p).
      + right. exact ((restrict_push z)^ @ ap submodule_restrict p @ restrict_self).
  Qed.

  (** * 3. Series *)

  Fixpoint push_series_gen {b t : SC} (s : ModuleSeries (R := R) (M := C) b t)
    : ModuleSeries (R := R) (M := M) (submodule_push b) (submodule_push t)
    := match s with
       | series_nil => series_nil
       | series_snoc x y s' c
         => series_snoc (submodule_push x) (submodule_push y) (push_series_gen s')
              (covers_push x y c)
       end.

  (** A composition series of [N] is a series in [M] from zero to [N]. *)
  Definition push_series (s : ModuleCompositionSeries (R := R) (M := C))
    : ModuleSeries (R := R) (M := M) submodules_zero N
    := transport (fun b => ModuleSeries b N) push_zero
         (transport (fun t => ModuleSeries (submodule_push submodules_zero) t) push_whole
            (push_series_gen s)).

  Example push_series_gen_nil (b : SC)
    : push_series_gen (series_nil (M := SubmoduleCovers) (b := b)) = series_nil := idpath.

End SubmoduleRestrict.
