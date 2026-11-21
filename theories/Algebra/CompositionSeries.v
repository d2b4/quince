(** Composition series in a Jordan–Hölder lattice. A series from [b] to
    [t] is built from [b] by steps [x ↦ y] with [x] maximal in [y], so a
    series ends where its type says; its factors are the intervals
    [(x, y)] of its steps, last first, and its length is their number.
    A series from [b] to [t] has [b ≤ t]. Two series are
    equivalent when their factors agree up to order and [JHIso], a
    permutation of factors in which each is replaced by an equivalent
    interval; equivalent series have one length. The permutation is
    [PermRel], lists equal up to order and any relation, which the
    factor groups of composition series use up to isomorphism.

    Original. The notions are Mathlib's [CompositionSeries] and
    [CompositionSeries.Equivalent] (Order.JordanHolder), a series as a
    chain built by [snoc] rather than a map from [Fin (n + 1)], and
    equivalence as an inductive permutation rather than a bijection of
    indices; nothing is copied.

    Contents:
    0. Lists equal up to order and a relation
    1. Series and their factors
    2. Permutations of factors up to [JHIso]
    3. Equivalent series

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Operations Notations Lattice
  LatticeOrder.
From Quince.Algebra Require Import JordanHolderLattice.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 0. Lists equal up to order and a relation *)

(** [l] and [l'] are equal up to a permutation in which each element is
    replaced by one [R]-related to it. Up to [JHIso] it relates the
    factors of equivalent series; up to an isomorphism of factor groups,
    the factors of composition series ([FactorSecondIso],
    [JordanHolderAnyGroup]). *)
Inductive PermRel {T : Type} (R : T -> T -> Type) : list T -> list T -> Type :=
| permrel_nil : PermRel R nil nil
| permrel_cons (a a' : T) (l l' : list T) : R a a' -> PermRel R l l' -> PermRel R (a :: l) (a' :: l')
| permrel_swap (a a' : T) (l : list T) : PermRel R (a :: a' :: l) (a' :: a :: l)
| permrel_trans (l l' l'' : list T) : PermRel R l l' -> PermRel R l' l'' -> PermRel R l l''.

Arguments permrel_nil {T R}.
Arguments permrel_cons {T R} a a' l l' _ _.
Arguments permrel_swap {T R} a a' l.
Arguments permrel_trans {T R} l l' l'' _ _.

Section PermRel.
  Context {T : Type}.

  (** A permutation up to [R] is one up to any [R'] that [R] implies. *)
  Lemma permrel_map (R R' : T -> T -> Type) (f : forall a a', R a a' -> R' a a')
    (l l' : list T) (h : PermRel R l l') : PermRel R' l l'.
  Proof.
    induction h as [|a a' l l' i h IH|a a' l|l l' l'' h1 IH1 h2 IH2].
    - exact permrel_nil.
    - exact (permrel_cons a a' l l' (f a a' i) IH).
    - exact (permrel_swap a a' l).
    - exact (permrel_trans _ _ _ IH1 IH2).
  Defined. (* data: the permutation and the related pairs *)

  Lemma permrel_refl (R : T -> T -> Type) (r : forall a, R a a) (l : list T) : PermRel R l l.
  Proof.
    induction l as [|a l IH].
    - exact permrel_nil.
    - exact (permrel_cons a a l l (r a) IH).
  Defined. (* data: the identity permutation *)

  Lemma permrel_symm (R : T -> T -> Type) (r : forall a a', R a a' -> R a' a)
    (l l' : list T) (h : PermRel R l l') : PermRel R l' l.
  Proof.
    induction h as [|a a' l l' i h IH|a a' l|l l' l'' h1 IH1 h2 IH2].
    - exact permrel_nil.
    - exact (permrel_cons a' a l' l (r a a' i) IH).
    - exact (permrel_swap a' a l).
    - exact (permrel_trans _ _ _ IH2 IH1).
  Defined. (* data: the inverse permutation *)

  Lemma permrel_length (R : T -> T -> Type) (l l' : list T) (h : PermRel R l l')
    : length l = length l'.
  Proof.
    induction h as [|a a' l l' i h IH|a a' l|l l' l'' h1 IH1 h2 IH2].
    - reflexivity.
    - exact (ap S IH).
    - reflexivity.
    - exact (IH1 @ IH2).
  Qed.
End PermRel.

Example permrel_one {T : Type} (a : T) : PermRel (fun x y : T => x = y) (a :: nil) (a :: nil)
  := permrel_cons a a nil nil idpath permrel_nil.

Section Series.
  Context {X : Type} `{Meet X, Join X} {M : X -> X -> Type} `{!IsJordanHolder X M}.

  (** * 1. Series and their factors *)

  (** A series from [b] to [t]. *)
  Inductive Series (b : X) : X -> Type :=
  | series_nil : Series b b
  | series_snoc (x y : X) : Series b x -> M x y -> Series b y.

  Arguments series_nil {b}.
  Arguments series_snoc {b} x y s m.

  (** The intervals of the steps, the last first. *)
  Fixpoint factors {b t : X} (s : Series b t) : list (X * X)
    := match s with
       | series_nil => nil
       | series_snoc x y s' _ => (x, y) :: factors s'
       end.

  Definition series_length {b t : X} (s : Series b t) : nat := length (factors s).

  Lemma series_le {b t : X} (s : Series b t) : b ≤ t.
  Proof.
    induction s as [|x y s IH m].
    - reflexivity.
    - exact (transitivity IH (jh_le_of_maximal x y m)).
  Qed.

  (** A series from [b] to [b] has no steps. *)
  Lemma factors_loop {b t : X} (s : Series b t) (e : t = b) : factors s = nil.
  Proof.
    destruct s as [|x y s m].
    - reflexivity.
    - destruct e. apply Empty_rec. apply (jh_ne_of_maximal x _ m).
      exact (antisymm_lattice_le _ _ (jh_le_of_maximal x _ m) (series_le s)).
  Qed.

  (** * 2. Permutations of factors up to [JHIso] *)

  Definition PermIso : list (X * X) -> list (X * X) -> Type := PermRel (JHIso M).

  Lemma permiso_refl (l : list (X * X)) : PermIso l l.
  Proof. exact (permrel_refl _ jhiso_refl l). Qed.

  Lemma permiso_symm (l l' : list (X * X)) (h : PermIso l l') : PermIso l' l.
  Proof. exact (permrel_symm _ jhiso_symm l l' h). Qed.

  Lemma permiso_length (l l' : list (X * X)) (h : PermIso l l') : length l = length l'.
  Proof. exact (permrel_length _ l l' h). Qed.

  (** Swapping the first two factors, each replaced by an equivalent one. *)
  Lemma permiso_swap_iso (a b a' b' : X * X) (l : list (X * X))
    (ha : JHIso M a b') (hb : JHIso M b a') : PermIso (a :: b :: l) (a' :: b' :: l).
  Proof.
    refine (permrel_trans _ _ _ (permrel_swap a b l) _).
    exact (permrel_cons _ _ _ _ hb (permrel_cons _ _ _ _ ha (permiso_refl l))).
  Qed.

  (** * 3. Equivalent series *)

  Definition SeriesEquiv {b t b' t' : X} (s : Series b t) (s' : Series b' t') : Type
    := PermIso (factors s) (factors s').

  Lemma seriesequiv_length {b t b' t' : X} (s : Series b t) (s' : Series b' t')
    (h : SeriesEquiv s s') : series_length s = series_length s'.
  Proof. exact (permiso_length _ _ h). Qed.

  (** Equivalent series stay so with one more step each, at equivalent intervals. *)
  Lemma seriesequiv_snoc {b t b' t' y y' : X} (s : Series b t) (s' : Series b' t')
    (m : M t y) (m' : M t' y') (h : SeriesEquiv s s') (i : JHIso M (t, y) (t', y'))
    : SeriesEquiv (series_snoc t y s m) (series_snoc t' y' s' m').
  Proof. exact (permrel_cons _ _ _ _ i h). Qed.
End Series.

Arguments Series {X} M b _.
Arguments series_nil {X M b}.
Arguments series_snoc {X M b} x y s m.
Arguments PermIso {X _ _} M _ _.


(** The series [false ⊏ true] of Bool. *)
Example factors_bool
  : factors (series_snoc false true (series_nil (M := bool_maximal)) (idpath, idpath))
    = (false, true) :: nil
  := idpath.

Example series_length_bool
  : series_length (series_snoc false true (series_nil (M := bool_maximal)) (idpath, idpath)) = 1
  := idpath.
