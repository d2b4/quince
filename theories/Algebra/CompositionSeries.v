(** Composition series in a Jordan–Hölder lattice. A series from [b] to
    [t] is built from [b] by steps [x ↦ y] with [x] maximal in [y], so a
    series ends where its type says; its factors are the intervals
    [(x, y)] of its steps, last first, and its length is their number.
    Every element of a series from [b] lies above [b]. Two series are
    equivalent when their factors agree up to order and [JHIso], a
    permutation of factors in which each is replaced by an equivalent
    interval; equivalent series have one length.

    Original. The notions are Mathlib's [CompositionSeries] and
    [CompositionSeries.Equivalent] (Order.JordanHolder), a series as a
    chain built by [snoc] rather than a map from [Fin (n + 1)], and
    equivalence as an inductive permutation rather than a bijection of
    indices; nothing is copied.

    Contents:
    1. Series and their factors
    2. Permutations of factors up to [JHIso]
    3. Equivalent series

    Layer: Algebra.
    Dependencies: JordanHolderLattice; Hierarchy Operations, Notations,
    Lattice, LatticeOrder; HoTT Basics, Types, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Lattice LatticeOrder.
From Quince.Algebra Require Import JordanHolderLattice.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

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

  Inductive PermIso : list (X * X) -> list (X * X) -> Type :=
  | permiso_nil : PermIso nil nil
  | permiso_cons (a a' : X * X) (l l' : list (X * X))
    : JHIso M a a' -> PermIso l l' -> PermIso (a :: l) (a' :: l')
  | permiso_swap (a a' : X * X) (l : list (X * X)) : PermIso (a :: a' :: l) (a' :: a :: l)
  | permiso_trans (l l' l'' : list (X * X)) : PermIso l l' -> PermIso l' l'' -> PermIso l l''.

  Lemma permiso_refl (l : list (X * X)) : PermIso l l.
  Proof.
    induction l as [|a l IH].
    - exact permiso_nil.
    - exact (permiso_cons a a l l (jhiso_refl a) IH).
  Qed.

  Lemma permiso_symm (l l' : list (X * X)) (h : PermIso l l') : PermIso l' l.
  Proof.
    induction h as [|a a' l l' i h IH|a a' l|l l' l'' h1 IH1 h2 IH2].
    - exact permiso_nil.
    - exact (permiso_cons a' a l' l (jhiso_symm _ _ i) IH).
    - exact (permiso_swap a' a l).
    - exact (permiso_trans _ _ _ IH2 IH1).
  Qed.

  Lemma permiso_length (l l' : list (X * X)) (h : PermIso l l') : length l = length l'.
  Proof.
    induction h as [|a a' l l' i h IH|a a' l|l l' l'' h1 IH1 h2 IH2].
    - reflexivity.
    - exact (ap S IH).
    - reflexivity.
    - exact (IH1 @ IH2).
  Qed.

  (** Swapping the first two factors, each replaced by an equivalent one. *)
  Lemma permiso_swap_iso (a b a' b' : X * X) (l : list (X * X))
    (ha : JHIso M a b') (hb : JHIso M b a') : PermIso (a :: b :: l) (a' :: b' :: l).
  Proof.
    refine (permiso_trans _ _ _ (permiso_swap a b l) _).
    exact (permiso_cons _ _ _ _ hb (permiso_cons _ _ _ _ ha (permiso_refl l))).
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
  Proof. exact (permiso_cons _ _ _ _ i h). Qed.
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
