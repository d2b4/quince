(** A tripos over sets in the sense of Hyland, Johnstone and Pitts
    ([Logic/SetIndexedTripos]) is a tripos in the sense of
    [Logic/Tripos]: over the cartesian products of sets, with [∃] and
    [∀] along the first projection and equality [∃] along the
    contraction [δ(a, b) : (x, y) ↦ ((x, y), y)], it is a first-order
    hyperdoctrine ([st_hyperdoctrine]), and its generic predicate with
    the function sets [S^X] gives power objects ([st_power_objects]).
    The Beck-Chevalley conditions of [Logic/Hyperdoctrine], along
    [s × 1] and for equality along [(s × 1) × 1], are the Beck
    conditions of the tripos for two pullback squares
    ([issetpullback_times], [issetpullback_diag]).

    Original, following Hyland, Johnstone and Pitts, "Tripos theory",
    Math. Proc. Camb. Phil. Soc. 88 (1980), 205-232, Definition 1.2 and
    Remark 1.3 (ii), p. 207, read in the authors' copy: the paper takes
    the quantifiers along every map and uses those along projections
    and diagonals; that these give the hyperdoctrine of
    [Logic/Hyperdoctrine] is not stated there.

    Contents:
    1. Two pullback squares
    2. The hyperdoctrine and the power objects
    3. Examples

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category BinProduct Exponential CartesianClosed.
From Quince.Logic Require Import HeytingPreorder Hyperdoctrine Tripos GenericPredicate
  PowersetHyperdoctrine SetPullback SetIndexedTripos.

Local Open Scope hierarchy_scope.

(** * 1. Two pullback squares *)

Section Squares.

  Context `{Funext}.

  Local Notation BP := binproducts_hset.

  (** [c × b] is the pullback of [s : c -> a] and the projection
      [a × b -> a]. *)
  Lemma issetpullback_times {c a : HSet} (b : HSet) (s : c -> a)
    : IsSetPullback s (hd_pr1 BP : hd_prod BP a b -> a) (hd_pr1 BP : hd_prod BP c b -> c)
        (hd_times BP b s).
  Proof.
    refine (issetpullback_build (f := s) (g := hd_pr1 BP) (k := hd_pr1 BP) (h := hd_times BP b s)
      (fun q => (ap fst (hset_times_apply b s q))^)
      (fun w => (fst w.1, snd (snd w.1))) _ _ _).
    - intro w. reflexivity.
    - intros [[x [y z]] p]. exact (hset_times_apply b s (x, z) @ path_prod' p idpath).
    - intro q. exact (path_prod' idpath (ap snd (hset_times_apply b s q))).
  Qed.

  (** [c × b] is the pullback of [(s × 1) × 1] and the contraction
      [δ(a, b)], with the contraction [δ(c, b)] and [s × 1]. *)
  Lemma issetpullback_diag {c a : HSet} (b : HSet) (s : c -> a)
    : IsSetPullback (hd_times BP b (hd_times BP b s)) (hd_diag BP a b) (hd_diag BP c b)
        (hd_times BP b s).
  Proof.
    pose (tA := hset_times_apply b s).
    pose (tT := hset_times_apply b (hd_times BP b s)).
    refine (issetpullback_build (f := hd_times BP b (hd_times BP b s)) (g := hd_diag BP a b)
      (k := hd_diag BP c b) (h := hd_times BP b s)
      (fun q => tT _ @ ap (fun z => (hd_times BP b s (fst z), snd z)) (hset_diag_apply c b q)
                @ (hset_diag_apply a b _ @ ap (fun y => (hd_times BP b s q, y)) (ap snd (tA q)))^)
      (fun w => fst (fst w.1)) _ _ _).
    - intros [[[[x b1] b2] [y b3]] p].
      pose (p' := (tT _)^ @ p @ hset_diag_apply a b (y, b3)).
      pose (e1 := (tA (x, b1))^ @ ap fst p').
      exact (hset_diag_apply c b (x, b1) @ path_prod' idpath (ap snd e1 @ (ap snd p')^)).
    - intros [[[[x b1] b2] [y b3]] p].
      exact (ap fst ((tT _)^ @ p @ hset_diag_apply a b (y, b3))).
    - intro q. exact (ap fst (hset_diag_apply c b q)).
  Qed.

End Squares.

(** * 2. The hyperdoctrine and the power objects *)

Section Hyperdoctrine.

  Context `{Funext} {P : HSet -> Type} `{forall I, Le (P I), forall I, Meet (P I),
      forall I, Join (P I), forall I, Top (P I), forall I, Bot (P I)}
    {imp0 : forall I : HSet, P I -> P I -> P I}
    {rx0 : forall I J : HSet, (I -> J) -> P J -> P I}
    {ex0 all0 : forall I J : HSet, (I -> J) -> P I -> P J}
    {S : HSet} {σ : P S} (T : IsSetTripos imp0 rx0 ex0 all0 σ).

  Local Notation BP := binproducts_hset.

  (** [∃] and [∀] along the first projection, equality along the
      contraction. *)
  Definition st_hd_ex (a b : HSet) (x : P (hd_prod BP a b)) : P a := ex0 _ _ (hd_pr1 BP) x.

  Definition st_hd_all (a b : HSet) (x : P (hd_prod BP a b)) : P a := all0 _ _ (hd_pr1 BP) x.

  Definition st_hd_eq (a b : HSet) (x : P (hd_prod BP a b)) : P (hd_prod BP (hd_prod BP a b) b)
    := ex0 _ _ (hd_diag BP a b) x.

  Theorem st_hyperdoctrine
    : IsFoHyperdoctrine (C := hset_precategory) BP P rx0 imp0 st_hd_ex st_hd_all st_hd_eq.
  Proof.
    snapply Build_IsFoHyperdoctrine.
    - exact (st_indexed T).
    - exact (st_heyting T).
    - intros a b f. exact (st_rx_top T f).
    - intros a b f x y. exact (st_rx_meet T f x y).
    - intros a b f. exact (st_rx_bot T f).
    - intros a b f x y. exact (st_rx_join T f x y).
    - intros a b f x y. exact (st_rx_imp T f x y).
    - intros a b x y. exact (st_ex_adj T _ x y).
    - intros a b x y. exact (st_all_adj T _ x y).
    - intros a b x y. exact (st_ex_adj T _ x y).
    - intros c a b s x. exact (st_ex_bc T (issetpullback_times b s) x).
    - intros c a b s x. exact (st_all_bc T _ _ _ _ (issetpullback_times b s) x).
    - intros c a b s x. exact (st_ex_bc T (issetpullback_diag b s) x).
  Qed.

  (** Power objects [S^X], with membership [σ] at the evaluation. *)
  Definition st_power_objects : PowerObjects (C := hset_precategory) BP rx0
    := generic_power_objects st_hyperdoctrine (st_generic T) (fun X => exponential_hset X S).

End Hyperdoctrine.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} {P : HSet -> Type} `{forall I, Le (P I), forall I, Meet (P I),
      forall I, Join (P I), forall I, Top (P I), forall I, Bot (P I)}
    {imp0 : forall I : HSet, P I -> P I -> P I}
    {rx0 : forall I J : HSet, (I -> J) -> P J -> P I}
    {ex0 all0 : forall I J : HSet, (I -> J) -> P I -> P J}
    {S : HSet} {σ : P S}.

  (** [∃] in the hyperdoctrine is [∃] along the first projection. *)
  Example st_hd_ex_fst (a b : HSet) (x : P (prod_hset a b))
    : st_hd_ex (ex0 := ex0) a b x = ex0 (prod_hset a b) a fst x := idpath.

  Example st_hd_all_fst (a b : HSet) (x : P (prod_hset a b))
    : st_hd_all (all0 := all0) a b x = all0 (prod_hset a b) a fst x := idpath.

  Example st_hd_eq_unfold (a b : HSet) (x : P (prod_hset a b))
    : st_hd_eq (ex0 := ex0) a b x = ex0 _ _ (hd_diag binproducts_hset a b) x := idpath.

  (** The power object of [X] is the function set [S^X]. *)
  Example st_power_objects_pow (T : IsSetTripos imp0 rx0 ex0 all0 σ) (X : HSet)
    : tp_pow (st_power_objects T) X = exp_ob (exponential_hset X S) := idpath.

End Examples.
