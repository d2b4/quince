(** Words of letters of [M] read into a map of [n] vectors of [M]: a
    word of [n] letters goes to the map's value at them, any other word
    to [0]. The word is read from its head into the last place, through
    [fjoin], so a list built by appending on the right is read after
    reversing it. Multilinearity of the map makes the reading additive
    and homogeneous in each letter of a word, and the map alternating
    makes a word with a letter repeated in adjacent places read as [0]:
    the two facts by which [Tensor/ExteriorLift] passes it through the
    relations of the tensor and the exterior algebra.

    Original, over [Tensor/MultilinearExpand] and [Tensor/Alternating].

    Contents:
    1. Words read into an alternating map
    2. Multilinearity and a repeated letter
    3. Examples

    Layer: Tensor.
    Dependencies: MultilinearExpand, Alternating, Multilinear; Algebra
    Module, ModuleHom; Hierarchy Operations, Notations, Monoid, Ring;
    HoTT Basics, Types, Spaces.Finite, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Tensor Require Import Multilinear Alternating MultilinearExpand.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Words read into an alternating map *)

Section Words.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}.

  (** [wapp n g l] reads [l] from its head into the last place of [g]'s
      vectors: [g] of the letters when [l] has [n] of them, else [0]. *)
  Fixpoint wapp (n : nat) : ((Fin n -> M) -> N) -> list M -> N
    := match n with
       | O => fun g l => match l with nil => g (fun i : Fin 0 => match i with end) | _ :: _ => 0 end
       | S n => fun g l => match l with nil => 0 | x :: l => wapp n (fun w => g (fjoin w x)) l end
       end.

  Lemma wapp_ext (n : nat) (g g' : (Fin n -> M) -> N) (h : forall w, g w = g' w) (l : list M)
    : wapp n g l = wapp n g' l.
  Proof. exact (ap (fun g => wapp n g l) (path_forall _ _ h)). Qed.

  Lemma wapp_zero (n : nat) (l : list M) : wapp n (fun _ => 0) l = 0.
  Proof.
    revert l; induction n as [| n IH]; intros [| x l]; try reflexivity. exact (IH l).
  Qed.

  Lemma wapp_plus (n : nat) (g g' : (Fin n -> M) -> N) (l : list M)
    : wapp n (fun w => g w + g' w) l = wapp n g l + wapp n g' l.
  Proof.
    revert g g' l; induction n as [| n IH]; intros g g' [| x l];
      try reflexivity; try exact (monoid_unit_l 0)^.
    exact (IH _ _ l).
  Qed.

  Lemma wapp_scalar (n : nat) (r : R) (g : (Fin n -> M) -> N) (l : list M)
    : wapp n (fun w => scalar r (g w)) l = scalar r (wapp n g l).
  Proof.
    revert g l; induction n as [| n IH]; intros g [| x l];
      try reflexivity; try exact (scalar_zero_r r)^.
    exact (IH _ l).
  Qed.

  (** The letters of [v] in order; [ealg_wedge n v] is their word. *)
  Fixpoint wlist (n : nat) : (Fin n -> M) -> list M
    := match n with
       | O => fun _ => nil
       | S n => fun v => wlist n (fun i => v (inl i)) ++ [v (inr tt)]
       end.

  Lemma wapp_wlist (n : nat) (g : (Fin n -> M) -> N) (v : Fin n -> M)
    : wapp n g (reverse (wlist n v)) = g v.
  Proof.
    revert g v; induction n as [| n IH]; intros g v.
    - exact (ap g (path_forall _ _ (fun i : Fin 0 => match i with end))).
    - cbn [wlist]. rewrite reverse_app. cbn.
      exact (IH _ (fun i => v (inl i)) @ ap g (fjoin_eta v)).
  Qed.

  (** * 2. Multilinearity and a repeated letter *)

  Lemma wapp_plus_at (n : nat) (g : (Fin n -> M) -> N)
    (hg : IsMultilinear (R := R) (M := fun _ => M) g) (p q : list M) (u v : M)
    : wapp n g (p ++ (u + v) :: q) = wapp n g (p ++ u :: q) + wapp n g (p ++ v :: q).
  Proof.
    revert n g hg; induction p as [| x p IH]; intros [| n] g hg; cbn [wapp app];
      try exact (monoid_unit_l 0)^.
    - rewrite <- wapp_plus. apply wapp_ext. intro w.
      exact (modulehom_plus (fun x => g (fjoin w x)) u v).
    - exact (IH n _ (ismultilinear_fjoin_init g x)).
  Qed.

  Lemma wapp_scalar_at (n : nat) (g : (Fin n -> M) -> N)
    (hg : IsMultilinear (R := R) (M := fun _ => M) g) (p q : list M) (r : R) (u : M)
    : wapp n g (p ++ scalar r u :: q) = scalar r (wapp n g (p ++ u :: q)).
  Proof.
    revert n g hg; induction p as [| x p IH]; intros [| n] g hg; cbn [wapp app];
      try exact (scalar_zero_r r)^.
    - rewrite <- wapp_scalar. apply wapp_ext. intro w.
      exact (modulehom_scalar (fun x => g (fjoin w x)) r u).
    - exact (IH n _ (ismultilinear_fjoin_init g x)).
  Qed.

  Lemma isalternating_fjoin_init {k : nat} (g : (Fin k.+1 -> M) -> N) `{!IsAlternating g} (x : M)
    : IsAlternating (fun w : Fin k -> M => g (fjoin w x)).
  Proof.
    intros w a b nab p.
    exact (alternating_eq g (fjoin w x) (inl a) (inl b) (fun q => nab (path_sum_inl _ q)) p).
  Qed.

  (** A letter repeated in adjacent places gives [0]. *)
  Lemma wapp_repeat (n : nat) (g : (Fin n -> M) -> N) (hg : IsAlternating g)
    (p q : list M) (u : M)
    : wapp n g (p ++ u :: u :: q) = 0.
  Proof.
    revert n g hg; induction p as [| x p IH]; intros [| n] g hg; try reflexivity.
    - destruct n as [| n]; [reflexivity |]. cbn [wapp app].
      refine (wapp_ext _ _ (fun _ => 0) _ q @ wapp_zero n q). intro w.
      exact (alternating_eq g (fjoin (fjoin w u) u) (inl (inr tt)) (inr tt) (inl_ne_inr _ _) idpath).
    - exact (IH n _ (isalternating_fjoin_init g x)).
  Qed.

End Words.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}.

  (** One letter read into a map of one vector. *)
  Example wapp_one (g : (Fin 1 -> M) -> N) (x : M)
    : wapp 1 g [x] = g (fjoin (fun i : Fin 0 => match i with end) x)
    := idpath.

  (** A word of the wrong length reads as [0]. *)
  Example wapp_short (g : (Fin 2 -> M) -> N) (x : M) : wapp 2 g [x] = 0 := idpath.

  Example wlist_two (v : Fin 2 -> M) : wlist 2 v = v (inl (inr tt)) :: v (inr tt) :: nil := idpath.

End Examples.
