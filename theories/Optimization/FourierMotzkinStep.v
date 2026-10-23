(** One step of Fourier-Motzkin elimination over an ordered field. A
    system in [n + 1] unknowns is a list of rows of [LinearCone]; the
    step on its last unknown keeps, restricted to the first [n], the
    rows in which that unknown has coefficient zero, and adds for each
    row [p] with positive and each row [q] with negative last
    coefficient the combination [(- q_last) p + p_last q], in which it
    cancels. Every row of the step lies, extended by a zero last
    coefficient, in the cone of the system. That solutions of the step
    extend is Optimization/FourierMotzkinExtend.

    Original. Numbers/FourierMotzkin is the same step over rational
    coefficients, proved sound only; here the coefficients are in the
    field, and the step is also complete.

    Contents:
    1. Splitting off the last unknown
    2. The elimination step
    3. The rows of the step lie in the cone of the system

    Layer: Optimization.
    Dependencies: Optimization LinearCone, ListBounds; Numbers Linarith;
    LinearAlgebra DotProduct; Algebra Module, FreeModule, CRingTactic;
    Hierarchy Operations, Notations, Orders, Monoid, Ring, Field,
    DecField, OrderedRing, OrderedField; HoTT Basics, Types,
    Spaces.Finite, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field DecField
  OrderedRing OrderedField.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule CRingTactic.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Optimization Require Import LinearCone ListBounds.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Step.

  Context {F : Type} `{IsOrderedField F}.

  Local Notation RowF n := (Row (F := F) n).

  (** * 1. Splitting off the last unknown *)

  Definition row_last {n : nat} (r : RowF (S n)) : F := fst r (inr tt).

  Definition row_restrict {n : nat} (r : RowF (S n)) : RowF n := (fun j => fst r (inl j), snd r).

  Definition row_extend {n : nat} (r : RowF n) : RowF (S n)
    := (fun i => match i with inl j => fst r j | inr _ => 0 end, snd r).

  Definition vec_extend {n : nat} (x : fvec (R := F) n) (t : F) : fvec (S n)
    := fun i => match i with inl j => x j | inr _ => t end.

  Example row_last_extend {n : nat} (r : RowF n) : row_last (row_extend r) = 0 := idpath.

  Example row_restrict_extend {n : nat} (r : RowF n) : row_restrict (row_extend r) = r
    := idpath.

  Example vec_extend_last {n : nat} (x : fvec n) (t : F) : vec_extend x t (inr tt) = t
    := idpath.

  Definition dot_vec_extend {n : nat} (a : fvec (S n)) (x : fvec n) (t : F)
    : dot a (vec_extend x t) = dot (fun j => a (inl j)) x + a (inr tt) * t := idpath.

  (** * 2. The elimination step *)

  Fixpoint fm_zero {n : nat} (L : list (RowF (S n))) : list (RowF n) :=
    match L with
    | nil => nil
    | r :: L' =>
        match ordered_field_trichotomy (row_last r) 0 with
        | inl (inr _) => row_restrict r :: fm_zero L'
        | _ => fm_zero L'
        end
    end.

  Fixpoint fm_pos {n : nat} (L : list (RowF (S n))) : list (RowF (S n)) :=
    match L with
    | nil => nil
    | r :: L' =>
        match ordered_field_trichotomy (row_last r) 0 with
        | inr _ => r :: fm_pos L'
        | _ => fm_pos L'
        end
    end.

  Fixpoint fm_neg {n : nat} (L : list (RowF (S n))) : list (RowF (S n)) :=
    match L with
    | nil => nil
    | r :: L' =>
        match ordered_field_trichotomy (row_last r) 0 with
        | inl (inl _) => r :: fm_neg L'
        | _ => fm_neg L'
        end
    end.

  (** The combination of [p] and [q] in which the last unknown cancels. *)
  Definition fm_comb {n : nat} (p q : RowF (S n)) : RowF n
    := row_restrict (row_plus (row_scale (- row_last q) p) (row_scale (row_last p) q)).

  Definition fm_step {n : nat} (L : list (RowF (S n))) : list (RowF n)
    := fm_zero L ++ pairs_map fm_comb (fm_pos L) (fm_neg L).

  Example fm_step_nil (n : nat) : fm_step (n := n) nil = nil := idpath.

  Example fm_comb_bound {n : nat} (p q : RowF (S n))
    : snd (fm_comb p q) = - row_last q * snd p + row_last p * snd q := idpath.

  Context `{Funext}.

  (** * 3. The rows of the step lie in the cone of the system *)

  Local Notation in_list L := (fun r => InList r L).

  Lemma in_cone_cons {n : nat} (L : list (RowF n)) (r v : RowF n)
    (h : in_cone (in_list L) v) : in_cone (in_list (r :: L)) v.
  Proof. exact (cone_mono _ _ (fun w i => cone_of_mem _ w (inr i)) v h). Qed.

  Lemma fm_zero_cone {n : nat} (L : list (RowF (S n)))
    : for_all (fun r' => in_cone (in_list L) (row_extend r')) (fm_zero L).
  Proof.
    induction L as [| r L IH]; cbn; [exact tt |].
    pose proof (for_all_impl _ _ (fun w => in_cone_cons L r _) _ IH) as IH'.
    destruct (ordered_field_trichotomy (row_last r) 0) as [[k | k] | k]; try exact IH'.
    refine (_, IH').
    refine (transport (in_cone (in_list (r :: L))) _ (cone_of_mem _ r (inl idpath))).
    apply path_row; [intros [j | []] | ]; cbn; [reflexivity | exact k | reflexivity].
  Qed.

  Lemma fm_pos_in {n : nat} (L : list (RowF (S n)))
    : for_all (fun p => prod (InList p L) (0 < row_last p)) (fm_pos L).
  Proof.
    induction L as [| r L IH]; cbn; [exact tt |].
    pose proof (for_all_impl _ _ (fun w (q : prod (InList w L) _) => (inr (fst q) : InList w (r :: L), snd q)) _ IH) as IH'.
    destruct (ordered_field_trichotomy (row_last r) 0) as [[k | k] | k]; try exact IH'.
    exact ((inl idpath, k), IH').
  Qed.

  Lemma fm_neg_in {n : nat} (L : list (RowF (S n)))
    : for_all (fun q => prod (InList q L) (row_last q < 0)) (fm_neg L).
  Proof.
    induction L as [| r L IH]; cbn; [exact tt |].
    pose proof (for_all_impl _ _ (fun w (q : prod (InList w L) _) => (inr (fst q) : InList w (r :: L), snd q)) _ IH) as IH'.
    destruct (ordered_field_trichotomy (row_last r) 0) as [[k | k] | k]; try exact IH'.
    exact ((inl idpath, k), IH').
  Qed.

  Lemma fm_comb_cone {n : nat} (L : list (RowF (S n))) (p q : RowF (S n))
    (hp : prod (InList p L) (0 < row_last p)) (hq : prod (InList q L) (row_last q < 0))
    : in_cone (in_list L) (row_extend (fm_comb p q)).
  Proof.
    destruct hp as [ip kp], hq as [iq kq].
    refine (transport (in_cone (in_list L)) _
              (cone_plus _ _ _ (cone_scale _ (- row_last q) _ p (cone_of_mem _ p ip))
                 (cone_scale _ (row_last p) _ q (cone_of_mem _ q iq)))).
    - apply path_row; [intros [j | []] | ]; cbn; try reflexivity.
      change (- fst q (inr tt) * fst p (inr tt) + fst p (inr tt) * fst q (inr tt) = 0).
      cring_paths.
    - linarith.
    - linarith.
  Qed.

  Theorem fm_step_cone {n : nat} (L : list (RowF (S n)))
    : for_all (fun r' => in_cone (in_list L) (row_extend r')) (fm_step L).
  Proof.
    apply for_all_app_join; [exact (fm_zero_cone L) |].
    exact (for_all_pairs_map _ _ _ fm_comb (fm_comb_cone L) _ _ (fm_pos_in L) (fm_neg_in L)).
  Qed.

End Step.
