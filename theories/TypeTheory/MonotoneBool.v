(** Monotone Boolean functions. A function [(Fin n -> Bool) -> Bool]
    is monotone when it preserves the pointwise order, [false] below
    [true]: OrderTheory/PartialOrder's [bool_rel], so that a monotone
    function is a map monotone for [depfun_partial_order] and
    [bool_partial_order] ([ismonobool_is_monotone_po]). The monotone functions in [n] variables contain the
    projections and the constants and are closed under conjunction and
    disjunction, so they hold the term functions of the theory of
    bounded distributive lattices on [2] in [n] names; substituting
    monotone functions for the variables of one is monotone, the
    projections are its unit, and the three substitution laws hold by
    computation. Functions on [Fin n -> Bool] into a type with
    decidable paths have decidable paths, by splitting on the last
    variable, so monotone functions do too.

    Original, following Buchholtz and Morehouse, "Varieties of cubical
    sets", RAMiCS 2017, arXiv 1701.08189v2, Proposition 2 (page 6):
    without reversal, the theory of the interval [[0, 1]] is that of
    the two-element structure [2], so its terms in [n] names are
    represented by functions [2^n -> 2].

    Contents:
    1. The order on Booleans and monotone functions
    2. Variables, constants, meets and joins
    3. Substitution
    4. Decidable paths

    Layer: TypeTheory.
    Dependencies: Hierarchy FinSets; OrderTheory PartialOrder,
    MonotoneMaps; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.OrderTheory Require Import PartialOrder MonotoneMaps.

(** * 1. The order on Booleans and monotone functions *)

(** The order is [bool_rel], the relation of [bool_partial_order]. *)
Global Instance ishprop_bool_rel (a b : Bool) : IsHProp (bool_rel a b)
  := po_mere bool_partial_order a b.

Definition IsMonoBool {n : nat} (f : (Fin n -> Bool) -> Bool) : Type
  := forall v w : Fin n -> Bool, (forall i, bool_rel (v i) (w i)) -> bool_rel (f v) (f w).

(** Monotone for the pointwise order and the order on [Bool]. *)
Lemma ismonobool_is_monotone_po `{Funext} {n : nat} (f : (Fin n -> Bool) -> Bool)
  : IsMonoBool f
    = is_monotone_po (depfun_partial_order (fun _ : Fin n => bool_partial_order))
        bool_partial_order f.
Proof. reflexivity. Qed.

Global Instance ishprop_ismonobool `{Funext} {n : nat} (f : (Fin n -> Bool) -> Bool)
  : IsHProp (IsMonoBool f) := _.

(** The monotone Boolean functions in [n] variables. *)
Definition mono_bool (n : nat) : Type := {f : (Fin n -> Bool) -> Bool & IsMonoBool f}.

Global Instance ishset_mono_bool `{Funext} (n : nat) : IsHSet (mono_bool n) := _.

Definition path_mono_bool `{Funext} {n : nat} (f g : mono_bool n) (p : forall v, f.1 v = g.1 v)
  : f = g
  := path_sigma_hprop f g (path_forall _ _ p).

(** * 2. Variables, constants, meets and joins *)

Definition mbf_var {n : nat} (i : Fin n) : mono_bool n := (fun v => v i; fun v w h => h i).

Definition mbf_const {n : nat} (b : Bool) : mono_bool n := (fun _ => b; fun _ _ _ => po_refl bool_partial_order b).

Lemma bool_rel_andb (a a' b b' : Bool) (p : bool_rel a a') (q : bool_rel b b')
  : bool_rel (andb a b) (andb a' b').
Proof. destruct a, a', b, b'; cbn in *; solve [exact tt | destruct p | destruct q]. Qed.

Lemma bool_rel_orb (a a' b b' : Bool) (p : bool_rel a a') (q : bool_rel b b')
  : bool_rel (orb a b) (orb a' b').
Proof. destruct a, a', b, b'; cbn in *; solve [exact tt | destruct p | destruct q]. Qed.

Definition mbf_meet {n : nat} (f g : mono_bool n) : mono_bool n
  := (fun v => andb (f.1 v) (g.1 v); fun v w h => bool_rel_andb _ _ _ _ (f.2 v w h) (g.2 v w h)).

Definition mbf_join {n : nat} (f g : mono_bool n) : mono_bool n
  := (fun v => orb (f.1 v) (g.1 v); fun v w h => bool_rel_orb _ _ _ _ (f.2 v w h) (g.2 v w h)).

(** The meet of the two variables is [true] only where both are. *)
Example mbf_meet_eval
  : (mbf_meet (n := 2) (mbf_var (inl (inr tt) : Fin 2)) (mbf_var (inr tt : Fin 2))).1
      (fun i => match i with inl _ => true | inr _ => false end)
    = false
  := idpath.

(** * 3. Substitution *)

(** Substitute [σ i] for the variable [i] of [t]. *)
Definition mbf_bind {m n : nat} (σ : Fin m -> mono_bool n) (t : mono_bool m) : mono_bool n
  := (fun v => t.1 (fun i => (σ i).1 v); fun v w h => t.2 _ _ (fun i => (σ i).2 v w h)).

Example mbf_bind_join {m n : nat} (σ : Fin m -> mono_bool n) (f g : mono_bool m)
  : mbf_bind σ (mbf_join f g) = mbf_join (mbf_bind σ f) (mbf_bind σ g)
  := idpath.

Section Substitution.

  Context `{Funext}.

  Lemma mbf_bind_var {m n : nat} (σ : Fin m -> mono_bool n) (i : Fin m)
    : mbf_bind σ (mbf_var i) = σ i.
  Proof. exact (path_mono_bool _ _ (fun v => idpath)). Qed.

  Lemma mbf_var_bind {n : nat} (t : mono_bool n) : mbf_bind mbf_var t = t.
  Proof. exact (path_mono_bool _ _ (fun v => idpath)). Qed.

  Lemma mbf_bind_bind {l m n : nat} (σ : Fin l -> mono_bool m) (τ : Fin m -> mono_bool n)
    (t : mono_bool l)
    : mbf_bind τ (mbf_bind σ t) = mbf_bind (fun i => mbf_bind τ (σ i)) t.
  Proof. exact (path_mono_bool _ _ (fun v => idpath)). Qed.

End Substitution.

(** * 4. Decidable paths *)

(** Extend a valuation of [n] variables by a value for the last one. *)
Definition bvec_snoc {n : nat} (w : Fin n -> Bool) (b : Bool) : Fin (S n) -> Bool
  := fun i => match i with inl j => w j | inr _ => b end.

Section Decide.

  Context `{Funext}.

  Lemma bvec_snoc_eta {n : nat} (v : Fin (S n) -> Bool) : bvec_snoc (v o inl) (v (inr tt)) = v.
  Proof. apply path_forall. intros [j|[]]; reflexivity. Qed.

  (** Functions of [n] Boolean variables into a type with decidable
      paths, by induction on [n], so that the decision computes. *)
  Definition decidablepaths_bvec_fun (n : nat) (X : Type) `{DecidablePaths X}
    : DecidablePaths ((Fin n -> Bool) -> X).
  Proof.
    induction n as [|n IH]; intros f g.
    - pose (c := fun i : Fin 0 => match i return Bool with end).
      destruct (dec_paths (f c) (g c)) as [p|np].
      + left. apply path_forall. intro v.
        refine (ap f _ @ p @ ap g _).
        * apply path_forall. intros [].
        * apply path_forall. intros [].
      + right. intro r. exact (np (ap10 r c)).
    - destruct (IH (fun w => f (bvec_snoc w false)) (fun w => g (bvec_snoc w false)))
        as [p0|np0].
      + destruct (IH (fun w => f (bvec_snoc w true)) (fun w => g (bvec_snoc w true)))
          as [p1|np1].
        * left. apply path_forall. intro v.
          refine (ap f (bvec_snoc_eta v)^ @ _ @ ap g (bvec_snoc_eta v)).
          destruct (v (inr tt)).
          -- exact (ap10 p1 (v o inl)).
          -- exact (ap10 p0 (v o inl)).
        * right. intro r. exact (np1 (ap (fun h w => h (bvec_snoc w true)) r)).
      + right. intro r. exact (np0 (ap (fun h w => h (bvec_snoc w false)) r)).
  Defined. (* data: the decision, which Examples run *)

  Global Instance decidablepaths_mono_bool (n : nat) : DecidablePaths (mono_bool n).
  Proof.
    intros f g. destruct (decidablepaths_bvec_fun n Bool f.1 g.1) as [p|np].
    - left. exact (path_sigma_hprop f g p).
    - right. intro r. exact (np (ap pr1 r)).
  Defined. (* data: the decision, which Examples run *)

  (** Meet and join of two variables are told apart. *)
  Example mbf_meet_ne_join
    : match dec_paths (mbf_meet (n := 2) (mbf_var (inl (inr tt) : Fin 2)) (mbf_var (inr tt : Fin 2)))
              (mbf_join (mbf_var (inl (inr tt) : Fin 2)) (mbf_var (inr tt : Fin 2))) with
      | inl _ => false
      | inr _ => true
      end = true
    := idpath.

End Decide.
