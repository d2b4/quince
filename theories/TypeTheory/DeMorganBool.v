(** Monotone Boolean functions of the names and their reversals. As a
    distributive lattice, the free de Morgan algebra on [n] names is
    the free bounded distributive lattice on the [n] names and their
    [n] reversals, so its terms are represented by the monotone
    functions of two valuations, [v] of the names and [w] of their
    reversals. The reversal of a term exchanges the two valuations,
    negates them and negates the value, so that it swaps meets and
    joins and [0] and [1], sends each name to its reversal and is an
    involution. Substitution puts a term for each name and its reversal
    for each reversed name; the three substitution laws hold up to
    double negation. The terms have decidable paths, by deciding
    functions of [n] Boolean variables twice, and the monotone
    functions of the names alone are included, faithfully, with
    substitution and every operation but reversal kept by computation.
    That these functions are the free de Morgan algebra, or that every
    monotone function is the value of a term, is not proved here.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical
    type theory: a constructive interpretation of the univalence
    axiom", TYPES 2015, arXiv 1611.02108v1, section 3 (page 3): the
    interval is the free de Morgan algebra on the names, a bounded
    distributive lattice with an involution [1 - r] obeying de Morgan's
    laws, and as a distributive lattice it is the free distributive
    lattice on the symbols [i] and [1 - i]. Without reversal the
    lattice terms are represented by monotone functions on [2]
    (Buchholtz and Morehouse, arXiv 1701.08189v2, Proposition 2,
    page 6, as in [MonotoneBool]).

    Contents:
    1. Monotone functions of names and reversals
    2. Names, constants, meets, joins and reversal
    3. De Morgan's laws
    4. Substitution
    5. Decidable paths
    6. The lattice terms included

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.OrderTheory Require Import PartialOrder.
From Quince.TypeTheory Require Import MonotoneBool.

(** * 1. Monotone functions of names and reversals *)

(** Monotone in the valuation [v] of the names and the valuation [w]
    of their reversals. *)
Definition IsMonoDM {n : nat} (f : (Fin n -> Bool) -> (Fin n -> Bool) -> Bool) : Type
  := forall v v' w w' : Fin n -> Bool,
       (forall i, bool_rel (v i) (v' i)) -> (forall i, bool_rel (w i) (w' i))
       -> bool_rel (f v w) (f v' w').

Global Instance ishprop_ismonodm `{Funext} {n : nat}
  (f : (Fin n -> Bool) -> (Fin n -> Bool) -> Bool)
  : IsHProp (IsMonoDM f) := _.

(** The de Morgan terms in [n] names. *)
Definition dm_bool (n : nat) : Type
  := {f : (Fin n -> Bool) -> (Fin n -> Bool) -> Bool & IsMonoDM f}.

Global Instance ishset_dm_bool `{Funext} (n : nat) : IsHSet (dm_bool n) := _.

Definition path_dm_bool `{Funext} {n : nat} (f g : dm_bool n)
  (p : forall v w, f.1 v w = g.1 v w)
  : f = g
  := path_sigma_hprop f g (path_forall _ _ (fun v => path_forall _ _ (p v))).

(** * 2. Names, constants, meets, joins and reversal *)

Definition dm_var {n : nat} (i : Fin n) : dm_bool n
  := (fun v w => v i; fun v v' w w' hv hw => hv i).

(** The reversal [1 - i] of the name [i]. *)
Definition dm_covar {n : nat} (i : Fin n) : dm_bool n
  := (fun v w => w i; fun v v' w w' hv hw => hw i).

Definition dm_const {n : nat} (b : Bool) : dm_bool n
  := (fun _ _ => b; fun _ _ _ _ _ _ => po_refl bool_partial_order b).

Definition dm_meet {n : nat} (f g : dm_bool n) : dm_bool n
  := (fun v w => andb (f.1 v w) (g.1 v w);
      fun v v' w w' hv hw => bool_rel_andb _ _ _ _ (f.2 v v' w w' hv hw) (g.2 v v' w w' hv hw)).

Definition dm_join {n : nat} (f g : dm_bool n) : dm_bool n
  := (fun v w => orb (f.1 v w) (g.1 v w);
      fun v v' w w' hv hw => bool_rel_orb _ _ _ _ (f.2 v v' w w' hv hw) (g.2 v v' w w' hv hw)).

Lemma bool_rel_negb (a b : Bool) (p : bool_rel a b) : bool_rel (negb b) (negb a).
Proof. destruct a, b; cbn in *; solve [exact tt | destruct p]. Qed.

(** The reversal [1 - t]: exchange and negate the valuations, then
    negate the value. *)
Definition dm_rev {n : nat} (t : dm_bool n) : dm_bool n
  := (fun v w => negb (t.1 (fun i => negb (w i)) (fun i => negb (v i)));
      fun v v' w w' hv hw
        => bool_rel_negb _ _ (t.2 _ _ _ _ (fun i => bool_rel_negb _ _ (hw i))
                                         (fun i => bool_rel_negb _ _ (hv i)))).

(** A name meets its reversal at the point where both are [true]. *)
Example dm_meet_rev_eval
  : (dm_meet (n := 1) (dm_var (inr tt : Fin 1)) (dm_rev (dm_var (inr tt : Fin 1)))).1
      (fun _ => true) (fun _ => true)
    = true
  := idpath.

(** * 3. De Morgan's laws *)

Definition negb_negb (b : Bool) : negb (negb b) = b
  := match b with true => idpath | false => idpath end.

Section DeMorgan.

  Context `{Funext}.

  Definition bvec_negb_negb {n : nat} (v : Fin n -> Bool) : (fun i => negb (negb (v i))) = v
    := path_forall _ _ (fun i => negb_negb (v i)).

  Lemma dm_rev_var {n : nat} (i : Fin n) : dm_rev (dm_var i) = dm_covar i.
  Proof. apply path_dm_bool. intros v w. exact (negb_negb (w i)). Qed.

  Lemma dm_rev_const {n : nat} (b : Bool) : dm_rev (dm_const (n := n) b) = dm_const (negb b).
  Proof. apply path_dm_bool. intros v w. reflexivity. Qed.

  Lemma dm_rev_rev {n : nat} (t : dm_bool n) : dm_rev (dm_rev t) = t.
  Proof.
    apply path_dm_bool. intros v w. cbn.
    refine (negb_negb _ @ _).
    exact (ap011 t.1 (bvec_negb_negb v) (bvec_negb_negb w)).
  Qed.

  Lemma dm_rev_meet {n : nat} (f g : dm_bool n)
    : dm_rev (dm_meet f g) = dm_join (dm_rev f) (dm_rev g).
  Proof.
    apply path_dm_bool. intros v w. cbn.
    destruct (f.1 _ _), (g.1 _ _); reflexivity.
  Qed.

  Lemma dm_rev_join {n : nat} (f g : dm_bool n)
    : dm_rev (dm_join f g) = dm_meet (dm_rev f) (dm_rev g).
  Proof.
    apply path_dm_bool. intros v w. cbn.
    destruct (f.1 _ _), (g.1 _ _); reflexivity.
  Qed.

End DeMorgan.

(** * 4. Substitution *)

(** Substitute [σ i] for the name [i] of [t] and its reversal for the
    reversal of [i]. *)
Definition dm_bind {m n : nat} (σ : Fin m -> dm_bool n) (t : dm_bool m) : dm_bool n
  := (fun v w => t.1 (fun i => (σ i).1 v w) (fun i => (dm_rev (σ i)).1 v w);
      fun v v' w w' hv hw
        => t.2 _ _ _ _ (fun i => (σ i).2 v v' w w' hv hw)
                       (fun i => (dm_rev (σ i)).2 v v' w w' hv hw)).

Example dm_bind_meet {m n : nat} (σ : Fin m -> dm_bool n) (f g : dm_bool m)
  : dm_bind σ (dm_meet f g) = dm_meet (dm_bind σ f) (dm_bind σ g)
  := idpath.

Section Substitution.

  Context `{Funext}.

  Lemma dm_bind_var {m n : nat} (σ : Fin m -> dm_bool n) (i : Fin m)
    : dm_bind σ (dm_var i) = σ i.
  Proof. exact (path_dm_bool _ _ (fun v w => idpath)). Qed.

  Lemma dm_bind_covar {m n : nat} (σ : Fin m -> dm_bool n) (i : Fin m)
    : dm_bind σ (dm_covar i) = dm_rev (σ i).
  Proof. exact (path_dm_bool _ _ (fun v w => idpath)). Qed.

  Lemma dm_var_bind {n : nat} (t : dm_bool n) : dm_bind dm_var t = t.
  Proof.
    apply path_dm_bool. intros v w. exact (ap (t.1 v) (bvec_negb_negb w)).
  Qed.

  Lemma dm_bind_rev {m n : nat} (σ : Fin m -> dm_bool n) (t : dm_bool m)
    : dm_bind σ (dm_rev t) = dm_rev (dm_bind σ t).
  Proof.
    apply path_dm_bool. intros v w. cbn. apply ap.
    refine (ap011 t.1 _ _).
    - apply path_forall. intro i. exact (negb_negb _).
    - apply path_forall. intro i. apply ap.
      exact (ap011 (σ i).1 (bvec_negb_negb v) (bvec_negb_negb w))^.
  Qed.

  Lemma dm_bind_bind {l m n : nat} (σ : Fin l -> dm_bool m) (τ : Fin m -> dm_bool n)
    (t : dm_bool l)
    : dm_bind τ (dm_bind σ t) = dm_bind (fun i => dm_bind τ (σ i)) t.
  Proof.
    apply path_dm_bool. intros v w. cbn. apply ap.
    apply path_forall. intro i. exact (ap10 (ap10 (ap pr1 (dm_bind_rev τ (σ i))) v) w).
  Qed.

End Substitution.

(** * 5. Decidable paths *)

Section Decide.

  Context `{Funext}.

  Global Instance decidablepaths_dm_bool (n : nat) : DecidablePaths (dm_bool n).
  Proof.
    intros f g.
    destruct (@decidablepaths_bvec_fun _ n ((Fin n -> Bool) -> Bool)
                (decidablepaths_bvec_fun n Bool) f.1 g.1) as [p|np].
    - left. exact (path_sigma_hprop f g p).
    - right. intro r. exact (np (ap pr1 r)).
  Defined. (* data: the decision, which Examples run *)

  (** A name and its reversal are not complementary: their meet is not
      [0]. *)
  Example dm_meet_rev_ne_zero
    : match dec_paths (dm_meet (n := 1) (dm_var (inr tt : Fin 1)) (dm_covar (inr tt : Fin 1)))
              (dm_const false) with
      | inl _ => false
      | inr _ => true
      end = true
    := idpath.

  (** Kleene's law [x ∧ (1 - x) ≤ y ∨ (1 - y)] fails: the meet of its
      two sides is not its left side. *)
  Example dm_not_kleene
    : let x := dm_var (n := 2) (inl (inr tt) : Fin 2) in
      let y := dm_var (n := 2) (inr tt : Fin 2) in
      match dec_paths (dm_meet (dm_meet x (dm_rev x)) (dm_join y (dm_rev y)))
              (dm_meet x (dm_rev x)) with
      | inl _ => false
      | inr _ => true
      end = true
    := idpath.

End Decide.

(** * 6. The lattice terms included *)

(** A lattice term reads the names only. *)
Definition mbf_to_dm {n : nat} (f : mono_bool n) : dm_bool n
  := (fun v _ => f.1 v; fun v v' w w' hv hw => f.2 v v' hv).

Example mbf_to_dm_var {n : nat} (i : Fin n) : mbf_to_dm (mbf_var i) = dm_var i := idpath.

Example mbf_to_dm_meet {n : nat} (f g : mono_bool n)
  : mbf_to_dm (mbf_meet f g) = dm_meet (mbf_to_dm f) (mbf_to_dm g)
  := idpath.

Example mbf_to_dm_bind {m n : nat} (σ : Fin m -> mono_bool n) (t : mono_bool m)
  : mbf_to_dm (mbf_bind σ t) = dm_bind (fun i => mbf_to_dm (σ i)) (mbf_to_dm t)
  := idpath.

Lemma isinj_mbf_to_dm `{Funext} {n : nat} (f g : mono_bool n) (p : mbf_to_dm f = mbf_to_dm g)
  : f = g.
Proof.
  apply path_mono_bool. intro v. exact (ap10 (ap10 (ap pr1 p) v) v).
Qed.
