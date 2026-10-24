(** The subspace topology on a subset [A] of a space [X], on the type
    [{x : X & A x}]. A subset [V] of [A] is open ([open_sub]) when each
    of its points has an open neighbourhood in [X] whose points of [A]
    lie in [V]. Usually [V] is open when it is [U ∩ A] for an open [U];
    that form needs a choice of [U] for each member of a union, or a
    union indexed by the opens of [X], a type one universe up. The two
    agree under propositional resizing, where [Interior] takes the
    union. Restrictions of continuous maps are continuous
    ([continuous_restrict]). If [A] is closed, a subset of [A] closed in
    [A] is closed in [X] ([closed_of_closed_sub]), which Tietze's
    theorem uses to apply Urysohn's lemma to subsets of [A].

    Original, following Badzioch, MTH 427/527 Introduction to Topology I
    (lecture notes, University at Buffalo, dated 2018-08-07), where
    11.1 (p. 71) takes [A] as a closed subspace.

    Contents:
    1. The subspace topology
    2. Closed subsets of a closed subspace

    Layer: Topology.
    Dependencies: Space, Compact, Interior; Hierarchy Operations,
    Notations, HPropLattice, Subsets, Smallness; HoTT Basics, Types, Truncations,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Smallness.
From Quince.Topology Require Import Space Compact Interior.

Local Open Scope hierarchy_scope.

(** * 1. The subspace topology *)

Definition open_sub {X : Type} `{Open X} (A : X -> HProp) : Open {x : X & A x}
  := fun V => forall p, V p
       -> merely {U : X -> HProp & is_open U * U p.1 * forall q, U q.1 -> V q}%type.

Section Subspace.

  Context `{Funext} {X : Type} `{IsTopology X} (A : X -> HProp).

  Global Instance istopology_sub : @IsTopology {x : X & A x} (open_sub A).
  Proof.
    snapply Build_IsTopology.
    - intros V. unfold is_open, open_sub. exact _.
    - intros I U hU p v. rewrite sup_subset_at in v. strip_truncations. destruct v as [i v].
      pose proof (hU i p v) as h. strip_truncations. destruct h as [W [[oW w] s]].
      refine (tr (W; ((oW, w), fun q wq => _))). rewrite sup_subset_at. exact (tr (i; s q wq)).
    - intros p _. exact (tr (⊤; ((open_top, tt), fun _ _ => tt))).
    - intros V V' oV oV' p [v v']. pose proof (oV p v) as h. pose proof (oV' p v') as h'.
      strip_truncations. destruct h as [W [[oW w] s]], h' as [W' [[oW' w'] s']].
      exact (tr (W ⊓ W'; ((open_meet _ _ oW oW', (w, w')), fun q wq => (s q (fst wq), s' q (snd wq))))).
  Qed.

  (** A continuous map restricted to [A] is continuous. *)
  Lemma continuous_restrict {Y : Type} `{Open Y} (f : X -> Y) `{!IsContinuous f}
    : @IsContinuous _ _ (open_sub A) _ (fun p => f p.1).
  Proof.
    intros V oV p v. exact (tr (preimage f V; ((continuous_preimage V oV, v), fun q w => w))).
  Qed.

  (** * 2. Closed subsets of a closed subspace *)

  Context `{PropResizing} `{Univalence} `{ExcludedMiddle}.

  (** A point outside [A] has the complement of [A] around it; a point of [A] outside [S]
      has a neighbourhood whose points of [A] miss [S]. *)
  Lemma closed_of_closed_sub (cA : closed A) (S : {x : X & A x} -> HProp)
    (cS : @is_open _ (open_sub A) (complement S))
    : closed (fun x => merely {a : A x & S (x; a)}).
  Proof.
    apply open_of_neighborhood. intros x nx. destruct (LEM (A x) _) as [a | na].
    - assert (ns : ~ S (x; a)) by (intros s; exact (nx (tr (a; s)))).
      pose proof (cS (x; a) ns) as h. strip_truncations. destruct h as [U [[oU u] s]].
      refine (tr (U; ((oU, u), fun y uy ty => _))). strip_truncations.
      destruct ty as [b t]. exact (s (y; b) uy t).
    - refine (tr (complement A; ((cA, na), fun y ny ty => _))). strip_truncations.
      exact (ny ty.1).
  Qed.

End Subspace.

(** A point of the subspace of all of [X] has the whole space around it. *)
Example open_sub_top `{Funext} {X : Type} `{IsTopology X}
  : @is_open _ (open_sub (fun _ : X => Build_HProp Unit)) ⊤
  := open_top.
