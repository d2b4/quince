(** Limits of families of ordinals, under Univalence: the limit of
    [F : X -> Ordinal] is the set of initial segments of the [F x],
    ordered as ordinals; [A ≤ B] when there is a simulation [A -> B],
    a proposition under Funext; every [F x] is below the limit.

    Re-proved from Coq-HoTT Sets.Ordinals (limit, le_on_Ordinal,
    limit_is_upper_bound), which is above the kernel line of
    docs/standards/kernel.md. Upstream builds the carrier as the
    resized image of [x ↦ ↓x.2] with [PropResizing]; here it is the
    kernel's set quotient [Colimits.Quotient] of the index type by the
    small relation "the two initial segments are order isomorphic",
    which equals the path relation under Univalence, and the order is
    stated with [OrderIso] in place of a path for the same reason, so
    nothing beyond Univalence is assumed. Statements follow HoTT Book
    lemma 10.3.22, whose proof takes the same set quotient.

    Contents:
    1. The carrier: initial segments of the family, as a set quotient
    2. The order and the ordinal
    3. [≤] on [Ordinal]; the limit is an upper bound
    4. Example

    Layer: OrderTheory.

    Provenance: Coq-HoTT; module HoTT.Sets.Ordinals (Section Image, limit,
    le_on_Ordinal, limit_is_upper_bound); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 840 upstream lines; reproved.

    License: BSD 2-clause, derived from Coq-HoTT; notice in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.OrderTheory Require Import Ordinal Simulation
  InitialSegment OrdinalOfOrdinals.
Local Open Scope hierarchy_scope.

Section Limit.
  Context `{Univalence} {X : Type} (F : X -> Ordinal).

  (** * 1. The carrier: initial segments of the family, as a set quotient *)

  Definition limit_index : Type := {x : X & F x}.

  Definition limit_seg (p : limit_index) : Ordinal := initial_segment p.2.

  (** The kernel of [limit_seg], stated small. *)
  Definition limit_rel : Relation limit_index
    := fun p q => OrderIso (limit_seg p) (limit_seg q).

  Global Instance ishprop_limit_rel (p q : limit_index) : IsHProp (limit_rel p q)
    := _.

  Definition limit_rel_path (p q : limit_index)
    : (limit_seg p = limit_seg q) <~> limit_rel p q
    := equiv_path_ordinal (limit_seg p) (limit_seg q).

  Definition limit_carrier : Type := Quotient limit_rel.

  Definition limit_map : limit_carrier -> Ordinal
    := Quotient_rec limit_rel Ordinal limit_seg
         (fun p q r => (limit_rel_path p q)^-1 r).

  Global Instance isinjective_limit_map : IsInjective limit_map.
  Proof.
    intros u v. revert u v.
    srapply Quotient_ind_hprop. intros p.
    srapply Quotient_ind_hprop. intros q. cbn.
    intros e. apply qglue. exact (limit_rel_path p q e).
  Qed.

  (** * 2. The order and the ordinal *)

  (** [u < v] when [limit_map u] is an initial segment of [limit_map v],
      stated with an order isomorphism so that it stays small. *)
  Global Instance lt_limit : Lt limit_carrier
    := fun u v => {b : limit_map v & OrderIso (limit_map u) (initial_segment b)}.

  Definition lt_limit_equiv (u v : limit_carrier)
    : u < v <~> limit_map u < limit_map v.
  Proof.
    srapply equiv_functor_sigma_id. intros b.
    exact (equiv_path_ordinal (limit_map u) (initial_segment b))^-1%equiv.
  Defined. (* data: its value is computed with *)

  Global Instance ishprop_lt_limit (u v : limit_carrier) : IsHProp (u < v).
  Proof.
    exact (istrunc_equiv_istrunc _ (lt_limit_equiv u v)^-1%equiv).
  Qed.

  Global Instance issimulation_limit_map : IsSimulation limit_map.
  Proof.
    constructor.
    - intros u v r. exact (lt_limit_equiv u v r).
    - intros u. revert u. srapply Quotient_ind_hprop. intros p B h.
      cbn in h. destruct h as [x e]. apply tr.
      exists (class_of limit_rel (p.1; seg_out x)). split.
      + exists x. cbn.
        exact (orderiso_inverse (orderiso_initial_segment_simulation seg_out x)).
      + cbn. exact (path_initial_segment_simulation seg_out x @ e^).
  Qed.

  Global Instance isordinal_limit : IsOrdinal limit_carrier
    := @isordinal_simulation limit_carrier Ordinal _ _ _ _
         ishprop_lt_limit limit_map _ _.

  Definition limit : Ordinal := Build_Ordinal limit_carrier _ _.
End Limit.

(** * 3. [≤] on [Ordinal]; the limit is an upper bound *)

(** [A ≤ B] when there is a simulation from [A] to [B]. *)
Global Instance le_Ordinal : Le Ordinal
  := fun A B => {f : A -> B & IsSimulation f}.

Global Instance ishprop_le_Ordinal `{Funext} (A B : Ordinal) : IsHProp (A ≤ B).
Proof.
  apply hprop_allpath. intros [f hf] [g hg].
  apply path_sigma_hprop. exact (path_simulation f g).
Qed.

Definition le_Ordinal_refl (A : Ordinal) : A ≤ A := (idmap; issimulation_idmap).

Section UpperBound.
  Context `{Univalence} {X : Type} (F : X -> Ordinal).

  Definition limit_in (x : X) : F x -> limit F
    := fun u => class_of (limit_rel F) (x; u).

  Global Instance issimulation_limit_in (x : X) : IsSimulation (limit_in x).
  Proof.
    constructor.
    - intros u v r. exists (seg_in u r).
      exact (orderiso_inverse
               (orderiso_initial_segment_simulation seg_out (seg_in u r))).
    - intros u w. revert w. srapply Quotient_ind_hprop. intros q [b iso].
      change (segment u) in b.
      change (OrderIso (initial_segment q.2) (initial_segment (A := segment u) b)) in iso.
      apply tr. exists (seg_out b). split.
      + exact (seg_property b).
      + apply qglue.
        exact (orderiso_inverse
                 (orderiso_compose (orderiso_initial_segment_simulation seg_out b) iso)).
  Qed.

  Definition limit_is_upper_bound (x : X) : F x ≤ limit F
    := (limit_in x; issimulation_limit_in x).

  (** * 4. Example *)

  (** The inclusion of [F x] into the limit computes to a class. *)
  Example limit_in_class (x : X) (u : F x)
    : (limit_is_upper_bound x).1 u = class_of (limit_rel F) (x; u)
    := idpath.
End UpperBound.
