(** Initial segments of an ordinal: for [a : A] the ordinal
    [initial_segment a] on the elements below [a], with the inclusion
    [seg_out] a simulation; [initial_segment] is injective under
    Funext; a simulation [f] identifies the initial segment at [a] with
    the one at [f a], an order isomorphism, hence a path under
    Univalence.

    Re-proved from Coq-HoTT Sets.Ordinals (initial_segment, in_, out,
    initial_segment_property, is_simulation_out,
    isinjective_initial_segment, equiv_initial_segment_simulation,
    path_initial_segment_simulation), which is above the kernel line of
    docs/standards/kernel.md. Upstream resizes [b < a] into the
    carrier's universe with [PropResizing]; here the carrier of the
    segment lives in the join of the carrier's and the relation's
    universes, which later files constrain to coincide, so no resizing
    is assumed. Statements follow HoTT Book section 10.3: [↓a] is its
    [A/a], and its injectivity in [a] is the remark between example
    10.3.18 and definition 10.3.19; the segment along a simulation has
    no numbered counterpart there.

    Contents:
    1. The initial segment at an element, the inclusion a simulation
    2. Injectivity under Funext
    3. Along a simulation; the path under Univalence
    4. Example on [nat]

    Layer: OrderTheory.

    Provenance: Coq-HoTT; module HoTT.Sets.Ordinals (initial_segment, in_,
    out, initial_segment_property, is_simulation_out,
    isinjective_initial_segment, equiv_initial_segment_simulation,
    path_initial_segment_simulation); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 840 upstream lines; reproved.

    License: BSD 2-clause, derived from Coq-HoTT; notice in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.OrderTheory Require Import Ordinal Simulation.
Local Open Scope hierarchy_scope.

(** * 1. The initial segment at an element, the inclusion a simulation *)

Section Segment.
  Context {A : Type} `{IsOrdinal A}.

  (** The elements below [a], ordered as in [A]. *)
  Definition segment (a : A) : Type := {b : A & b < a}.

  Global Instance lt_segment (a : A) : Lt (segment a)
    := fun x y => x.1 < y.1.

  Definition seg_out {a : A} : segment a -> A := pr1.

  Definition seg_in {a : A} (b : A) (r : b < a) : segment a := (b; r).

  Definition seg_property {a : A} (x : segment a) : seg_out x < a := x.2.

  Global Instance isinjective_seg_out (a : A) : IsInjective (seg_out (a := a)).
  Proof.
    intros x y e. apply path_sigma_hprop. exact e.
  Defined. (* data: an instance whose fields are computed with *)

  Global Instance issimulation_seg_out (a : A) : IsSimulation (seg_out (a := a)).
  Proof.
    constructor.
    - intros x y r. exact r.
    - intros x b r. apply tr.
      exists (seg_in b (transitivity r (seg_property x))).
      exact (r, idpath).
  Qed.

  Global Instance isordinal_segment (a : A) : IsOrdinal (segment a)
    := @isordinal_simulation (segment a) A _ _ _ _
         (fun x y => ordinal_mere x.1 y.1) seg_out _ _.

  Definition initial_segment (a : A) : Ordinal
    := Build_Ordinal (segment a) _ _.
End Segment.

(** * 2. Injectivity under Funext *)

Section Injective.
  Context `{Funext}.

  (** Transport of a map out of an ordinal along a path of ordinals
      preserves being a simulation. *)
  Local Definition issimulation_transport {A : Type} `{Lt A}
    {B B' : Ordinal} (p : B = B') (g : B -> A) `{!IsSimulation g}
    : IsSimulation (transport (fun C : Ordinal => C -> A) p g).
  Proof.
    destruct p. exact _.
  Defined. (* data: its value is computed with *)

  Lemma seg_out_lt_of_path {A : Ordinal} (a1 a2 : A)
    (p : initial_segment a1 = initial_segment a2) (b : initial_segment a1)
    : seg_out b < a2.
  Proof.
    pose (g := transport (fun C : Ordinal => C -> A) p^ seg_out).
    assert (e : seg_out = g).
    { apply path_simulation.
      - exact _.
      - exact (issimulation_transport p^ seg_out). }
    rewrite e. unfold g.
    rewrite (transport_arrow_toconst (B := ordinal_carrier)).
    apply seg_property.
  Qed.

  Global Instance isinjective_initial_segment (A : Ordinal)
    : IsInjective (initial_segment : A -> Ordinal).
  Proof.
    intros a1 a2 p. apply extensional. intros b. split.
    - intros r. exact (seg_out_lt_of_path a1 a2 p (seg_in b r)).
    - intros r. exact (seg_out_lt_of_path a2 a1 p^ (seg_in b r)).
  Qed.
End Injective.

(** * 3. Along a simulation; the path under Univalence *)

Section AlongSimulation.
  Context {A B : Type} `{IsOrdinal A} `{IsOrdinal B}
    (f : A -> B) `{!IsSimulation f} (a : A).

  Definition seg_map : segment a -> segment (f a)
    := fun x => seg_in (f (seg_out x)) (simulation_hom f (seg_property x)).

  Definition seg_map_inv : segment (f a) -> segment a
    := fun y => let w := simulation_minimal_sig f (seg_property y) in
                seg_in w.1 (fst w.2).

  Global Instance isequiv_seg_map : IsEquiv seg_map.
  Proof.
    srapply isequiv_adjointify.
    - exact seg_map_inv.
    - intros y. apply path_sigma_hprop. cbn.
      exact (snd (simulation_minimal_sig f (seg_property y)).2).
    - intros x. apply path_sigma_hprop. cbn.
      apply (injective f).
      exact (snd (simulation_minimal_sig f
                    (simulation_hom f (seg_property x))).2).
  Defined. (* data: an instance whose fields are computed with *)

  (** The initial segment at [a] is isomorphic to the one at [f a]. *)
  Definition orderiso_initial_segment_simulation
    : OrderIso (segment a) (segment (f a)).
  Proof.
    exists (Build_Equiv _ _ seg_map _).
    intros x y. split.
    - intros r. exact (simulation_hom f r).
    - intros r. cbn in r.
      destruct (simulation_minimal_sig f r) as [c [cy e]].
      exact (transport (fun z => z < seg_out y) (injective f _ _ e) cy).
  Defined. (* data: its value is computed with *)

  Definition path_initial_segment_simulation `{Univalence}
    : initial_segment (f a) = initial_segment a
    := (path_ordinal (A := initial_segment a) (B := initial_segment (f a))
          _ orderiso_initial_segment_simulation.2)^.
End AlongSimulation.

(** * 4. Example on [nat] *)

Section Examples.
  #[local] Instance lt_nat_example : Lt nat := Spaces.Nat.Core.lt.

  (** The segment below 2 contains 0 and 1; the inclusion computes. *)
  Example seg_out_one : seg_out (seg_in (a := 2%nat) 1%nat (leq_refl 2)) = 1%nat
    := idpath.

  Example seg_map_idmap
    : seg_out (seg_map idmap 2%nat (seg_in 1%nat (leq_refl 2))) = 1%nat
    := idpath.
End Examples.
