(** Induction over families of classes. Under set-level choice on [I],
    a function out of [forall i, A i / R i] may be defined on families
    of representatives, respecting the relations pointwise
    ([choose_quotient_ind], [choose_quotient_rec]), with their
    computation rules ([choose_quotient_ind_compute],
    [choose_quotient_rec_compute]); this generalises the quotient's
    two-variable recursion [quotient_rec2]. The proof goes through
    QuotientChoice's [has_quotient_choice_tr0choice].

    Adapted from Coq-HoTT (commit fd312335), module
    Colimits.Quotient.Choice (lines 170–325); the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Colimits.Quotient.Choice (lines 170–325:
    choose_quotient_ind, choose_quotient_rec and their computation rules);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 137 upstream lines;
    adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.HSet Truncations.Core
  Colimits.Quotient.
From Quince.Hierarchy Require Import Projective.
From Quince.SyntheticHomotopy Require Import QuotientChoice.

(** Under set-level choice on [I], a function out of
    [forall i, A i / R i] is defined on families of representatives,
    compatibly with the relations; this generalises the quotient's
    two-variable recursion [quotient_rec2]. *)
Section choose_quotient_ind.
  Context `{Univalence}
    {I : Type} `{!HasTrChoice 0 I}
    {A : I -> Type} `{!forall i, IsHSet (A i)}
    (R : forall i, Relation (A i))
    `{!forall i, is_mere_relation (A i) (R i)}
    {rR : forall i, Reflexive (R i)}
    {sR : forall i, Symmetric (R i)}
    {tR : forall i, Transitive (R i)}.

  (** The constructor [qglue] for families of classes. *)
  Definition qglue_forall
    (f g : forall i, A i) (r : forall i, R i (f i) (g i))
    : (fun i => class_of (R i) (f i)) = (fun i => class_of (R i) (g i)).
  Proof.
    funext s.
    by apply qglue.
  Defined. (* computes: a path transported along by [ChooseProp] *)

  Example ap_qglue_forall (f g : forall i, A i) (r : forall i, R i (f i) (g i))
    (i : I)
    : apD10 (qglue_forall f g r) i = qglue (r i).
  Proof.
    unfold qglue_forall; exact (apD10_path_forall _ _ _ i).
  Qed.

  (** Rather than an inhabitant of [P g], an inhabitant of the
      proposition [ChooseProp P a g]: one that is merely the transport
      of [a f] for some family of representatives [f] of [g],
      compatibly with every other. *)
  Local Definition ChooseProp
    (P : (forall i, A i / R i) -> Type) `{!forall g, IsHSet (P g)}
    (a : forall (f : forall i, A i), P (fun i => class_of (R i) (f i)))
    (g : forall i, A i / R i)
    : Type
    := {b : P g
       | merely (exists (f : forall i, A i)
                        (q : g = fun i => class_of (R i) (f i)),
                 forall (f' : forall i, A i)
                        (r : forall i, R i (f i) (f' i)),
                 qglue_forall f f' r # q # b = a f')}.

  Local Instance ishprop_choose_quotient_ind_chooseprop
    (P : (forall i, A i / R i) -> Type) `{!forall g, IsHSet (P g)}
    (a : forall (f : forall i, A i), P (fun i => class_of (R i) (f i)))
    (g : forall i, A i / R i)
    : IsHProp (ChooseProp P a g).
  Proof.
    apply ishprop_sigma_disjoint.
    intros x y h1 h2.
    strip_truncations.
    destruct h1 as [f1 [q1 p1]].
    destruct h2 as [f2 [q2 p2]].
    specialize (p1 f1 (fun i => rR i (f1 i))).
    set (pR := fun i =>
                related_quotient_paths (R i) _ _ (ap (fun h => h i) q2^
                @ ap (fun h => h i) q1)).
    specialize (p2 f1 pR).
    do 2 apply moveL_transport_V in p1.
    do 2 apply moveL_transport_V in p2.
    refine (p1 @ _ @ p2^).
    apply moveR_transport_p.
    rewrite inv_V.
    rewrite <- transport_pp.
    apply moveR_transport_p.
    rewrite inv_V.
    do 2 rewrite <- transport_pp.
    set (pa := (qglue_forall f2 f1 pR)^
               @ (q2^ @ q1 @ qglue_forall f1 f1 _)).
    by induction (hset_path2 idpath pa).
  Qed.

  (** [ChooseProp P a g] is a proposition, so the truncation of
      [has_quotient_choice_tr0choice] may be stripped to prove it. *)
  Local Definition chooseprop_quotient_ind
    (P : (forall i, A i / R i) -> Type) `{!forall g, IsHSet (P g)}
    (a : forall (f : forall i, A i), P (fun i => class_of (R i) (f i)))
    (E : forall (f f' : forall i, A i) (r : forall i, R i (f i) (f' i)),
         qglue_forall f f' r # a f = a f')
    (g : forall i, A i / R i)
    : ChooseProp P a g.
  Proof.
    pose proof
      (has_quotient_choice_tr0choice I _ A _ R _ _ _ _ g) as h.
    strip_truncations.
    destruct h as [h p].
    apply path_forall in p.
    refine (transport _ p _).
    exists (a h).
    apply tr.
    exists h.
    exists 1.
    apply E.
  Defined. (* data: [choose_quotient_ind] is its first projection *)

  (** The induction principle, a generalisation of [quotient_rec2]. *)
  Definition choose_quotient_ind
    (P : (forall i, A i / R i) -> Type) `{!forall g, IsHSet (P g)}
    (a : forall (f : forall i, A i), P (fun i => class_of (R i) (f i)))
    (E : forall (f f' : forall i, A i) (r : forall i, R i (f i) (f' i)),
         qglue_forall f f' r # a f = a f')
    (g : forall i, A i / R i)
    : P g
    := (chooseprop_quotient_ind P a E g).1.

  (** Its specialisation to a family of propositions. *)
  Definition choose_quotient_ind_prop
    (P : (forall i, A i / R i) -> Type) `{!forall g, IsHProp (P g)}
    (a : forall (f : forall i, A i), P (fun i => class_of (R i) (f i)))
    (g : forall i, A i / R i)
    : P g.
  Proof.
    refine (choose_quotient_ind P a _ g). intros. apply path_ishprop.
  Defined. (* data: a section, by choose_quotient_ind *)

  (** The recursion principle. *)
  Definition choose_quotient_rec
    {B : Type} `{!IsHSet B} (a : (forall i, A i) -> B)
    (E : forall (f f' : forall i, A i),
         (forall i, R i (f i) (f' i)) -> a f = a f')
    (g : forall i, A i / R i)
    : B
    := choose_quotient_ind (fun _ => B) a
        (fun f f' r => transport_const _ _ @ E f f' r) g.

  (** The computation rule of [choose_quotient_ind]. *)
  Lemma choose_quotient_ind_compute
    (P : (forall i, A i / R i) -> Type) `{!forall g, IsHSet (P g)}
    (a : forall (f : forall i, A i), P (fun i => class_of (R i) (f i)))
    (E : forall (f f' : forall i, A i) (r : forall i, R i (f i) (f' i)),
         qglue_forall f f' r # a f = a f')
    (f : forall i, A i)
    : choose_quotient_ind P a E (fun i => class_of (R i) (f i)) = a f.
  Proof.
    refine (Trunc_ind (fun a => (_ a).1 = _) _ _). cbn.
    intros [f' p].
    rewrite transport_sigma.
    set (p' := fun x => related_quotient_paths (R x) _ _ (p x)).
    assert (p = (fun i => qglue (p' i))) as pE.
    - funext x. apply hset_path2.
    - rewrite pE. apply E.
  Qed.

  (** The computation rule of [choose_quotient_rec]. *)
  Lemma choose_quotient_rec_compute
    {B : Type} `{!IsHSet B} (a : (forall i, A i) -> B)
    (E : forall (f f' : forall i, A i),
         (forall i, R i (f i) (f' i)) -> a f = a f')
    (f : forall i, A i)
    : choose_quotient_rec a E (fun i => class_of (R i) (f i)) = a f.
  Proof.
    apply (choose_quotient_ind_compute (fun _ => B)).
  Qed.

  (** A function of representatives that ignores them descends to the
      same constant. *)
  Example choose_quotient_rec_const {B : Type} `{!IsHSet B} (b : B)
    (f : forall i, A i)
    : choose_quotient_rec (fun _ => b) (fun _ _ _ => idpath)
        (fun i => class_of (R i) (f i)) = b
    := choose_quotient_rec_compute _ _ f.

End choose_quotient_ind.
