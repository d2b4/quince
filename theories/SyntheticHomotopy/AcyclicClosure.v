(** Closure properties of acyclic maps. Since the acyclic maps are the
    epimorphisms (SyntheticHomotopy/AcyclicMap), they compose and
    cancel on the right ([isacyclicmap_compose],
    [isacyclicmap_cancelR]). They are stable under pushout: if [f] is
    acyclic, so is the map [pushr] opposite it into [Pushout f g]
    ([isacyclicmap_pushr]), since a map out of the pushout is a map
    [r] out of the other corner with a map [l] such that
    [l o f == r o g], and there is at most one such [l] when
    precomposition with [f] is an embedding. They are stable under
    pullback, the fibres of a pullback's projection being fibres of the
    opposite map ([isacyclicmap_pullback_pr1], and
    [isacyclicmap_ispullback] for any pullback square). A retract of an
    acyclic map, in the category of arrows, is acyclic, its fibres
    being retracts of fibres ([isacyclicmap_retract]).

    Adapted from agda-unimath (commit 75518656), module
    synthetic-homotopy-theory.acyclic-maps, lines 311–500 and 561–576
    ([is-acyclic-map-comp], [is-acyclic-map-left-factor],
    [is-acyclic-map-vertical-map-cocone-is-pushout],
    [is-acyclic-map-horizontal-map-cocone-is-pushout],
    [is-acyclic-map-vertical-map-cone-is-pullback],
    [is-acyclic-map-horizontal-map-cone-is-pullback],
    [is-acyclic-map-retract-of]); Fredrik Bakke, Tom de Jong, Egbert
    Rijke, Vojtěch Štěpančík and the agda-unimath contributors.
    Restated: pushouts are the kernel's [Pushout f g], not any pushout
    square, and upstream's argument by pasting pushout squares is
    replaced by computing the fibres of [pushr]'s precomposition map; a
    retract of arrows is given by its maps, homotopies and coherence,
    not as a record.

    Contents:
    1. Composition and cancellation
    2. Pushouts
    3. Pullbacks
    4. Retracts of arrows

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module synthetic-homotopy-theory.acyclic-maps,
    lines 311–500 and 561–576 (`is-acyclic-map-comp`,
    `is-acyclic-map-left-factor`,
    `is-acyclic-map-vertical-map-cocone-is-pushout`,
    `is-acyclic-map-horizontal-map-cocone-is-pushout`,
    `is-acyclic-map-vertical-map-cone-is-pullback`,
    `is-acyclic-map-horizontal-map-cone-is-pullback`,
    `is-acyclic-map-retract-of`); commit
    75518656f287c203b41cb7f71df46e02b987a084; 586 upstream lines; adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types HFiber Colimits.Pushout Limits.Pullback.
From Quince.SyntheticHomotopy Require Import Acyclic Epimorphism AcyclicMap.

(** * 1. Composition and cancellation *)

Definition isacyclicmap_compose `{Funext} {A B C : Type} (g : B -> C) (f : A -> B)
  : IsAcyclicMap g -> IsAcyclicMap f -> IsAcyclicMap (g o f).
Proof.
  intros ag af.
  apply (snd (isacyclicmap_iff_isepimorphism (g o f))).
  exact (isepimorphism_compose g f (fst (isacyclicmap_iff_isepimorphism g) ag)
           (fst (isacyclicmap_iff_isepimorphism f) af)).
Qed.

(** If [g o f] and [f] are acyclic, so is [g]. *)
Definition isacyclicmap_cancelR `{Funext} {A B C : Type} (g : B -> C) (f : A -> B)
  : IsAcyclicMap (g o f) -> IsAcyclicMap f -> IsAcyclicMap g.
Proof.
  intros ac af.
  apply (snd (isacyclicmap_iff_isepimorphism g)).
  exact (isepimorphism_cancelR g f (fst (isacyclicmap_iff_isepimorphism (g o f)) ac)
           (fst (isacyclicmap_iff_isepimorphism f) af)).
Qed.

(** * 2. Pushouts *)

Section Pushouts.
  Context `{Funext} {S A B : Type} (f : S -> A) (g : S -> B).

  (** For [r : B -> X], the maps [l : A -> X] with [l o f == r o g]. *)
  Local Definition pushr_fibre (X : Type) (r : B -> X) : Type
    := {l : A -> X & forall s, l (f s) = r (g s)}.

  (** They form the fibre of precomposition with [f] over [r o g]. *)
  Local Definition ishprop_pushr_fibre (ef : IsEpimorphism f) (X : Type) (r : B -> X)
    : IsHProp (pushr_fibre X r).
  Proof.
    pose proof (ef X (r o g)) as i.
    exact (istrunc_equiv_istrunc _
             (equiv_functor_sigma_id (fun l => equiv_path_arrow (l o f) (r o g)))^-1).
  Qed.

  (** A map out of the pushout as the map [r] out of [B] and the rest. *)
  Local Definition pushout_split (X : Type) (h : Pushout f g -> X)
    : {r : B -> X & pushr_fibre X r}
    := (h o pushr; (h o pushl; fun s => ap h (pglue s))).

  Local Definition isequiv_pushout_split (X : Type) : IsEquiv (pushout_split X).
  Proof.
    pose (t := fun w : {psh : (A -> X) * (B -> X) & forall s, fst psh (f s) = snd psh (g s)}
               => (snd w.1; (fst w.1; w.2)) : {r : B -> X & pushr_fibre X r}).
    assert (it : IsEquiv t).
    { snapply isequiv_adjointify.
      - exact (fun v => ((v.2.1, v.1); v.2.2)).
      - intros [r [l p]]; reflexivity.
      - intros [[l r] p]; reflexivity. }
    exact (isequiv_compose (equiv_pushout_unrec f g X) t).
  Qed.

  Theorem isepimorphism_pushr : IsEpimorphism f -> IsEpimorphism (@pushr S A B f g).
  Proof.
    intros ef X.
    pose proof (isequiv_pushout_split X) as i.
    assert (es : IsEmbedding (pushout_split X)) by exact (fun k => _).
    assert (ep : IsEmbedding (pr1 : {r : B -> X & pushr_fibre X r} -> (B -> X))).
    { intro r. pose proof (ishprop_pushr_fibre ef X r) as j.
      exact (istrunc_equiv_istrunc _ (hfiber_fibration r (pushr_fibre X))). }
    exact (istruncmap_compose (-1) (pushout_split X) pr1).
  Qed.

  Theorem isacyclicmap_pushr : IsAcyclicMap f -> IsAcyclicMap (@pushr S A B f g).
  Proof.
    intro ac.
    apply (snd (isacyclicmap_iff_isepimorphism _)).
    exact (isepimorphism_pushr (fst (isacyclicmap_iff_isepimorphism f) ac)).
  Qed.

End Pushouts.

(** The other side, through the symmetry of the pushout. *)
Theorem isacyclicmap_pushl `{Funext} {S A B : Type} (f : S -> A) (g : S -> B)
  : IsAcyclicMap g -> IsAcyclicMap (@pushl S A B f g).
Proof.
  intro ac.
  apply (snd (isacyclicmap_iff_isepimorphism _)).
  exact (isepimorphism_compose (pushout_sym_map (f := g) (g := f)) pushr
           (isepimorphism_isequiv _ (H0 := equiv_isequiv pushout_sym))
           (isepimorphism_pushr g f (fst (isacyclicmap_iff_isepimorphism g) ac))).
Qed.

(** Splitting a map out of the pushout takes its restriction to the
    corner [B] first. *)
Example pushout_split_pr1 `{Funext} {S A B X : Type} (f : S -> A) (g : S -> B)
  (h : Pushout f g -> X) (b : B)
  : (pushout_split f g X h).1 b = h (pushr b)
  := idpath.

(** * 3. Pullbacks *)

(** The first projection of [Pullback k g] has the fibres of [g]. *)
Definition isacyclicmap_pullback_pr1 {B C D : Type} (k : B -> D) (g : C -> D)
  : IsAcyclicMap g -> IsAcyclicMap (@pullback_pr1 D B C k g)
  := fun ac b => isacyclic_equiv (hfiber_pullback_along k g b) (ac (k b)).

Definition isacyclicmap_pullback_pr2 {B C D : Type} (k : B -> D) (g : C -> D)
  : IsAcyclicMap k -> IsAcyclicMap (@pullback_pr2 D B C k g)
  := fun ac c => isacyclic_equiv (hfiber_pullback_along' g k c) (ac (g c)).

(** For any pullback square [p : k o f == g o h], [f] is acyclic when
    [g] is, and [h] when [k] is. *)
Theorem isacyclicmap_ispullback `{Funext} {A B C D : Type}
  {f : A -> B} {g : C -> D} {h : A -> C} {k : B -> D}
  (p : k o f == g o h) (ip : IsPullback p)
  : (IsAcyclicMap g -> IsAcyclicMap f) * (IsAcyclicMap k -> IsAcyclicMap h).
Proof.
  pose proof (isacyclicmap_isequiv (pullback_corec p) (H := ip)) as ae.
  split; intro ac.
  - exact (isacyclicmap_compose pullback_pr1 (pullback_corec p)
             (isacyclicmap_pullback_pr1 k g ac) ae).
  - exact (isacyclicmap_compose pullback_pr2 (pullback_corec p)
             (isacyclicmap_pullback_pr2 k g ac) ae).
Qed.

(** * 4. Retracts of arrows *)

(** [f] is a retract of [g] when there are squares [i] from [f] to [g]
    and [r] back, retractions [HA] and [HB] on the corners, and the
    composite square agrees with [HB] along [HA] ([K]). Each fibre of
    [f] is then a retract of a fibre of [g]. *)
Theorem isacyclicmap_retract {A B X Y : Type} (f : A -> B) (g : X -> Y)
  (iA : A -> X) (iB : B -> Y) (i : iB o f == g o iA)
  (rA : X -> A) (rB : Y -> B) (r : rB o g == f o rA)
  (HA : rA o iA == idmap) (HB : rB o iB == idmap)
  (K : forall a, (ap rB (i a) @ r (iA a)) @ ap f (HA a) = HB (f a))
  : IsAcyclicMap g -> IsAcyclicMap f.
Proof.
  intros ac b.
  srefine (isacyclic_retract (B := hfiber g (iB b)) _ _ _ (ac (iB b))).
  - exact (fun w => (iA w.1; (i w.1)^ @ ap iB w.2)).
  - exact (fun w => (rA w.1; (r w.1)^ @ ap rB w.2 @ HB b)).
  - intros [a q]; destruct q; cbn.
    snapply path_hfiber.
    + exact (HA a).
    + rewrite concat_p1, ap_V, <- (K a).
      cbn; rewrite concat_p1, <- inv_pp, concat_V_pp; reflexivity.
Qed.
