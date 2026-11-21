(** Acyclic maps. A map is acyclic when each of its fibres is an
    acyclic type ([IsAcyclicMap]). Since the fibres of the codiagonal
    are the suspensions of the fibres (SyntheticHomotopy/Codiagonal), a
    map is acyclic exactly when its codiagonal is an equivalence, and so
    exactly when it is an epimorphism
    ([isacyclicmap_iff_isepimorphism]). A type is acyclic exactly when
    its map to [Unit] is ([isacyclic_iff_isacyclicmap_const_tt]), and so
    exactly when the constant map [X -> (A -> X)] is an embedding for
    every type [X] ([isacyclic_iff_isembedding_const]): a type is
    acyclic when maps out of it are determined, up to a unique path,
    by being constant.

    Adapted from agda-unimath (commit 75518656), module
    synthetic-homotopy-theory.acyclic-maps, lines 1–195
    ([is-acyclic-map], [is-prop-is-acyclic-map],
    [is-acyclic-map-is-epimorphism], [is-epimorphism-is-acyclic-map],
    [is-acyclic-map-terminal-map-is-acyclic],
    [is-acyclic-is-acyclic-map-terminal-map],
    [is-emb-diagonal-exponential-is-acyclic],
    [is-acyclic-is-emb-diagonal-exponential]); Fredrik Bakke, Tom de
    Jong, Egbert Rijke, Vojtěch Štěpančík and the agda-unimath
    contributors.

    Contents:
    1. Acyclic maps
    2. Acyclic maps are the epimorphisms
    3. Acyclic types through their maps

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module synthetic-homotopy-theory.acyclic-maps,
    lines 1–195 (`is-acyclic-map`, `is-acyclic-map-is-epimorphism`,
    `is-epimorphism-is-acyclic-map`, `is-acyclic-map-terminal-map-is-acyclic`,
    `is-emb-diagonal-exponential-is-acyclic` and converses); commit
    75518656f287c203b41cb7f71df46e02b987a084; 586 upstream lines; adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types HFiber.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.
From Quince.SyntheticHomotopy Require Import Acyclic Codiagonal Epimorphism.

(** * 1. Acyclic maps *)

Definition IsAcyclicMap {A B : Type} (f : A -> B) : Type
  := forall b, IsAcyclicType (hfiber f b).

Definition ishprop_isacyclicmap `{Funext} {A B : Type} (f : A -> B)
  : IsHProp (IsAcyclicMap f)
  := istrunc_forall.

(** An equivalence is acyclic: its fibres are contractible. *)
Definition isacyclicmap_isequiv {A B : Type} (f : A -> B) `{IsEquiv _ _ f}
  : IsAcyclicMap f
  := fun b => isacyclic_contr _.

(** The centre of the suspension of a fibre of the identity is its
    north pole. *)
Example isacyclicmap_idmap_center (A : Type) (a : A)
  : center _ (H := isacyclicmap_isequiv (idmap : A -> A) a) = North
  := idpath.

(** * 2. Acyclic maps are the epimorphisms *)

Definition isacyclicmap_iff_isequiv_codiagonal {A B : Type} (f : A -> B)
  : IsAcyclicMap f <-> IsEquiv (codiagonal_map f)
  := (snd (isequiv_codiagonal_iff f), fst (isequiv_codiagonal_iff f)).

Theorem isacyclicmap_iff_isepimorphism `{Funext} {A B : Type} (f : A -> B)
  : IsAcyclicMap f <-> IsEpimorphism f.
Proof.
  split.
  - intro ac. apply (snd (isepimorphism_iff_isequiv_codiagonal f)).
    exact (fst (isacyclicmap_iff_isequiv_codiagonal f) ac).
  - intro e. apply (snd (isacyclicmap_iff_isequiv_codiagonal f)).
    exact (fst (isepimorphism_iff_isequiv_codiagonal f) e).
Qed.

(** * 3. Acyclic types through their maps *)

(** The fibre of [A -> Unit] is [A]. *)
Definition equiv_hfiber_const_tt (A : Type) (u : Unit) : hfiber (const_tt A) u <~> A
  := equiv_sigma_contr (fun a : A => const_tt A a = u).

Definition isacyclic_iff_isacyclicmap_const_tt (A : Type)
  : IsAcyclicType A <-> IsAcyclicMap (const_tt A).
Proof.
  split.
  - intros ac u. exact (isacyclic_equiv (equiv_hfiber_const_tt A u) ac).
  - intro ac. exact (isacyclic_equiv' (equiv_hfiber_const_tt A tt) (ac tt)).
Qed.

(** A type [A] is acyclic exactly when, for every type [X], the
    constant map [X -> (A -> X)] is an embedding. It is precomposition
    with [A -> Unit] after the equivalence [X <~> (Unit -> X)]. *)
Theorem isacyclic_iff_isembedding_const `{Funext} (A : Type)
  : IsAcyclicType A <-> (forall X : Type, IsEmbedding (fun (x : X) (_ : A) => x)).
Proof.
  split.
  - intros ac X.
    pose proof (fst (isacyclicmap_iff_isepimorphism (const_tt A))
                  (fst (isacyclic_iff_isacyclicmap_const_tt A) ac) X) as e.
    assert (eu : IsEmbedding (fun (x : X) (_ : Unit) => x)) by exact (fun y => _).
    exact (istruncmap_compose (-1) (fun (x : X) (_ : Unit) => x)
             (fun h : Unit -> X => h o const_tt A)).
  - intro c.
    apply (snd (isacyclic_iff_isacyclicmap_const_tt A)).
    apply (snd (isacyclicmap_iff_isepimorphism (const_tt A))).
    intro X.
    pose proof (c X) as e.
    assert (eu : IsEmbedding (fun h : Unit -> X => h tt)).
    { pose proof (isequiv_inverse (equiv_arrow_from_contr Unit X)) as i.
      pose proof (equiv_isequiv (equiv_arrow_from_contr Unit X)) as j.
      exact (fun y => _). }
    exact (istruncmap_compose (-1) (fun h : Unit -> X => h tt) (fun (x : X) (_ : A) => x)).
Qed.
