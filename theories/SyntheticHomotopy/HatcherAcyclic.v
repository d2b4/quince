(** Hatcher's acyclic type. A Hatcher algebra is a pointed type with
    the structure of SyntheticHomotopy/HatcherStructure
    ([HatcherAlgebra]); a homomorphism is a pointed map carrying the
    two loops to the two loops and the two identifications to the two
    identifications ([IsHatcherHom], [HatcherHom]). Hatcher's acyclic
    type is the initial algebra ([IsInitialHatcher]); upstream, too,
    takes it through this universal property rather than constructing
    it. For a fixed pointed map [f], the structures on the codomain
    with [f] a homomorphism form a contractible type
    ([contr_ishatcherhom]), so for an initial algebra [A] the pointed
    maps [A ->* B] are the structures on [B]
    ([equiv_pmap_hatcher_initial]). Pointed maps from the suspension of
    [A] into [X] are then the structures on [loops X], which are unique
    (SyntheticHomotopy/HatcherStructure); a pointed type all of whose
    pointed maps out are unique is contractible ([contr_pmap_out_contr]),
    so the suspension of [A] is contractible and [A] is acyclic
    ([isacyclic_initial_hatcher]).

    Adapted from agda-unimath (commit 75518656), module
    synthetic-homotopy-theory.hatchers-acyclic-type
    ([algebra-Hatcher-Acyclic-Type],
    [is-hom-pointed-map-algebra-Hatcher-Acyclic-Type'],
    [hom-algebra-Hatcher-Acyclic-Type],
    [is-initial-algebra-Hatcher-Acyclic-Type],
    [is-torsorial-is-hom-pointed-map-algebra-Hatcher-Acyclic-Type'],
    [equiv-pointed-map-Hatcher-Acyclic-Type],
    [is-acyclic-is-initial-algebra-Hatcher-Acyclic-Type]) and
    structured-types.pointed-universal-property-contractible-types
    ([is-contr-universal-property-contr-Pointed-Type], re-proved here:
    the identity equals the constant map); Fredrik Bakke,
    Tom de Jong, Egbert Rijke, Vojtěch Štěpančík and the agda-unimath
    contributors. Restated: a homomorphism's two coherences are solved
    for the codomain's identifications, upstream's primed form, which
    upstream shows equivalent to its commuting squares; the equivalence
    [A ->* B <~> HatcherStructure B] is not identified with the
    structure a pointed map induces.

    Contents:
    1. Homomorphisms of Hatcher algebras
    2. Initial algebras and pointed maps out of them
    3. Hatcher's acyclic type is acyclic

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module
    synthetic-homotopy-theory.hatchers-acyclic-type
    (`algebra-Hatcher-Acyclic-Type`,
    `is-hom-pointed-map-algebra-Hatcher-Acyclic-Type'`,
    `hom-algebra-Hatcher-Acyclic-Type`,
    `is-initial-algebra-Hatcher-Acyclic-Type`,
    `is-torsorial-is-hom-pointed-map-algebra-Hatcher-Acyclic-Type'`,
    `equiv-pointed-map-Hatcher-Acyclic-Type`,
    `is-acyclic-is-initial-algebra-Hatcher-Acyclic-Type`),
    structured-types.pointed-universal-property-contractible-types
    (`is-contr-universal-property-contr-Pointed-Type`); commit
    75518656f287c203b41cb7f71df46e02b987a084; 504, 127 upstream lines;
    adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.
From Quince.Algebra Require Import OoGroup.
From Quince.SyntheticHomotopy Require Import Acyclic HatcherStructure PointedSusp.

Local Open Scope pointed_scope.

(** * 1. Homomorphisms of Hatcher algebras *)

Section Hom.
  Context {A B : pType} (σ : HatcherStructure A) (f : A ->* B).

  Let a1 := σ.1.
  Let a2 := σ.2.1.
  Let r1 := fst σ.2.2.
  Let r2 := snd σ.2.2.

  (** The identifications [f] carries [σ]'s to, along [u] and [v]. *)
  Definition hatcher_hom_first {b1 b2 : loops B}
    (u : loops_fun f a1 = b1) (v : loops_fun f a2 = b2)
    : loop_power 5%nat b1 = loop_power 3%nat b2
    := (loops_fun_power f 5 a1 @ ap (loop_power 5) u)^
       @ (ap (loops_fun f) r1 @ (loops_fun_power f 3 a2 @ ap (loop_power 3) v)).

  Definition hatcher_hom_second {b1 b2 : loops B}
    (u : loops_fun f a1 = b1) (v : loops_fun f a2 = b2)
    : loop_power 3%nat b2 = loop_power 2%nat (b1 @ b2)
    := (loops_fun_power f 3 a2 @ ap (loop_power 3) v)^
       @ (ap (loops_fun f) r2 @ (loops_fun_power f 2 (a1 @ a2)
            @ ap (loop_power 2) (loops_fun_pp f a1 a2 @ concat2 u v))).

  Definition IsHatcherHom (τ : HatcherStructure B) : Type
    := {u : loops_fun f a1 = τ.1 & {v : loops_fun f a2 = τ.2.1 &
         ((hatcher_hom_first u v = fst τ.2.2)
          * (hatcher_hom_second u v = snd τ.2.2))%type}}.

  (** There is exactly one structure on [B] making [f] a homomorphism. *)
  Definition contr_ishatcherhom : Contr {τ : HatcherStructure B & IsHatcherHom τ}.
  Proof.
    snapply Build_Contr.
    - exact ((loops_fun f a1; (loops_fun f a2; (hatcher_hom_first 1 1, hatcher_hom_second 1 1)));
             (1; (1; (1, 1)))).
    - intros [[b1 [b2 [s1 s2]]] [u [v [q1 q2]]]]; cbn in *.
      destruct u, v, q1, q2. reflexivity.
  Defined. (* computes: its centre is the induced structure, as the Example below checks *)

End Hom.

Example contr_ishatcherhom_center {A B : pType} (σ : HatcherStructure A) (f : A ->* B)
  : (center _ (H := contr_ishatcherhom σ f)).1.1 = loops_fun f σ.1
  := idpath.

Definition HatcherAlgebra : Type := {A : pType & HatcherStructure A}.

Definition HatcherHom (A B : HatcherAlgebra) : Type
  := {f : A.1 ->* B.1 & IsHatcherHom A.2 f B.2}.

(** The trivial algebra on the unit type. *)
Example hatcher_algebra_unit : HatcherAlgebra
  := (pUnit; hatcher_structure_trivial pUnit).

(** * 2. Initial algebras and pointed maps out of them *)

Definition IsInitialHatcher (A : HatcherAlgebra) : Type
  := forall B : HatcherAlgebra, Contr (HatcherHom A B).

(** A pointed map out of an initial algebra is a structure on its
    codomain: both are the pairs of a structure and a homomorphism
    into it. *)
Definition equiv_pmap_hatcher_initial (A : HatcherAlgebra) (i : IsInitialHatcher A)
  (B : pType)
  : (A.1 ->* B) <~> HatcherStructure B.
Proof.
  refine (equiv_sigma_contr (fun τ : HatcherStructure B => HatcherHom A (B; τ))
            (H := fun τ => i (B; τ)) oE _).
  refine (equiv_sigma_symm
            (fun (f : A.1 ->* B) (τ : HatcherStructure B) => IsHatcherHom A.2 f τ) oE _).
  exact (equiv_inverse (equiv_sigma_contr
           (fun f => {τ : HatcherStructure B & IsHatcherHom A.2 f τ})
           (H := fun f => contr_ishatcherhom A.2 f))).
Defined. (* data: an equivalence, composed in the next section *)

(** * 3. Hatcher's acyclic type is acyclic *)

(** A pointed type is contractible when its pointed maps out are
    unique: the identity is then the constant map. *)
Definition contr_pmap_out_contr {P : pType} (c : forall X : pType, Contr (P ->* X))
  : Contr P.
Proof.
  pose (e := @path_contr _ (c P) pmap_idmap pconst).
  exact (Build_Contr _ (point P) (fun x => (ap (fun g : P ->* P => g x) e)^)).
Defined. (* computes: its centre is the base point *)

Example contr_pmap_out_contr_center {P : pType} (c : forall X : pType, Contr (P ->* X))
  : center P (H := contr_pmap_out_contr c) = point P
  := idpath.

Theorem isacyclic_initial_hatcher `{Funext} (A : HatcherAlgebra) (i : IsInitialHatcher A)
  : IsAcyclicType A.1.
Proof.
  apply (contr_pmap_out_contr (P := psusp A.1)).
  intro X.
  pose proof (contr_hatcher_loops X).
  refine (contr_equiv' (HatcherStructure (loops X)) _).
  exact (equiv_inverse (equiv_pmap_hatcher_initial A i (loops X) oE loop_susp_adjoint_book A.1 X)).
Qed.
