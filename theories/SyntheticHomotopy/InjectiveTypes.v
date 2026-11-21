(** Injective and algebraically injective types. A type [D] is
    injective when every map [X -> D] merely extends along every
    embedding [X -> Y], and algebraically injective when it extends
    with a chosen extension, [lift_ai] with [is_ext_ai]. Universe
    levels are kept explicit, as the results depend on them: [u] and
    [v] bound the embeddings' domain and codomain, [w] the type, [uv]
    and the like their maxima. Contractible types are algebraically
    injective, [Empty] is not, and with univalence a universe is in
    two ways, by the left and the right Kan extension of
    [TypeFamKanExt]. Retracts and dependent products of algebraically
    injective types are algebraically injective, and an algebraically
    injective type is a retract of any type it embeds into, in
    particular of its power universe [D -> Type]. Algebraic flabbiness
    is in [AlgebraicFlabby], injectivity without resizing in
    [InjectiveMerely].

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.InjectiveTypes.InjectiveTypes, lines 1–133; the Coq-HoTT
    contributors, formalizing M. Escardó, "Injective types in univalent
    mathematics". The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here.

    Contents:
    1. Definitions and first examples
    2. Constructions with algebraically injective types

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.InjectiveTypes.InjectiveTypes
    (lines 1–133: IsInjectiveType, IsAlgebraicInjectiveType, alg_inj_contr,
    not_alg_inj_empty, alg_inj_Type_sigma, alg_inj_Type_forall,
    alg_inj_retract, alg_inj_forall, retract_alg_inj_embedding,
    retract_power_universe_alg_usuinj); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 382 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Modalities.Modality.
From Quince.SyntheticHomotopy Require Import TypeFamKanExt.

(** * 1. Definitions and first examples *)

(** Since the universe levels are important to many of the results here, we keep track of them explicitly as much as possible. Due to our inability to use the max and successor operations within proofs, we instead construct these universes and their associated posetal relations in the arguments of the functions.

In universe declarations, we use [u], [v], [w], etc. as our typical universe variables. Our convention for the max of two universes [u] and [v] is [uv], and the successor of a universe [u] is [su]. Occasionally we write [T] for a top universe which is strictly larger than all other provided universes.

We hope that later versions of Coq will allow us access to the max and successor operations and much of the cumbersome universe handling here can be greatly reduced. *)

Section UniverseStructure.
  Universes u v w uv uw vw.
  Constraint u <= uv, v <= uv, u <= uw, w <= uw, v <= vw, w <= vw.

  (** A type [D] is said to be injective if for every embedding [j : X -> Y] and every function [f : X -> D], there merely exists a [f' : Y -> D] such that [f' o j == f]. *)
  Definition IsInjectiveType@{uvw | uv <= uvw, uw <= uvw, vw <= uvw} (D : Type@{w})
    := forall (X : Type@{u}) (Y : Type@{v}) (j : X -> Y) (isem : IsEmbedding@{u v uv} j)
      (f : X -> D), merely@{uvw} (sig@{vw uw} (fun f' => f' o j == f)).

  (** A type is then algebraically injective if the same is true, but without the propositional truncation. We use a class here instead of just a sigma type to make proofs more readable. *)
  Class IsAlgebraicInjectiveType@{} (D : Type@{w}) := {
    lift_ai {X : Type@{u}} {Y : Type@{v}} (j : X -> Y) {isem : IsEmbedding@{u v uv} j} (f : X -> D)
      : Y -> D;
    is_ext_ai {X : Type@{u}} {Y : Type@{v}} (j : X -> Y) {isem} f
      : lift_ai j f o j == f;
  }.

  (** Contractible types are algebraically injective. *)
  #[export] Instance alg_inj_contr@{} (D : Type@{w}) (cD : Contr D)
    : IsAlgebraicInjectiveType@{} D.
  Proof.
    snapply Build_IsAlgebraicInjectiveType; intros X Y j isem f.
    - exact (const (center D)).
    - intros x.
      exact (contr _).
  Defined. (* data: the extensions, computed with *)

  (** [Empty] is not algebraically injective. *)
  Definition not_alg_inj_empty@{}
    : IsAlgebraicInjectiveType@{} Empty -> Empty.
  Proof.
    intros Eai.
    refine (lift_ai (Empty_rec@{v}) idmap tt).
    apply istruncmap_mapinO_tr.
    rapply mapinO_between_inO@{uv u v uv}.
  Qed.

End UniverseStructure.

Example lift_ai_alg_inj_contr (D : Type) (cD : Contr D) {X Y : Type} (j : X -> Y)
  {isem : IsEmbedding j} (f : X -> D) (y : Y)
  : @lift_ai D (alg_inj_contr D cD) X Y j isem f y = center D
  := idpath.

(** [Type@{uv}] is algebraically [u],[v]-injective in at least two ways. *)
Definition alg_inj_Type_sigma@{u v uv suv | u <= uv, v <= uv, uv < suv} `{Univalence}
  : IsAlgebraicInjectiveType@{u v suv uv suv suv} Type@{uv}.
Proof.
  snapply Build_IsAlgebraicInjectiveType; intros X Y j isem f.
  - exact (f <| j).
  - intros x.
    rapply isext_leftkanfam.
Defined. (* data: the extensions, computed with *)

Instance alg_inj_Type_forall@{u v uv suv | u <= uv, v <= uv, uv < suv} `{Univalence}
  : IsAlgebraicInjectiveType@{u v suv uv suv suv} Type@{uv}.
Proof.
  snapply Build_IsAlgebraicInjectiveType; intros X Y j isem f.
  - exact (f |> j).
  - intros x.
    rapply isext_rightkanfam.
Defined. (* data: the extensions, computed with *)

Example lift_ai_alg_inj_Type_sigma `{Univalence} {X Y : Type} (j : X -> Y)
  {isem : IsEmbedding j} (f : X -> Type)
  : @lift_ai _ alg_inj_Type_sigma X Y j isem f = (f <| j)
  := idpath.

Example lift_ai_alg_inj_Type_forall `{Univalence} {X Y : Type} (j : X -> Y)
  {isem : IsEmbedding j} (f : X -> Type)
  : @lift_ai _ alg_inj_Type_forall X Y j isem f = (f |> j)
  := idpath.

(** * 2. Constructions with algebraically injective types *)

(** Retracts of algebraically injective types are algebraically injective. *)
Definition alg_inj_retract
  @{u v w w' uv uw vw uw' vw'
  | u <= uv, v <= uv, u <= uw, w <= uw, v <= vw, w <= vw, u <= uw', v <= vw', w' <= uw', w' <= vw'}
  {D' : Type@{w'}} {D : Type@{w}} (r : D -> D') {s : D' -> D}
  (retr : r o s == idmap) (Dai : IsAlgebraicInjectiveType@{u v w uv uw vw} D)
  : IsAlgebraicInjectiveType@{u v w' uv uw' vw'} D'.
Proof.
  snapply Build_IsAlgebraicInjectiveType; intros X Y j isem f.
  - exact (r o lift_ai _ (s o f)).
  - intros x. rhs_V apply (retr (f x)).
    exact (ap r (is_ext_ai _ (s o f) x)).
Defined. (* data: the extensions, computed with *)

Section UniverseStructure.
  Universes u v w t uv uw vw tw utw vtw.
  Constraint u <= uv, u <= uw, v <= vw, v <= uv, w <= uw, w <= vw, w <= tw, t <= tw,
    uw <= utw, vw <= vtw, tw <= utw, tw <= vtw.

  (** Dependent products are algebraically injective when all their factors are. *)
  #[export] Instance alg_inj_forall@{}
    `{Funext} {A : Type@{t}} (D : A -> Type@{w})
    (Dai : forall a, IsAlgebraicInjectiveType@{u v w uv uw vw} (D a))
    : IsAlgebraicInjectiveType@{u v tw uv utw vtw} (forall a, D a).
  Proof.
    snapply Build_IsAlgebraicInjectiveType; intros X Y j isem f.
    - exact (fun y a => lift_ai _ (fun x => f x a) y).
    - intros x. funext a.
      exact (is_ext_ai _ (fun x => f x a) x).
  Defined. (* data: the extensions, computed with *)

  (** In particular, exponentials of algebraically injective types are algebraically injective. *)
  Definition alg_inj_arrow@{}
    `{Funext} {A : Type@{t}} {D : Type@{w}}
    (Dai : IsAlgebraicInjectiveType@{u v w uv uw vw} D)
    : IsAlgebraicInjectiveType@{u v tw uv utw vtw} (A -> D)
    := _.

End UniverseStructure.

Example lift_ai_alg_inj_retract {D' D : Type} (r : D -> D') {s : D' -> D}
  (retr : r o s == idmap) (Dai : IsAlgebraicInjectiveType D) {X Y : Type} (j : X -> Y)
  {isem : IsEmbedding j} (f : X -> D')
  : @lift_ai _ (alg_inj_retract r retr Dai) X Y j isem f = r o lift_ai j (s o f)
  := idpath.

Example lift_ai_alg_inj_forall `{Funext} {A : Type} (D : A -> Type)
  (Dai : forall a, IsAlgebraicInjectiveType (D a)) {X Y : Type} (j : X -> Y)
  {isem : IsEmbedding j} (f : X -> forall a, D a) (y : Y) (a : A)
  : @lift_ai _ (alg_inj_forall D Dai) X Y j isem f y a = lift_ai j (fun x => f x a) y
  := idpath.

(** Algebraically injective types are retracts of any type that they embed into. *)
Definition retract_alg_inj_embedding@{v w vw | v <= vw, w <= vw}
  (D : Type@{w}) {Y : Type@{v}} (j : D -> Y) (isem : IsEmbedding j)
  (Dai : IsAlgebraicInjectiveType@{w v w vw w vw} D)
  : { r : Y -> D & r o j == idmap }
  := (lift_ai _ idmap; is_ext_ai _ idmap).

(** Any algebraically [u],[su]-injective type [X : Type@{u}], is a retract of [X -> Type@{u}]. *)
Definition retract_power_universe_alg_usuinj@{u su | u < su} `{Univalence}
  (D : Type@{u}) (Dai : IsAlgebraicInjectiveType@{u su u su u su} D)
  : { r : (D -> Type@{u}) -> D & r o (@paths D) == idmap }
  := retract_alg_inj_embedding D (@paths D) isembedding_paths Dai.
