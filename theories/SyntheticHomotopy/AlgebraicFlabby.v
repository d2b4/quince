(** Algebraically flabby types: a type [D] is algebraically flabby
    when every map from a proposition [P] into [D] has a value [D]
    agreeing with it at every point of [P]. This holds exactly when
    every conditionally constant map into [D] is constant, and it is
    algebraic injectivity of [InjectiveTypes] with a change of
    universes, so algebraic injectivity can be resized downwards. With
    univalence the universe is algebraically flabby, by sums and by
    products. Under propositional resizing algebraic flabbiness and
    algebraic injectivity are independent of universes, and an
    algebraically injective type is a retract of a power of the
    universe; conversely, without resizing, any retract of a power of
    the universe is algebraically injective.

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.InjectiveTypes.InjectiveTypes, lines 134–296; the Coq-HoTT
    contributors, formalizing M. Escardó, "Injective types in univalent
    mathematics". The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here.

    Contents:
    1. Algebraic flabbiness and resizing constructions
    2. Algebraic flabbiness with resizing axioms

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.InjectiveTypes.InjectiveTypes
    (lines 134–296: alg_uuinj_alg_usu_inj, IsAlgebraicFlabbyType,
    cconst_is_const_cond, alg_flab_alg_inj, alg_inj_alg_flab, resize_alg_inj,
    alg_flab_Type_sigma, alg_flab_Type_forall, section AssumePropResizing,
    alg_inj_retract_power_universe); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 382 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber Truncations.Core.
From Quince.Hierarchy Require Import ConditionallyConstant.
From Quince.SyntheticHomotopy Require Import InjectiveTypes.

(** * 1. Algebraic flabbiness and resizing constructions *)
(** If [D : Type@{u}] is algebraically [u],[su]-injective, then it is algebraically [u],[u]-injective. *)
Definition alg_uuinj_alg_usu_inj
  @{u w su uw suw
  | u < su, u <= uw, w <= uw, su <= suw, w <= suw}
  (D : Type@{w}) (Dai : IsAlgebraicInjectiveType@{u su w su uw suw} D)
  : IsAlgebraicInjectiveType@{u u w u uw uw} D.
Proof.
  snapply Build_IsAlgebraicInjectiveType.
  - exact (@lift_ai D Dai).
  - exact (@is_ext_ai D Dai).
Defined. (* data: the extensions, computed with *)
(** Note that this proof is easy because of cumulativity of [Type] (which is not assumed in the original paper). *)

(** Algebraic flabbiness is a variant of algebraic injectivity, but only ranging over embeddings of propositions into the unit type. *)
Class IsAlgebraicFlabbyType@{u w} (D : Type@{w}) := {
  center_af {P : HProp@{u}} (f : P -> D) : D;
  contr_af {P : HProp@{u}} (f : P -> D) (p : P) : center_af f = f p;
}.

(** Algebraic flabbiness of a type [D] is equivalent to the statement that all conditionally constant functions [X -> D] are constant. First we give the condition, and then the two implications. *)
Definition cconst_is_const_cond@{u w uw | u <= uw, w <= uw}
  (D : Type@{w})
  := forall (X : Type@{u}) (f : X -> D),
    ConditionallyConstant@{u w uw} f -> sig@{uw uw} (fun d => forall x, d = f x).

Definition alg_flab_cconst_is_const@{u w uw | u <= uw, w <= uw}
  (D : Type@{w}) (ccond : cconst_is_const_cond@{u w uw} D)
  : IsAlgebraicFlabbyType@{u w} D.
Proof.
  snapply Build_IsAlgebraicFlabbyType; intros P f.
  - apply (ccond P f).
    apply (cconst_factors_hprop _ _ idmap f).
    reflexivity.
  - apply (ccond P f).
Defined. (* data: the chosen values, computed with *)

Definition cconst_is_const_alg_flab@{u w uw | u <= uw, w <= uw}
  (D : Type@{w}) (Daf : IsAlgebraicFlabbyType@{u w} D)
  : cconst_is_const_cond@{u w uw} D.
Proof.
  intros X f [f' e].
  srefine (center_af f'; _).
  intros x.
  exact (contr_af f' (tr x) @ e x).
Defined. (* data: a dependent pair, computed with *)

(** Algebraic flabbiness is equivalent to algebraic injectivity, with appropriate choices of universes. *)
Section UniverseStructure.
  Universes u v w uv uw vw.
  Constraint u <= uv, v <= uv, u <= uw, w <= uw, v <= vw, w <= vw.

  (** Algebraically [u],[v]-injective types are algebraically [u]-flabby. *)
  Definition alg_flab_alg_inj@{}
    {D : Type@{w}} (Dai : IsAlgebraicInjectiveType@{u v w uv uw vw} D)
    : IsAlgebraicFlabbyType@{u w} D.
  Proof.
    snapply Build_IsAlgebraicFlabbyType; intros P f.
    - srapply (lift_ai _ f tt).
    - apply is_ext_ai.
  Defined. (* data: the extensions, computed with *)

  (** Algebraically [uv]-flabby types are algebraically [u],[v]-injective. *)
  Definition alg_inj_alg_flab@{}
    {D : Type@{w}} (Daf : IsAlgebraicFlabbyType@{uv w} D)
    : IsAlgebraicInjectiveType@{u v w uv uw vw} D.
  Proof.
    snapply Build_IsAlgebraicInjectiveType; intros X Y j isem f.
    - intros y. exact (center_af (fun x : Build_HProp (hfiber j y) => f x.1)).
    - intros x. exact (contr_af _ (x; idpath (j x))).
  Defined. (* data: the extensions, computed with *)

End UniverseStructure.

(** By combining the above, we see that if [D] is algebraically [ut],[v]-injective, then it is algebraically [u],[t]-injective. *)
Definition resize_alg_inj
  @{u v w t ut uw vw tw uvt utw
  | u <= ut, u <= uw, v <= vw, v <= uvt, w <= uw, w <= vw, w <= tw,
    t <= ut, t <= tw, ut <= uvt, ut <= utw, uw <= utw, tw <= utw}
  {D : Type@{w}} (Dai : IsAlgebraicInjectiveType@{ut v w uvt utw vw} D)
  : IsAlgebraicInjectiveType@{u t w ut uw tw} D.
Proof.
  apply alg_inj_alg_flab.
  exact (alg_flab_alg_inj Dai).
Defined. (* data: the extensions, computed with *)

(** We include two direct proofs of the algebraic flabbiness of [Type], instead of combining [alg_inj_alg_flab] with the previous proofs of algebraic injectivity, for better computations later. *)
Definition alg_flab_Type_sigma@{u su | u < su} `{Univalence}
  : IsAlgebraicFlabbyType@{u su} Type@{u}.
Proof.
  snapply Build_IsAlgebraicFlabbyType; intros P A.
  - exact (sig@{u u} (fun p => A p)).
  - intros p.
    apply path_universe_uncurried.
    exact (@equiv_contr_sigma _ _ (contr_inhabited_hprop _ _)).
Defined. (* data: the chosen values, computed with *)

Instance alg_flab_Type_forall@{u su | u < su} `{Univalence}
  : IsAlgebraicFlabbyType@{u su} Type@{u}.
Proof.
  snapply Build_IsAlgebraicFlabbyType; intros P A.
  - exact (forall p : P, A p).
  - intros p.
    apply path_universe_uncurried.
    exact (@equiv_contr_forall _ _ (contr_inhabited_hprop _ _) _).
Defined. (* data: the chosen values, computed with *)

Example center_af_alg_flab_Type_sigma `{Univalence} (P : HProp) (A : P -> Type)
  : @center_af _ alg_flab_Type_sigma P A = {p : P & A p}
  := idpath.

Example center_af_alg_flab_Type_forall `{Univalence} (P : HProp) (A : P -> Type)
  : @center_af _ alg_flab_Type_forall P A = (forall p : P, A p)
  := idpath.

Example center_af_alg_flab_alg_inj {D : Type} (Dai : IsAlgebraicInjectiveType D)
  (P : HProp) (f : P -> D)
  : @center_af _ (alg_flab_alg_inj Dai) P f = lift_ai (fun _ : P => tt) f tt
  := idpath.

(** * 2. Algebraic flabbiness with resizing axioms *)

Section AssumePropResizing.
  Context `{PropResizing}.

  (** Algebraic flabbiness is independent of universes under propositional resizing. *)
  Definition universe_independent_alg_flab@{v u w}
    {D : Type@{w}} (Daf : IsAlgebraicFlabbyType@{v w} D)
    : IsAlgebraicFlabbyType@{u w} D.
  Proof.
    snapply Build_IsAlgebraicFlabbyType; intros P f;
    pose (e := (equiv_smalltype@{v u} P));
    pose (PropQ := (@istrunc_equiv_istrunc _ _ e^-1 (-1) _)).
    - exact (center_af (f o e)).
    - intros p.
      lhs apply (contr_af (f o e) (e^-1 p)).
      apply ap.
      apply eisretr.
  Defined. (* data: the chosen values, computed with *)

  (** Algebraic injectivity is independent of universes under propositional resizing. *)
  Definition universe_independent_alg_inj
    @{u v w u' v' uv uw vw u'v' u'w v'w
    | u <= uv, v <= uv, u <= uw, w <= uw, v <= vw, w <= vw,
      u' <= u'v', v' <= u'v', u' <= u'w, w <= u'w, v' <= v'w, w <= v'w}
    {D : Type@{w}} (Dai : IsAlgebraicInjectiveType@{u v w uv uw vw} D)
    : IsAlgebraicInjectiveType@{u' v' w u'v' u'w v'w} D.
  Proof.
    apply alg_inj_alg_flab.
    apply universe_independent_alg_flab@{u u'v' w}.
    exact (alg_flab_alg_inj Dai).
  Defined. (* data: the extensions, computed with *)

  (** Any algebraically injective type [D : Type@{u}] is a retract of [X -> Type@{u}] with [X : Type@{u}]. This is a universe independent version of [retract_power_universe_alg_usuinj]. *)
  Definition retract_power_universe_alg_inj@{u su | u < su} `{Univalence}
    {D : Type@{u}} (Dai : IsAlgebraicInjectiveType@{u u u u u u} D)
    : exists (X : Type@{u}) (s : D -> (X -> Type@{u})) (r : (X -> Type@{u}) -> D), r o s == idmap.
  Proof.
    refine (D; _).
    refine (@paths D; _).
    apply (retract_power_universe_alg_usuinj D).
    exact (universe_independent_alg_inj@{u u u u su u u u su u su} Dai).
  Defined. (* data: the retraction, computed with *)

End AssumePropResizing.

(** Any retract of a type family [X -> Type@{u}] is algebraically injective. This is the opposite result as above, classifying algebraically injective types, independent of universes. It should be noted that this direction of the if and only if does not depend on propositional resizing. *)
Definition alg_inj_retract_power_universe@{u su | u < su}
  `{Univalence} (D : Type@{u}) {X : Type@{u}} {s : D -> (X -> Type@{u})}
  (r : (X -> Type@{u}) -> D) (retr : r o s == idmap)
  : IsAlgebraicInjectiveType@{u u u u u u} D.
Proof.
  apply (alg_inj_retract r retr).
  rapply alg_inj_arrow.
Defined. (* data: the extensions, computed with *)
