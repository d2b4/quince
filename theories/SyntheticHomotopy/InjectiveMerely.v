(** Injectivity in terms of algebraic injectivity, without
    resizing. An algebraically injective type is injective, and so is
    one merely algebraically injective; retracts and powers of
    injective types are injective, and an injective type is merely a
    retract of any type it embeds into. A type [u],[su]-injective in
    [Type@{u}] is merely algebraically [u],[u]-injective. Excluded
    middle holds exactly when every pointed type is algebraically
    flabby: with it a pointed type is, and conversely the flabbiness of
    [P + ~P + Unit] decides the proposition [P].

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.InjectiveTypes.InjectiveTypes, lines 297–437; the Coq-HoTT
    contributors, formalizing M. Escardó, "Injective types in univalent
    mathematics". The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here.

    Contents:
    1. Injectivity and algebraic injectivity
    2. Excluded middle and the flabbiness of pointed types

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.InjectiveTypes.InjectiveTypes
    (lines 297–437: inj_alg_inj, inj_merely_alg_inj, inj_retract,
    merely_retract_inj_embedding, inj_arrow, merely_alg_inj_inj,
    alg_flab_pointed_lem, decidable_alg_flab_hprop,
    lem_pointed_types_alg_flab); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 382 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Modalities.Modality
  ExcludedMiddle.
From Quince.SyntheticHomotopy Require Import InjectiveTypes AlgebraicFlabby.

(** * 1. Injectivity and algebraic injectivity *)

Section UniverseStructure.
  Universes u v w uv uw vw uvw.
  Constraint u <= uv, v <= uv, u <= uw, w <= uw, v <= vw, w <= vw,
    uv <= uvw, uw <= uvw, vw <= uvw.

  (** Algebraically injective types are injective. *)
  Definition inj_alg_inj@{}
    (D : Type@{w}) (Dai : IsAlgebraicInjectiveType@{u v w uv uw vw} D)
    : IsInjectiveType@{u v w uv uw vw uvw} D.
  Proof.
    intros X Y j isem f.
    apply tr.
    exact (lift_ai _ _; is_ext_ai _ f).
  Qed.

  (** The propositional truncation of algebraic injectivity implies injectivity. *)
  Definition inj_merely_alg_inj@{T | uvw < T}
    `{Funext} {D : Type@{w}}
    (mDai : merely@{T} (IsAlgebraicInjectiveType@{u v w uv uw vw} D))
    : ((IsInjectiveType@{u v w uv uw vw uvw} D) : Type@{T}).
  Proof.
    revert mDai.
    napply Trunc_rec@{T T}. (* Manually stripping truncations so as to control universe variables. *)
    - repeat (napply istrunc_forall@{T T T}; intro).
      apply istrunc_truncation.
    - intro Dai.
      exact (inj_alg_inj@{} D Dai).
  Qed.

  (** A retract of an injective type is injective. *)
  Definition inj_retract
    @{w' uw' vw' uvw' T
    | u <= uw', v <= vw', w' <= uw', w' <= vw',
    uv <= uvw', uw' <= uvw', vw' <= uvw', uvw < T, uvw' < T}
    `{Funext} {D' : Type@{w'}} {D : Type@{w}} (r : D -> D') {s : D' -> D}
    (retr : r o s == idmap) (Di : IsInjectiveType@{u v w uv uw vw uvw} D)
    : IsInjectiveType@{u v w' uv uw' vw' uvw'} D'.
  Proof.
    intros X Y j isem f.
    specialize (Di X Y j isem (s o f)).
    revert Di.
    rapply Trunc_rec@{T T}.
    intros [g e].
    apply tr.
    snrefine (r o g; _).
    intros x.
    rhs_V apply (retr (f x)).
    exact (ap r (e x)).
  Qed.

End UniverseStructure.

(** Injective types are retracts of any type that they embed into, in an unspecified way. *)
Definition merely_retract_inj_embedding@{v w vw svw | v <= vw, w <= vw, vw < svw}
  (D : Type@{w}) {Y : Type@{v}} (j : D -> Y) (isem : IsEmbedding j)
  (Di : IsInjectiveType@{w v w vw w vw vw} D)
  : merely@{svw} { r : Y -> D & r o j == idmap }
  := Di _ _ _ _ idmap.

(** The power of an injective type is injective. *)
Definition inj_arrow
  @{u v w t uv ut vt tw uvt utw vtw utvw
  | u <= uv, v <= uv, u <= ut, t <= ut, v <= vt, t <= vt, t <= tw, w <= tw, uv <= uvt, ut <= uvt,
    vt <= uvt, ut <= utw, tw <= utw, vt <= vtw, tw <= vtw, uvt <= utvw, utw <= utvw, vtw <= utvw}
  `{Funext} {A : Type@{t}} (D : Type@{w})
  (Di : IsInjectiveType@{ut vt w uvt utw vtw utvw} D)
  : IsInjectiveType@{u v tw uv utw vtw utvw} (A -> D).
Proof.
  intros X Y j isem f.
  assert (embId : IsEmbedding (fun a : A => a)) by rapply istruncmap_mapinO_tr.
  pose proof (mD := Di (X * A) (Y * A) (functor_prod j equiv_idmap)
    (istruncmap_functor_prod@{u v t t ut vt uvt uvt uv t} _ _ _) (uncurry f)).
  revert mD.
  rapply Trunc_rec@{utvw utvw}.
  intros [g e].
  apply tr.
  refine (fun y a => g (y, a); _).
  intros x. funext a.
  exact (e (x, a)).
Qed.

(** Any [u],[su]-injective type [X : Type@{u}], is a retract of [X -> Type@{u}] in an unspecified way. *)
Definition merely_retract_power_universe_inj@{u su ssu | u < su, su < ssu}
  `{Univalence} (D : Type@{u}) (Di : IsInjectiveType@{u su u su u su su} D)
  : merely@{su} (sig@{su su} (fun r => r o (@paths D) == idmap))
  := merely_retract_inj_embedding D (@paths D) isembedding_paths Di.

(** Inverse of [inj_merely_alg_inj] modulo universes. *)
Definition merely_alg_inj_inj@{u su ssu | u < su, su < ssu} `{Univalence}
  (D : Type@{u}) (Di : IsInjectiveType@{u su u su u su su} D)
  : merely@{su} (IsAlgebraicInjectiveType@{u u u u u u} D).
Proof.
  srefine (Trunc_functor (-1) _ (merely_retract_power_universe_inj D Di)).
  intros [r retr].
  exact (alg_inj_retract_power_universe D r retr).
Qed.

(** * 2. Excluded middle and the flabbiness of pointed types *)

(** Assuming excluded middle, all pointed types are algebraically flabby (and thus algebraically injective). *)
Definition alg_flab_pointed_lem@{u w}
  `{ExcludedMiddle} {D : Type@{w}} (d : D)
  : IsAlgebraicFlabbyType@{u w} D.
Proof.
  snapply Build_IsAlgebraicFlabbyType; intros P f.
  - destruct (LEM P _) as [p | np].
    + exact (f p).
    + exact d.
  - cbn.  intros q.
    destruct (LEM P _) as [p | np].
    + exact (ap f (path_ishprop _ _)).
    + exact (Empty_rec (np q)).
Defined. (* data: the chosen values, computed with *)

(** If the type [P + ~P + Unit] is algebraically flabby for [P] a proposition, then [P] is decidable. *)
Definition decidable_alg_flab_hprop@{w} `{Funext} (P : HProp@{w})
  (Paf : IsAlgebraicFlabbyType@{w w} ((P + ~P) + (Unit : Type@{w})))
  : Decidable P.
Proof.
  pose (inl' := inl : P + ~P -> (P + ~P) + (Unit : Type@{w})).
  assert (l : {d : (P + ~P) + (Unit : Type@{w}) & forall z, d = inl' z}).
  { refine (center_af _; contr_af inl'). rapply ishprop_decidable_hprop@{w w}. }
  destruct l as [[s | u] l2].
  - exact s.
  - assert (np := fun p => inl_ne_inr _ _ (l2 (inl p))^).
    assert (nnp := fun np' => inl_ne_inr _ _ (l2 (inr np'))^).
    exact (Empty_rec (nnp np)).
Defined. (* data: the decisions, computed with *)

(** If all pointed types are algebraically flabby, then excluded middle holds. *)
Definition lem_pointed_types_alg_flab@{w} `{Funext}
  (ptaf: forall (D : Type@{w}), D -> IsAlgebraicFlabbyType@{w w} D)
  : ExcludedMiddle_type@{w}.
Proof.
  intros P PropP.
  apply (decidable_alg_flab_hprop (Build_HProp P)).
  apply ptaf.
  exact (inr tt).
Defined. (* data: the decisions, computed with *)
