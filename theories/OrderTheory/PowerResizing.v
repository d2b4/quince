(** Changing universes by propositional resizing. A subset of [C]
    can have its propositions resized into another universe, and the
    direct image of a subset along an injection [f] is injective in the
    subset; both are injective under Univalence. An ordinal below
    another injects into it. A type equivalent to an ordinal is an
    ordinal with the relation pulled back and resized into the type's
    universe, order isomorphic to the original. The Hartogs number
    ([Hartogs]) uses all of them to bring an ordinal and the threefold
    power set into the universe of a set.

    Re-proved from Coq-HoTT Sets.Hartogs ([power_inj],
    [injective_power_inj], [power_morph], [injective_power_morph],
    [le_Cardinal_lt_Ordinal]) and Sets.Ordinals ([resize_ordinal],
    [resize_ordinal_iso]); Dominik Kirst. Coq-HoTT's
    [card B ≤ card C] is OrderTheory/Injection's [InjectsInto B C], and [le_Cardinal_lt_Ordinal] the lemma
    [injects_lt_ordinal]; [resize_ordinal_iso] is
    [orderiso_resize_ordinal]. The relation of [resize_ordinal] is
    resized by [issmall_hprop] given explicitly, since instance search
    otherwise finds the cumulativity instance, which raises the
    relation's universe instead of lowering it.

    Contents:
    1. Changing the universe of a power set
    2. Resizing the relation of an ordinal

    Layer: OrderTheory.

    Provenance: Coq-HoTT; module HoTT.Sets.Hartogs (power_inj,
    injective_power_inj, power_morph, injective_power_morph,
    le_Cardinal_lt_Ordinal); HoTT.Sets.Ordinals (resize_ordinal,
    resize_ordinal_iso); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 273
    upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.TruncType Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Smallness.
From Quince.OrderTheory Require Import Injection Ordinal Simulation
  InitialSegment OrdinalOfOrdinals.
Local Open Scope hierarchy_scope.

(** * 1. Changing the universe of a power set *)

(** A subset of [C], its propositions resized into another universe. *)
Definition power_inj `{PropResizing} {C : Type@{i}} (p : C -> HProp@{j})
  : C -> HProp@{k}
  := fun a => Build_HProp (smalltype@{k j} (p a)).

Example power_inj_unit `{PropResizing}
  : power_inj (fun _ : Unit => Build_HProp Unit) tt = Build_HProp (smalltype Unit)
  := idpath.

Lemma injective_power_inj `{PropResizing} `{Univalence} (C : Type)
  : IsInjective (@power_inj _ C).
Proof.
  intros p p' q. apply path_forall. intros a. apply path_iff_hprop; intros h.
  - exact (equiv_smalltype _ (transport (fun r => trunctype_type (r a)) q
             ((equiv_smalltype _)^-1 h))).
  - exact (equiv_smalltype _ (transport (fun r => trunctype_type (r a)) q^
             ((equiv_smalltype _)^-1 h))).
Qed.

(** The direct image of a subset along [f : C → B], resized. *)
Definition power_morph `{PropResizing} `{Funext} {C B : Type} (f : C -> B)
  : (C -> HProp) -> (B -> HProp)
  := fun p b => Build_HProp (smalltype (forall a, f a = b -> p a)).

Example power_morph_idmap `{PropResizing} `{Funext} (p : Bool -> HProp)
  : power_morph idmap p true = Build_HProp (smalltype (forall a, a = true -> p a))
  := idpath.

Lemma injective_power_morph `{PropResizing} `{Univalence} {C B : Type}
  (f : C -> B) `{!IsInjective f}
  : IsInjective (power_morph f).
Proof.
  (* [p a] is the image of [p] at [f a]. *)
  assert (img : forall (p : C -> HProp) a, p a -> power_morph f p (f a)).
  { intros p a h. apply (equiv_smalltype _)^-1. intros a' e.
    exact (transport (fun x => trunctype_type (p x)) (injective f _ _ e)^ h). }
  intros p p' q. apply path_forall. intros a. apply path_iff_hprop; intros h.
  - exact (equiv_smalltype _ (transport (fun r => trunctype_type (r (f a))) q
             (img p a h)) a idpath).
  - exact (equiv_smalltype _ (transport (fun r => trunctype_type (r (f a))) q^
             (img p' a h)) a idpath).
Qed.

(** An ordinal below another injects into it. *)
Lemma injects_lt_ordinal `{Univalence} (B C : Ordinal)
  : B < C -> InjectsInto B C.
Proof.
  intros [c p]. apply tr.
  exists (fun b => seg_out (transport (fun D : Ordinal => ordinal_carrier D) p b)).
  intros b b' e.
  exact (equiv_inj (transport (fun D : Ordinal => ordinal_carrier D) p)
           (isinjective_seg_out c _ _ e)).
Qed.

(** * 2. Resizing the relation of an ordinal *)

(** A type equivalent to an ordinal, with the relation pulled back
    along the equivalence and resized into its universe. *)
Definition lt_resize@{i j k l +} `{PropResizing} {B : Type@{i}} {C : Type@{j}}
  `{IsOrdinal@{i k} B} (g : C <~> B) : Lt@{j l} C
  := fun c c' => @smalltype@{l k} (g c < g c') (issmall_hprop@{l k} _ (ordinal_mere _ _)).

Lemma isordinal_resize@{i j k l +} `{PropResizing} {B : Type@{i}} {C : Type@{j}}
  `{IsOrdinal@{i k} B} (g : C <~> B)
  : @IsOrdinal@{j l} C (lt_resize@{i j k l} g).
Proof.
  pose (hs := istrunc_equiv_istrunc B (equiv_inverse g) : IsHSet C).
  assert (inj : IsInjective g) by (intros a a' e; exact (equiv_inj g e)).
  assert (sim : @IsSimulation C B (lt_resize g) _ g).
  { constructor.
    - intros a a' r. exact (equiv_smalltype _ r).
    - intros a b r. apply tr. exists (g^-1 b). split.
      + apply (equiv_smalltype _)^-1. rewrite eisretr. exact r.
      + apply eisretr. }
  exact (@isordinal_simulation C B (lt_resize g) _ _ hs
           (fun a a' => istrunc_equiv_istrunc _ (equiv_inverse (equiv_smalltype _)))
           g inj sim).
Qed.

Definition resize_ordinal@{i j k l +} `{PropResizing} (B : Ordinal@{i k})
  (C : Type@{j}) (g : C <~> B)
  : Ordinal@{j l}
  := Build_Ordinal C (lt_resize@{i j k l} g) (isordinal_resize@{i j k l} g).

Definition orderiso_resize_ordinal `{PropResizing} (B : Ordinal) (C : Type)
  (g : C <~> B)
  : OrderIso (resize_ordinal B C g) B.
Proof.
  exists g. intros a a'. split.
  - exact (equiv_smalltype _).
  - exact (equiv_smalltype _)^-1.
Defined. (* data: its value is computed with *)

Example resize_ordinal_unit `{PropResizing}
  : ordinal_carrier (resize_ordinal ordinal_unit Unit equiv_idmap) = Unit
  := idpath.
