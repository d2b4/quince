(** Constructions of filters. The principal filter of a subset [A]
    holds of the subsets containing [A]; it is a prefilter, a filter
    when [A] is inhabited, and refining [A] refines it. The filter of a
    point [x] holds of the subsets containing [x], and a map tends to
    the filter of [f x] along that of [x]. Every prefilter is finer than
    the principal filter of the whole type. On [nat], [eventually]
    holds of the subsets that contain every number from some bound on.
    The meet of two prefilters, as subsets of subsets, is a prefilter,
    the finest one coarser than both, and a filter when either is. The
    product of filters on [X] and [Y] holds of the subsets of [X * Y]
    containing a product of members; the projections tend to the
    factors along it, and a filter on [X * Y] is finer than the product
    of its images.

    Translated from UniMath Topology.Filters (Catherine Lelay, sections
    filterdirprod, filternat, filtertop and filterintersection:
    [filterdirprod], [PreFilterPr1], [PreFilterPr2], [filternat],
    [filtertop], [filterintersection]) into the Coq-HoTT foundation.
    Upstream's [filtertop], the subsets that hold everywhere, is the
    principal filter of [⊤] here; its intersection of a family of
    filters is binary here, since a family indexed by filters is one
    universe up. The principal filters of a subset and of a point are
    original.

    Contents:
    1. Principal filters and the filter of a point
    2. Eventually, on the natural numbers
    3. Meets of filters
    4. Products of filters

    Layer: Topology.
    Dependencies: Filter; Hierarchy Operations, Notations, HPropLattice,
    Subsets; HoTT Basics, Types, Truncations, Universes.TruncType,
    Spaces.Nat.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Topology Require Import Filter.

Local Open Scope hierarchy_scope.

(** * 1. Principal filters and the filter of a point *)

Definition filter_principal `{Funext} {X : Type} (A : X -> HProp) : (X -> HProp) -> HProp
  := fun P => Build_HProp (subset A P).

Definition filter_point {X : Type} (x : X) : (X -> HProp) -> HProp := fun P => P x.

Example filter_principal_at `{Funext} {X : Type} (A P : X -> HProp)
  : filter_principal A P = Build_HProp (forall x, A x -> P x) := idpath.

Example filter_point_at {X : Type} (x : X) (P : X -> HProp) : filter_point x P = P x
  := idpath.

Section Principal.

  Context `{Funext} {X : Type}.

  Global Instance isprefilter_principal (A : X -> HProp) : IsPreFilter (filter_principal A).
  Proof.
    snapply Build_IsPreFilter.
    - intros P Q s p. exact (subset_trans A P Q p s).
    - intros x _. exact tt.
    - intros P Q p q. exact (subset_meet P Q A p q).
  Defined.

  Definition isfilter_principal (A : X -> HProp) (a : merely {x : X & A x})
    : IsFilter (filter_principal A).
  Proof.
    snapply Build_IsFilter.
    - exact _.
    - intros P p. strip_truncations. exact (tr (a.1; p a.1 a.2)).
  Defined.

  Definition filter_principal_le (A B : X -> HProp) (s : subset A B)
    : filter_le (filter_principal A) (filter_principal B)
    := fun P p => subset_trans A B P s p.

  Definition filter_le_principal_top (F : (X -> HProp) -> HProp) `{!IsPreFilter F}
    : filter_le F (filter_principal ⊤)
    := fun P p => filter_forall F P (fun x => p x tt).

End Principal.

Section Point.

  Context {X : Type}.

  Global Instance isfilter_point (x : X) : IsFilter (filter_point x).
  Proof.
    snapply Build_IsFilter.
    - snapply Build_IsPreFilter.
      + intros P Q s. exact (s x).
      + exact tt.
      + intros P Q p q. exact (p, q).
    - intros P p. exact (tr (x; p)).
  Defined.

  Definition filterlim_point {Y : Type} (f : X -> Y) (x : X)
    : filterlim f (filter_point x) (filter_point (f x))
    := fun P p => p.

  (** The filter of [x] is finer than the principal filter of any
      subset containing [x]. *)

  Definition filter_point_le_principal `{Funext} (A : X -> HProp) (x : X) (a : A x)
    : filter_le (filter_point x) (filter_principal A)
    := fun P p => p x a.

End Point.

(** * 2. Eventually, on the natural numbers *)

Definition eventually (P : nat -> HProp) : HProp
  := Build_HProp (merely {N : nat & forall n, (N <= n)%nat -> P n}).

Example eventually_ge (k : nat) : eventually (fun n => Build_HProp (k <= n)%nat)
  := tr (k; fun n h => h).

Global Instance isfilter_eventually : IsFilter eventually.
Proof.
  snapply Build_IsFilter.
  - snapply Build_IsPreFilter.
    + intros P Q s e. strip_truncations. exact (tr (e.1; fun n h => s n (e.2 n h))).
    + exact (tr (0%nat; fun _ _ => tt)).
    + intros P Q p q. strip_truncations. destruct p as [M p], q as [N q].
      refine (tr (nat_max M N; fun n h => (p n _, q n _))).
      * exact (leq_trans (leq_nat_max_l M N) h).
      * exact (leq_trans (leq_nat_max_r M N) h).
  - intros P e. strip_truncations. exact (tr (e.1; e.2 e.1 (leq_refl _))).
Defined.

(** A sequence tends to [G] along [eventually] when every member of
    [G] holds of all of its terms from some index on. *)

Example filterlim_eventually_at {Y : Type} (u : nat -> Y) (G : (Y -> HProp) -> HProp)
  : filterlim u eventually G
    = forall P, G P -> merely {N : nat & forall n, (N <= n)%nat -> P (u n)}
  := idpath.

(** * 3. Meets of filters

    The meet [F ⊓ G] of Hierarchy/Subsets, taken on subsets of subsets,
    holds of the common members of [F] and [G]. *)

Section Meet.

  Context {X : Type} (F G : (X -> HProp) -> HProp).

  Global Instance isprefilter_meet `{!IsPreFilter F, !IsPreFilter G} : IsPreFilter (F ⊓ G).
  Proof.
    snapply Build_IsPreFilter.
    - intros P Q s [p q]. exact (filter_imply P Q s p, filter_imply P Q s q).
    - exact (filter_top (F := F), filter_top (F := G)).
    - intros P Q [p p'] [q q']. exact (filter_meet P Q p q, filter_meet P Q p' q').
  Defined.

  Definition isfilter_meet_l `{!IsFilter F, !IsPreFilter G} : IsFilter (F ⊓ G).
  Proof.
    snapply Build_IsFilter.
    - exact _.
    - intros P [p _]. exact (filter_inhabited P p).
  Defined.

  Definition filter_le_meet_l : filter_le F (F ⊓ G) := subset_meet_l F G.

  Definition filter_le_meet_r : filter_le G (F ⊓ G) := subset_meet_r F G.

  Definition filter_meet_least (H : (X -> HProp) -> HProp) (p : filter_le F H)
    (q : filter_le G H)
    : filter_le (F ⊓ G) H
    := subset_meet F G H p q.

End Meet.

(** * 4. Products of filters *)

Definition filter_prod {X Y : Type} (F : (X -> HProp) -> HProp) (G : (Y -> HProp) -> HProp)
  : (X * Y -> HProp) -> HProp
  := fun P => Build_HProp (merely {A : X -> HProp & {B : Y -> HProp &
                (F A * G B * forall x y, A x -> B y -> P (x, y))%type}}).

Example filter_prod_point_bool
  : filter_prod (filter_point true) (filter_point false) (fun z => Build_HProp (fst z = true))
  := tr (fun a => Build_HProp (a = true); (⊤; (idpath, tt, fun x y u _ => u))).

Section Product.

  Context {X Y : Type} (F : (X -> HProp) -> HProp) (G : (Y -> HProp) -> HProp).

  Global Instance isprefilter_prod `{!IsPreFilter F, !IsPreFilter G}
    : IsPreFilter (filter_prod F G).
  Proof.
    snapply Build_IsPreFilter.
    - intros P Q s e. strip_truncations. destruct e as [A [B [[a b] h]]].
      exact (tr (A; (B; (a, b, fun x y u v => s (x, y) (h x y u v))))).
    - exact (tr (⊤; (⊤; (filter_top (F := F), filter_top (F := G), fun _ _ _ _ => tt)))).
    - intros P Q p q. strip_truncations.
      destruct p as [A [B [[a b] h]]], q as [A' [B' [[a' b'] h']]].
      refine (tr (A ⊓ A'; (B ⊓ B'; (filter_meet A A' a a', filter_meet B B' b b', _)))).
      intros x y [u u'] [v v']. exact (h x y u v, h' x y u' v').
  Defined.

  Global Instance isfilter_prod `{!IsFilter F, !IsFilter G} : IsFilter (filter_prod F G).
  Proof.
    snapply Build_IsFilter.
    - exact _.
    - intros P e. strip_truncations. destruct e as [A [B [[a b] h]]].
      pose proof (filter_inhabited A a) as ex. pose proof (filter_inhabited B b) as ey.
      strip_truncations. exact (tr ((ex.1, ey.1); h _ _ ex.2 ey.2)).
  Defined.

  Definition filterlim_fst `{!IsPreFilter G} : filterlim fst (filter_prod F G) F
    := fun A a => tr (A; (⊤; (a, filter_top (F := G), fun x _ u _ => u))).

  Definition filterlim_snd `{!IsPreFilter F} : filterlim snd (filter_prod F G) G
    := fun B b => tr (⊤; (B; (filter_top (F := F), b, fun _ y _ v => v))).

End Product.

Lemma filter_le_prod_image {X Y : Type} (F : (X * Y -> HProp) -> HProp) `{!IsPreFilter F}
  : filter_le F (filter_prod (filter_image fst F) (filter_image snd F)).
Proof.
  intros P e. strip_truncations. destruct e as [A [B [[a b] h]]].
  refine (filter_imply _ P _ (filter_meet (preimage fst A) (preimage snd B) a b)).
  intros [x y] [u v]. exact (h x y u v).
Qed.
