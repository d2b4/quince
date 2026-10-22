(** Constructions of Scott open sets: binary intersections,
    type-indexed unions, binary unions, and the exponential (the
    largest open whose intersection with one open lies in another).

    Translated from UniMath.OrderTheory.DCPOs.Core.ScottTopology
    (Niels van der Weide), section 9, into the Coq-HoTT foundation.
    The intersection and binary union are Hierarchy/Subsets' [meet]
    and [join], a union indexed in the predicates' universe is its
    [sup], and each closure lemma is stated for Scott open predicates,
    in the shape of Topology/Space's [IsTopology] laws.

    Contents:
    1. Intersection [scott_open_intersection]
    2. Type-indexed unions [scott_open_union]
    3. Binary unions [scott_open_bin_union]
    4. Exponentials [scott_open_exp]

    Layer: OrderTheory.
    Dependencies: Preorders, DirectedSets, DCPOs, ScottTopology;
    Hierarchy Operations, HPropLattice, CompleteLattice, Subsets; HoTT
    Basics, Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations HPropLattice CompleteLattice Subsets.
From Quince.OrderTheory Require Import
  Preorders DirectedSets DCPOs ScottTopology.

Local Open Scope dcpo_scope.

Section ScottOpenSets.

  Context `{Funext} {X : DCPO}.

  (** * 1. Intersection *)

  Lemma is_scott_open_intersection {P Q : X -> HProp}
      (HP : is_scott_open P) (HQ : is_scott_open Q)
    : is_scott_open (meet P Q).
  Proof.
    split.
    - intros x y [p q] r.
      exact (scott_open_upper HP p r, scott_open_upper HQ q r).
    - intros D [LP LQ].
      refine (Trunc_rec _ (scott_open_inaccessible HP D LP)).
      intros [i Pi].
      refine (Trunc_rec _ (scott_open_inaccessible HQ D LQ)).
      intros [j Qj].
      refine (Trunc_rec _ (ds_upper D i j)). intros [k [pk qk]].
      exact (tr (k; (scott_open_upper HP Pi pk, scott_open_upper HQ Qj qk))).
  Qed.

  Definition scott_open_intersection (P Q : ScottOpen X) : ScottOpen X :=
    Build_ScottOpen _
      (is_scott_open_intersection (scott_open_is_open P) (scott_open_is_open Q)).

  (** * 2. Type-indexed unions *)

  (** The union of a family indexed by any type. Subsets' [sup] keeps
      the index in the universe of the predicates, so it is the case
      [is_scott_open_sup]; the exponential below takes a union indexed
      by Scott opens themselves, one universe up. *)
  Lemma is_scott_open_union {I : Type} {P : I -> X -> HProp}
      (HP : forall i, is_scott_open (P i))
    : is_scott_open (fun x => merely { i : I & P i x }).
  Proof.
    split.
    - intros x y Hx p. revert Hx.
      refine (Trunc_rec _). intros [i Pi].
      exact (tr (i; scott_open_upper (HP i) Pi p)).
    - intros D. refine (Trunc_rec _). intros [i Pi].
      refine (Trunc_rec _ (scott_open_inaccessible (HP i) D Pi)).
      intros [a Ha].
      exact (tr (a; tr (i; Ha))).
  Qed.

  Definition is_scott_open_sup {I : Type} {P : I -> X -> HProp}
      (HP : forall i, is_scott_open (P i))
    : is_scott_open (sup P)
    := is_scott_open_union HP.

  Definition scott_open_union {I : Type} (P : I -> ScottOpen X) : ScottOpen X :=
    Build_ScottOpen _ (is_scott_open_union (fun i => scott_open_is_open (P i))).

  (** * 3. Binary unions *)

  Lemma is_scott_open_bin_union {P Q : X -> HProp}
      (HP : is_scott_open P) (HQ : is_scott_open Q)
    : is_scott_open (join P Q).
  Proof.
    split.
    - intros x y Hx p. revert Hx.
      refine (Trunc_rec _). intros [Px | Qx].
      + exact (tr (inl (scott_open_upper HP Px p))).
      + exact (tr (inr (scott_open_upper HQ Qx p))).
    - intros D. refine (Trunc_rec _). intros [PL | QL].
      + refine (Trunc_rec _ (scott_open_inaccessible HP D PL)).
        intros [i Pi]. exact (tr (i; tr (inl Pi))).
      + refine (Trunc_rec _ (scott_open_inaccessible HQ D QL)).
        intros [i Qi]. exact (tr (i; tr (inr Qi))).
  Qed.

  Definition scott_open_bin_union (P Q : ScottOpen X) : ScottOpen X :=
    Build_ScottOpen _
      (is_scott_open_bin_union (scott_open_is_open P) (scott_open_is_open Q)).

  (** * 4. Exponentials *)

  (** The union of all Scott opens R with P ∩ R ⊆ Q. *)
  Definition scott_open_exp (P Q : ScottOpen X) : ScottOpen X :=
    scott_open_union
      (fun R : { R : ScottOpen X & subset (meet (P : X -> HProp) R) Q } => R.1).

  (** The exponential satisfies the evaluation law P ∩ (P ⇒ Q) ⊆ Q. *)
  Lemma scott_open_exp_eval (P Q : ScottOpen X) (x : X)
    : P x -> scott_open_exp P Q x -> Q x.
  Proof.
    intros Px. refine (Trunc_rec _). intros [[R HR] Rx].
    exact (HR x (Px, Rx)).
  Qed.

  Example scott_open_exp_intro (P Q R : ScottOpen X)
      (HR : subset (meet (P : X -> HProp) R) Q) (x : X)
    : R x -> scott_open_exp P Q x.
  Proof.
    intro Rx. exact (tr ((R; HR); Rx)).
  Qed.

End ScottOpenSets.
