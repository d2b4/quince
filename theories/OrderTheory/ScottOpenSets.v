(** Constructions of Scott open sets: binary intersections,
    type-indexed unions, binary unions, and the exponential (the
    largest open whose intersection with one open lies in another).

    Translated from UniMath.OrderTheory.DCPOs.Core.ScottTopology
    (Niels van der Weide), section 9, into the Coq-HoTT foundation.

    Contents:
    1. Intersection [scott_open_intersection]
    2. Type-indexed unions [scott_open_union]
    3. Binary unions [scott_open_bin_union]
    4. Exponentials [scott_open_exp]

    Layer: OrderTheory.
    Dependencies: Preorders, DirectedSets, DCPOs, ScottTopology, HoTT
    Basics, Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  Preorders DirectedSets DCPOs ScottTopology.

Local Open Scope dcpo_scope.

Section ScottOpenSets.

  Context `{Funext} {X : DCPO}.

  (** * 1. Intersection *)

  Lemma is_scott_open_intersection (P Q : ScottOpen X)
    : is_scott_open (fun x => Build_HProp (P x * Q x)).
  Proof.
    split.
    - intros x y [p q] r.
      exact (scott_open_upper (scott_open_is_open P) p r,
             scott_open_upper (scott_open_is_open Q) q r).
    - intros D [HP HQ].
      refine (Trunc_rec _ (scott_open_inaccessible (scott_open_is_open P) D HP)).
      intros [i Pi].
      refine (Trunc_rec _ (scott_open_inaccessible (scott_open_is_open Q) D HQ)).
      intros [j Qj].
      refine (Trunc_rec _ (ds_upper D i j)). intros [k [pk qk]].
      exact (tr (k; (scott_open_upper (scott_open_is_open P) Pi pk,
                     scott_open_upper (scott_open_is_open Q) Qj qk))).
  Qed.

  Definition scott_open_intersection (P Q : ScottOpen X) : ScottOpen X :=
    Build_ScottOpen _ (is_scott_open_intersection P Q).

  (** * 2. Type-indexed unions *)

  Lemma is_scott_open_union {I : Type} (P : I -> ScottOpen X)
    : is_scott_open (fun x => merely { i : I & P i x }).
  Proof.
    split.
    - intros x y Hx p. revert Hx.
      refine (Trunc_rec _). intros [i Pi].
      exact (tr (i; scott_open_upper (scott_open_is_open (P i)) Pi p)).
    - intros D. refine (Trunc_rec _). intros [i Pi].
      refine (Trunc_rec _ (scott_open_inaccessible (scott_open_is_open (P i)) D Pi)).
      intros [a Ha].
      exact (tr (a; tr (i; Ha))).
  Qed.

  Definition scott_open_union {I : Type} (P : I -> ScottOpen X) : ScottOpen X :=
    Build_ScottOpen _ (is_scott_open_union P).

  (** * 3. Binary unions *)

  Lemma is_scott_open_bin_union (P Q : ScottOpen X)
    : is_scott_open (fun x => hor (P x) (Q x)).
  Proof.
    split.
    - intros x y Hx p. revert Hx.
      refine (Trunc_rec _). intros [Px | Qx].
      + exact (tr (inl (scott_open_upper (scott_open_is_open P) Px p))).
      + exact (tr (inr (scott_open_upper (scott_open_is_open Q) Qx p))).
    - intros D. refine (Trunc_rec _). intros [PL | QL].
      + refine (Trunc_rec _ (scott_open_inaccessible (scott_open_is_open P) D PL)).
        intros [i Pi]. exact (tr (i; tr (inl Pi))).
      + refine (Trunc_rec _ (scott_open_inaccessible (scott_open_is_open Q) D QL)).
        intros [i Qi]. exact (tr (i; tr (inr Qi))).
  Qed.

  Definition scott_open_bin_union (P Q : ScottOpen X) : ScottOpen X :=
    Build_ScottOpen _ (is_scott_open_bin_union P Q).

  (** * 4. Exponentials *)

  (** The union of all Scott opens R with P ∩ R ⊆ Q. *)
  Definition scott_open_exp (P Q : ScottOpen X) : ScottOpen X :=
    scott_open_union
      (fun R : { R : ScottOpen X & forall x, P x * R x -> Q x } => R.1).

  (** The exponential satisfies the evaluation law P ∩ (P ⇒ Q) ⊆ Q. *)
  Lemma scott_open_exp_eval (P Q : ScottOpen X) (x : X)
    : P x -> scott_open_exp P Q x -> Q x.
  Proof.
    intros Px. refine (Trunc_rec _). intros [[R HR] Rx].
    exact (HR x (Px, Rx)).
  Qed.

  Example scott_open_exp_intro (P Q R : ScottOpen X)
      (HR : forall x, P x * R x -> Q x) (x : X)
    : R x -> scott_open_exp P Q x.
  Proof.
    intro Rx. exact (tr ((R; HR); Rx)).
  Qed.

End ScottOpenSets.
