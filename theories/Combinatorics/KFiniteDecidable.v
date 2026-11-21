(** A K-finite type with decidable paths is finite. By induction on
    the size [n] of a surjection [f : Fin n.+1 -> X]: either the last
    value [y] is already a value of the rest of [f], which is then
    surjective, or it is not, and the rest of [f] is a surjection onto
    the complement of [y], which is finite by induction; then [X] is
    that complement plus one point.

    Translated from UniMath.Combinatorics.KFiniteTypes
    ([kfinstruct_dec_finstruct], [iskfinite_dec_to_isfinite]; Calin-
    Marian Diacicov) into the Coq-HoTT foundation. Differences: the
    complement of [y] is cut out by the Boolean [neqb y] rather than by
    a negation, so that its paths are decidable without function
    extensionality; whether [y] is a value of the rest of [f] is decided
    by [decidable_sigma_fin] over Hierarchy/Fin's [Fin n]; the result is
    FiniteTypes' [Finite].

    Contents:
    1. Searching [Fin n]
    2. The complement of a point
    3. K-finite with decidable paths is finite
    4. Examples

    Layer: Combinatorics.

    Provenance: UniMath; module UniMath.Combinatorics.KFiniteTypes
    (kfinstruct_dec_finstruct, iskfinite_dec_to_isfinite); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 331 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Combinatorics Require Import FiniteTypes KFiniteTypes.
Local Open Scope nat_scope.

(** * 1. Searching [Fin n] *)

Definition decidable_sigma_fin (n : nat)
  : forall (P : Fin n -> Type), (forall k, Decidable (P k)) -> Decidable { k : Fin n & P k }.
Proof.
  induction n as [| n IH]; intros P dP.
  - right. exact (fun s => Empty_rec s.1).
  - destruct (IH (fun k => P (inl k)) (fun k => dP (inl k))) as [s | ns].
    + left. exact (inl s.1; s.2).
    + destruct (dP (inr tt)) as [p | np].
      * left. exact (inr tt; p).
      * right. intros [[k | []] p]; [exact (ns (k; p)) | exact (np p)].
Defined. (* data: its value is computed with *)

(** * 2. The complement of a point *)

Section Complement.

  Context {X : Type} `{DecidablePaths X} (y : X).

  Definition neqb (x : X) : Bool := if dec (x = y) then false else true.

  Definition neqb_true (x : X) (ne : x <> y) : neqb x = true.
  Proof. unfold neqb. destruct (dec (x = y)) as [p | _]; [elim (ne p) | reflexivity]. Qed.

  Definition neqb_ne (x : X) (b : neqb x = true) : x <> y.
  Proof.
    unfold neqb in b. destruct (dec (x = y)) as [p | ne]; [elim (false_ne_true b) | exact ne].
  Qed.

  Definition complement : Type := { x : X & neqb x = true }.

  Definition path_complement (u v : complement) (p : u.1 = v.1) : u = v
    := @path_sigma_hprop X (fun x => neqb x = true) _ u v p.

  Global Instance decidablepaths_complement : DecidablePaths complement.
  Proof.
    intros [x b] [x' b'].
    destruct (dec (x = x')) as [p | np].
    - left. exact (path_complement (x; b) (x'; b') p).
    - right. exact (fun q => np (ap pr1 q)).
  Defined. (* data: an instance whose fields are computed with *)

  Definition complement_unit_to (z : complement + Unit) : X
    := match z with inl x => x.1 | inr _ => y end.

  Definition complement_unit_from (x : X) : complement + Unit
    := match dec (x = y) with
       | inl _ => inr tt
       | inr ne => inl (x; neqb_true x ne)
       end.

  Definition equiv_complement_unit : complement + Unit <~> X.
  Proof.
    refine (equiv_adjointify complement_unit_to complement_unit_from _ _).
    - intro x. unfold complement_unit_from. destruct (dec (x = y)) as [p | ne].
      + exact p^.
      + reflexivity.
    - intros [[x b] | []]; cbn; unfold complement_unit_from.
      + destruct (dec (x = y)) as [p | ne].
        * elim (neqb_ne x b p).
        * exact (ap inl (path_complement (x; neqb_true x ne) (x; b) idpath)).
      + destruct (dec (y = y)) as [_ | ne]; [reflexivity | elim (ne idpath)].
  Defined. (* data: its value is computed with *)

End Complement.

(** * 3. K-finite with decidable paths is finite *)

Definition finite_kfin_dec_fin (n : nat)
  : forall (X : Type) `{DecidablePaths X} (f : Fin n -> X) `{IsSurjection f}, Finite X.
Proof.
  induction n as [| n IH]; intros X dX f sf.
  - refine (Build_Finite X 0 (tr (equiv_to_empty _))).
    intro x. pose proof (surj_hfiber f x) as h. strip_truncations. exact h.1.
  - pose (y := f (inr tt)).
    destruct (decidable_sigma_fin n (fun k => f (inl k) = y) _) as [[k e] | ne].
    + refine (IH X _ (fun k => f (inl k)) _).
      apply BuildIsSurjection. intro x.
      pose proof (surj_hfiber f x) as h. strip_truncations. destruct h as [[j | []] p].
      * exact (tr (j; p)).
      * exact (tr (k; e @ p)).
    + pose (g := fun k => (f (inl k); neqb_true y (f (inl k)) (fun p => ne (k; p)))
                          : complement y).
      assert (sg : IsSurjection g).
      { apply BuildIsSurjection. intros [x b].
        pose proof (surj_hfiber f x) as h. strip_truncations. destruct h as [[j | []] p].
        - exact (tr (j; path_complement y (g j) (x; b) p)).
        - elim (neqb_ne y x b p^). }
      pose proof (IH (complement y) _ g sg).
      exact (finite_equiv' _ (equiv_complement_unit y) _).
Defined. (* data: its value is computed with *)

Definition finite_kfin_dec {X : Type} `{DecidablePaths X} (f : KFinStruct X) : Finite X
  := finite_kfin_dec_fin (kfin_card f) X (kfin_map f).

Definition finite_iskfinite_dec {X : Type} `{DecidablePaths X} (h : IsKFinite X)
  : Finite X.
Proof. strip_truncations. exact (finite_kfin_dec h). Defined. (* data: its value is computed with *)

(** * 4. Examples *)

Example neqb_bool_true : neqb true false = true := idpath.

Example decidable_sigma_fin_found
  : match decidable_sigma_fin 3 (fun k => fin_to_nat k = 2) _ with
    | inl _ => true | inr _ => false end = true
  := idpath.

(** A surjection from [Fin 3] onto [Bool] counts [Bool] as two. *)
Definition bool_of_fin3 (k : Fin 3) : Bool
  := match k with inl (inl _) => false | _ => true end.

Definition issurj_bool_of_fin3 : IsSurjection bool_of_fin3.
Proof.
  apply BuildIsSurjection. intros [|].
  - exact (tr (inr tt; idpath)).
  - exact (tr (inl (inl (inr tt)); idpath)).
Qed.

Example fcard_bool_of_fin3
  : @fcard Bool (finite_kfin_dec_fin 3 Bool bool_of_fin3 (IsSurjection0 := issurj_bool_of_fin3))
    = 2
  := idpath.
