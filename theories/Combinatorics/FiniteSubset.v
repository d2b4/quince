(** Finite subsets and quotients. A detachable subset of a finite
    type is finite; conversely an embedding between finite types has
    detachable fibres, so a finite subset of a finite type is
    detachable. The quotient of a finite type by a decidable
    equivalence relation is finite (with univalence), by induction on
    the cardinality: the last element's class either meets an earlier
    element or is new. The cardinality of the type is then the sum of
    the cardinalities of its classes.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Finite.Finite, lines 494–629; the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); the proofs are upstream's, over the
    kernel's Basics, Types, Universes.HSet, Truncations, Modalities,
    HFiber, Colimits.Quotient and Spaces.Nat.Core and Quince's
    Hierarchy/Fin and Combinatorics/FiniteType, FiniteDecidable,
    FiniteSigma.

    Contents:
    1. Finite subsets
    2. Quotients by decidable equivalence relations
    3. Examples

    Layer: Combinatorics.
    Dependencies: HoTT Basics, Types, Universes.HSet, Truncations.Core,
    Modalities.ReflectiveSubuniverse, HFiber, Colimits.Quotient,
    Spaces.Nat.Core; Hierarchy Fin; Combinatorics FiniteType,
    FiniteDecidable, FiniteSigma.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.HSet Truncations.Core HFiber
  Modalities.ReflectiveSubuniverse Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin.
From Quince.Combinatorics Require Import FiniteType FiniteDecidable
  FiniteSigma.

Local Open Scope path_scope.
Local Open Scope nat_scope.

(** * 1. Finite subsets *)

Instance finite_detachable_subset {X} `{Finite X} (P : X -> Type)
       `{forall x, IsHProp (P x)} `{forall x, Decidable (P x)}
: Finite { x:X & P x }.
Proof.
  exact _.
Defined. (* data: a finite structure, whose cardinality Examples compute *)

(** An embedding between finite types has detachable image. *)
Definition detachable_image_finite
           {X Y} `{Finite X} `{Finite Y} (f : X -> Y) `{IsEmbedding f}
: forall y, Decidable (hfiber f y).
Proof.
  intros y.
  assert (ff : Finite (hfiber f y)) by exact _.
  destruct ff as [[|n] e].
  - right; intros u; strip_truncations; exact (e u).
  - left; strip_truncations; exact (e^-1 (inr tt)).
Defined. (* data: the decision, which Examples run *)

Definition detachable_finite_subset {X} `{Finite X}
           (P : X -> Type) `{forall x, IsHProp (P x)}
           {Pf : Finite ({ x:X & P x })}
: forall x, Decidable (P x).
Proof.
  intros x.
  nrefine (decidable_equiv' _ (hfiber_fibration x P)^-1%equiv _).
  nrefine (detachable_image_finite pr1 x).
  1,2: exact _.
  exact (mapinO_pr1 (Tr (-1))).
Defined. (* data: the decision, which Examples run *)

(** * 2. Quotients by decidable equivalence relations *)

Section DecidableQuotients.
  Context `{Univalence} {X} `{Finite X}
          (R : Relation X) `{is_mere_relation X R}
          `{Reflexive _ R} `{Transitive _ R} `{Symmetric _ R}
          {Rd : forall x y, Decidable (R x y)}.

  #[export] Instance finite_quotient : Finite (Quotient R).
  Proof.
    assert (e := merely_equiv_fin X).
    strip_truncations.
    pose (R' x y := R (e^-1 x) (e^-1 y)).
    assert (is_mere_relation _ R') by exact _.
    assert (Reflexive R') by (intros ?; unfold R'; apply reflexivity).
    assert (Symmetric R') by (intros ? ?; unfold R'; apply symmetry).
    assert (Transitive R') by (intros ? ? ?; unfold R'; exact transitivity).
    assert (R'd : forall x y, Decidable (R' x y))
      by (intros ? ?; unfold R'; apply Rd).
    srefine (finite_equiv' _ (equiv_quotient_functor R' R e^-1 _) _).
    1: by try (intros; split).
    clearbody R'; clear e.
    generalize dependent (fcard X);
      intros n; induction n as [|n IH]; intros R' ? ? ? ? ?.
    - refine (finite_equiv Empty _^-1 _).
      exact (Quotient_rec R' _ Empty_rec (fun x _ _ => match x with end)).
    - pose (R'' x y := R' (inl x) (inl y)).
      assert (is_mere_relation _ R'') by exact _.
      assert (Reflexive R'') by (intros ?; unfold R''; apply reflexivity).
      assert (Symmetric R'') by (intros ? ?; unfold R''; apply symmetry).
      assert (Transitive R'') by (intros ? ? ?; unfold R''; exact transitivity).
      assert (forall x y, Decidable (R'' x y))
        by (intros ? ?; unfold R''; apply R'd).
      assert (inlresp := (fun x y => idmap)
                         : forall x y, R'' x y -> R' (inl x) (inl y)).
      destruct (dec (merely {x:Fin n & R' (inl x) (inr tt)})) as [p|np].
      { strip_truncations.
        destruct p as [x r].
        refine (finite_equiv' (Quotient R'') _ _).
        refine (Build_Equiv _ _ (Quotient_functor R'' R' inl inlresp) _).
        apply isequiv_surj_emb.
        - apply BuildIsSurjection.
          refine (Quotient_ind_hprop R' _ _).
          intros [y|[]]; apply tr.
          + exists (class_of R'' y); reflexivity.
          + exists (class_of R'' x); simpl.
            apply qglue, r.
        - apply isembedding_isinj_hset; intros u.
          refine (Quotient_ind_hprop R'' _ _); intros v.
          revert u; refine (Quotient_ind_hprop R'' _ _); intros u.
          simpl; intros q.
          apply qglue; unfold R''.
          exact (related_quotient_paths R' (inl u) (inl v) q). }
      { refine (finite_equiv' (Quotient R'' + Unit) _ _).
        refine (Build_Equiv _ _ (sum_ind (fun _ => Quotient R')
                                        (Quotient_functor R'' R' inl inlresp)
                                        (fun _ => class_of R' (inr tt))) _).
        apply isequiv_surj_emb.
        - apply BuildIsSurjection.
          refine (Quotient_ind_hprop R' _ _).
          intros [y|[]]; apply tr.
          + exists (inl (class_of R'' y)); reflexivity.
          + exists (inr tt); reflexivity.
        - apply isembedding_isinj_hset; intros u.
          refine (sum_ind _ _ _).
          + refine (Quotient_ind_hprop R'' _ _); intros v.
            revert u; refine (sum_ind _ _ _).
            * refine (Quotient_ind_hprop R'' _ _); intros u.
              simpl; intros q.
              apply ap, qglue; unfold R''.
              exact (related_quotient_paths R' (inl u) (inl v) q).
            * intros []; simpl.
              intros q.
              apply related_quotient_paths in q; try exact _.
              apply symmetry in q.
              elim (np (tr (v ; q))).
          + intros []; simpl.
            destruct u as [u|[]]; simpl.
            * revert u; refine (Quotient_ind_hprop R'' _ _); intros u; simpl.
              intros q.
              apply related_quotient_paths in q; try exact _.
              elim (np (tr (u;q))).
            * intros; reflexivity. }
  Defined. (* data: a finite structure, whose cardinality Examples compute *)

  (** The cardinality of [X] is the sum of those of its classes. *)
  Definition fcard_quotient
  : fcard X = finadd (fun z:Quotient R => fcard {x:X & in_class R z x}).
  Proof.
    refine (fcard_domain (class_of R) @ _).
    apply ap, path_arrow; intros z; revert z.
    refine (Quotient_ind_hprop _ _ _); intros x; simpl.
    apply fcard_equiv'; unfold hfiber.
    refine (equiv_functor_sigma_id _); intros y; simpl.
    symmetry.
    refine (path_quotient R y x oE _).
    apply equiv_iff_hprop; apply symmetry.
  Qed.

End DecidableQuotients.

(** * 3. Examples *)

Example fcard_detachable_example
  : fcard { x : Fin 4 & is_inl x } = 3.
Proof. reflexivity. Qed.

(** The total relation on [Fin 3] has one class. *)
Example fcard_quotient_example `{Univalence}
  : @fcard _ (@finite_quotient _ (Fin 3) _ (fun _ _ => Unit) _
      (fun _ => tt) (fun _ _ _ _ _ => tt) (fun _ _ _ => tt)
      (fun _ _ => inl tt)) = 1.
Proof. reflexivity. Qed.
