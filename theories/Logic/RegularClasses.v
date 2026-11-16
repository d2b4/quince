(** Formulas in context up to provable equivalence, the objects of
    Butz's R(T), and provable functionality as a proposition on classes.
    Functionality depends on the ends [p], [q] and the graph [γ] only up
    to provable equivalence ([rf_ends], [rf_equiv]), so [rfun_cls] is a
    family of propositions over three classes; the identity
    [p(x̄) ∧ x̄ = x̄'] and the composite [∃ȳ (γ(x̄, ȳ) ∧ χ(ȳ, z̄))] act on
    classes, and the category laws hold there for functional classes.
    Equations of classes are read back as derivations by
    [related_quotient_paths], which needs Univalence.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 6, pp. 26-27.
    The language has one sort, as in Logic/RegularSynCat.v: a context is
    a length [n], where Butz's is a list of sorts.

    Contents:
    1. Formulas up to provable equivalence
    2. Functionality on classes
    3. Examples

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Universes.HProp
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularBlock RegularFunctional
  RegularCompose RegularLaws.

(** * 1. Formulas up to provable equivalence *)

Section Classes.

  Context {Sg : FolSig} (T : RegTheory Sg).

  (** Provable equivalence [φ ⊣⊢ ψ], as a proposition. *)
  Definition rpeq {n : nat} (φ ψ : rform Sg n) : Type := merely (rderiv T φ ψ * rderiv T ψ φ).

  Global Instance ismere_rpeq {n : nat} : is_mere_relation (rform Sg n) rpeq := _.

  Global Instance reflexive_rpeq {n : nat} : Reflexive (@rpeq n)
    := fun φ => tr (rd_refl φ, rd_refl φ).

  Global Instance symmetric_rpeq {n : nat} : Symmetric (@rpeq n).
  Proof. intros φ ψ e. strip_truncations. exact (tr (snd e, fst e)). Qed.

  Global Instance transitive_rpeq {n : nat} : Transitive (@rpeq n).
  Proof.
    intros φ ψ χ e e'. strip_truncations.
    exact (tr (rd_cut _ _ _ (fst e) (fst e'), rd_cut _ _ _ (snd e') (snd e))).
  Qed.

  (** Formulas in [n] variables up to provable equivalence. *)
  Definition rcls (n : nat) : Type := Quotient (@rpeq n).

  Definition rcls_of {n : nat} (φ : rform Sg n) : rcls n := class_of _ φ.

  Definition rcls_path {n : nat} {φ ψ : rform Sg n} (d : rderiv T φ ψ) (e : rderiv T ψ φ)
    : rcls_of φ = rcls_of ψ
    := qglue (tr (d, e)).

  (** Under Univalence an equation of classes is a provable equivalence. *)
  Definition rpeq_of_path `{Univalence} {n : nat} {φ ψ : rform Sg n} (e : rcls_of φ = rcls_of ψ)
    : rpeq φ ψ
    := related_quotient_paths _ φ ψ e.

End Classes.

(** * 2. Functionality on classes *)

Section Functionality.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence}.

  (** Functionality depends on the ends only up to provable equivalence. *)
  Definition rf_ends {m k : nat} {p p' : rform Sg m} {q q' : rform Sg k} {γ : rform Sg (k + m)%nat}
    (dp : rderiv T p p') (ep : rderiv T p' p) (dq : rderiv T q q') (f : RFunctional T p q γ)
    : RFunctional T p' q' γ
    := Build_RFunctional T _ _ p' q' γ
         (rd_cut _ _ _ (rf_dom T _ _ _ f) (rd_and_mono T (rd_subst _ _ _ dp) (rd_subst _ _ _ dq)))
         (rd_cut _ _ _ ep (rf_total T _ _ _ f))
         (rf_single T _ _ _ f).

  (** [γ] functional from [p] to [q], merely, for a class of [γ]. *)
  Definition rfun_at {m k : nat} (p : rform Sg m) (q : rform Sg k) : rcls T (k + m) -> HProp.
  Proof.
    srefine (Quotient_rec _ _ (fun γ => Build_HProp (merely (RFunctional T p q γ))) _).
    intros γ γ' e. apply path_iff_hprop; intro f; strip_truncations.
    - exact (tr (rf_equiv T f (fst e) (snd e))).
    - exact (tr (rf_equiv T f (snd e) (fst e))).
  Defined. (* computes: [rfun_cls_class] *)

  Lemma rfun_at_ends {m k : nat} {p p' : rform Sg m} {q q' : rform Sg k}
    (ep : rpeq T p p') (eq : rpeq T q q') : rfun_at p q = rfun_at p' q'.
  Proof.
    apply path_forall. srapply Quotient_ind_hprop. intro γ.
    apply path_iff_hprop; intro f; cbn in f |- *; strip_truncations.
    - exact (tr (rf_ends (fst ep) (snd ep) (fst eq) f)).
    - exact (tr (rf_ends (snd ep) (fst ep) (snd eq) f)).
  Qed.

  (** Functionality from a class to a class. *)
  Definition rfun_cls {m k : nat} : rcls T m -> rcls T k -> rcls T (k + m) -> HProp.
  Proof.
    srefine (Quotient_rec _ _ (fun p => Quotient_rec _ _ (fun q => rfun_at p q) _) _).
    - intros q q' e. exact (rfun_at_ends (reflexivity p) e).
    - intros p p' e. apply path_forall. srapply Quotient_ind_hprop. intro q.
      exact (rfun_at_ends e (reflexivity q)).
  Defined. (* computes: [rfun_cls_class] *)

  (** The identity [p(x̄) ∧ x̄ = x̄'] and the composite on classes. *)
  Definition rd_rid_mono {m : nat} {p p' : rform Sg m} (d : rderiv T p p')
    : rderiv T (rid_form p) (rid_form p')
    := rd_and_mono T (rd_subst _ _ _ d) (rd_refl _).

  Definition rcls_id {m : nat} : rcls T m -> rcls T (m + m).
  Proof.
    srefine (Quotient_rec _ _ (fun p => rcls_of T (rid_form p)) _).
    intros p p' e. strip_truncations.
    exact (rcls_path T (rd_rid_mono (fst e)) (rd_rid_mono (snd e))).
  Defined. (* computes: [rcls_id_class] *)

  Definition rcls_comp {m k l : nat} : rcls T (k + m) -> rcls T (l + k) -> rcls T (l + m).
  Proof.
    srefine (Quotient_rec _ _ (fun γ => Quotient_rec _ _ (fun χ => rcls_of T (rcomp γ χ)) _) _).
    - intros χ χ' e. strip_truncations.
      exact (rcls_path T (rd_rcomp_mono T (rd_refl _) (fst e)) (rd_rcomp_mono T (rd_refl _) (snd e))).
    - intros γ γ' e. apply path_forall. srapply Quotient_ind_hprop. intro χ. strip_truncations.
      exact (rcls_path T (rd_rcomp_mono T (fst e) (rd_refl _)) (rd_rcomp_mono T (snd e) (rd_refl _))).
  Defined. (* computes: [rcls_comp_class] *)

  Definition rfun_cls_id {m : nat} (P : rcls T m) : rfun_cls P P (rcls_id P).
  Proof. revert P. srapply Quotient_ind_hprop. intro p. exact (tr (rid_functional T p)). Qed.

  Definition rfun_cls_comp {m k l : nat} (P : rcls T m) (Q : rcls T k) (R : rcls T l)
    (c : rcls T (k + m)) (d : rcls T (l + k))
    : rfun_cls P Q c -> rfun_cls Q R d -> rfun_cls P R (rcls_comp c d).
  Proof.
    revert P Q R c d.
    srapply Quotient_ind_hprop; intro p; srapply Quotient_ind_hprop; intro q;
      srapply Quotient_ind_hprop; intro r; srapply Quotient_ind_hprop; intro γ;
      srapply Quotient_ind_hprop; intro χ.
    intros f g; cbn in f, g |- *; strip_truncations.
    exact (tr (rcomp_functional T f g)).
  Qed.

  (** The unit and associativity laws on classes, for functional classes. *)
  Lemma rcls_comp_id_l {m k : nat} (P : rcls T m) (Q : rcls T k) (c : rcls T (k + m))
    (f : rfun_cls P Q c) : rcls_comp (rcls_id P) c = c.
  Proof.
    revert P Q c f.
    srapply Quotient_ind_hprop; intro p; srapply Quotient_ind_hprop; intro q;
      srapply Quotient_ind_hprop; intro γ.
    intro f; cbn in f; strip_truncations.
    exact (rcls_path T (rd_rcomp_id_l T) (rd_rcomp_id_l_inv T f)).
  Qed.

  Lemma rcls_comp_id_r {m k : nat} (P : rcls T m) (Q : rcls T k) (c : rcls T (k + m))
    (f : rfun_cls P Q c) : rcls_comp c (rcls_id Q) = c.
  Proof.
    revert P Q c f.
    srapply Quotient_ind_hprop; intro p; srapply Quotient_ind_hprop; intro q;
      srapply Quotient_ind_hprop; intro γ.
    intro f; cbn in f; strip_truncations.
    exact (rcls_path T (rd_rcomp_id_r T) (rd_rcomp_id_r_inv T f)).
  Qed.

  Lemma rcls_comp_assoc {m k l n : nat} (c : rcls T (k + m)) (d : rcls T (l + k))
    (e : rcls T (n + l)) : rcls_comp c (rcls_comp d e) = rcls_comp (rcls_comp c d) e.
  Proof.
    revert c d e.
    srapply Quotient_ind_hprop; intro γ; srapply Quotient_ind_hprop; intro χ;
      srapply Quotient_ind_hprop; intro ω.
    exact (rcls_path T (rd_rcomp_assoc_inv T γ χ ω) (rd_rcomp_assoc T γ χ ω)).
  Qed.

End Functionality.

(** * 3. Examples *)

(** On representatives, functionality is functionality, merely. *)
Example rfun_cls_class `{Univalence} {Sg : FolSig} (T : RegTheory Sg) {m k : nat}
  (p : rform Sg m) (q : rform Sg k) (γ : rform Sg (k + m)%nat)
  : rfun_cls T (rcls_of T p) (rcls_of T q) (rcls_of T γ) = Build_HProp (merely (RFunctional T p q γ))
  := idpath.

Example rcls_id_class `{Univalence} {Sg : FolSig} (T : RegTheory Sg) {m : nat} (p : rform Sg m)
  : rcls_id T (rcls_of T p) = rcls_of T (rid_form p) := idpath.

Example rcls_comp_class `{Univalence} {Sg : FolSig} (T : RegTheory Sg) {m k l : nat}
  (γ : rform Sg (k + m)%nat) (χ : rform Sg (l + k)%nat)
  : rcls_comp T (rcls_of T γ) (rcls_of T χ) = rcls_of T (rcomp γ χ) := idpath.

Example rd_rid_mono_unfold `{Univalence} {Sg : FolSig} (T : RegTheory Sg) {m : nat}
  {p p' : rform Sg m} (d : rderiv T p p')
  : rd_rid_mono T d = rd_and_mono T (rd_subst _ _ _ d) (rd_refl _) := idpath.

Example rf_ends_total `{Univalence} {Sg : FolSig} (T : RegTheory Sg) {m k : nat}
  {p p' : rform Sg m} {q q' : rform Sg k} {γ : rform Sg (k + m)%nat}
  (dp : rderiv T p p') (ep : rderiv T p' p) (dq : rderiv T q q') (f : RFunctional T p q γ)
  : rf_total T _ _ _ (rf_ends T dp ep dq f) = rd_cut _ _ _ ep (rf_total T _ _ _ f) := idpath.



Example rpeq_refl_class {Sg : FolSig} (T : RegTheory Sg) {n : nat} (φ : rform Sg n)
  : reflexive_rpeq T φ = tr (rd_refl φ, rd_refl φ) := idpath.
