(** Substitutions out of a comprehension along a path of types, and
    the weakening of a composite. For a path [X = X'] of types in [Θ],
    transporting a substitution [k] out of [Θ.X] commutes with
    composition, with [p], with taking the term [q[k]] and with
    substituting in types, and carries [q] to [q]. Weakening a
    composite is composing the weakenings: [(h · s)⁺ = h⁺ · s⁺], along
    [A[h · s] = A[s][h]].

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 1 (pages 6-7), with the weakening
    [⟨γ ∘ p, q⟩] of Definition 26 (page 36); moved here from
    [ReducibilityPi] on 2026-11-15.

    Contents:
    1. Transport along paths of types
    2. The weakening of a composite

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken.

Section WeakenComp.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** * 1. Transport along paths of types *)

  (** Substitutions out of [Θ.X], carried along a path of [X]. *)
  Lemma transport_ext_ty_subst {Θ Ξ : C} {X X' : Ty Θ} (e : X = X') (k : hom (cwf_ext M Θ X) Ξ)
    (B : Ty Ξ)
    : transport (fun Z => Ty (cwf_ext M Θ Z)) e (ty_subst Ty k B)
      = ty_subst Ty (transport (fun Z => hom (cwf_ext M Θ Z) Ξ) e k) B.
  Proof. destruct e. reflexivity. Qed.

  Lemma transport_ext_comp {Θ Ξ Ξ' : C} {X X' : Ty Θ} (e : X = X') (k : hom (cwf_ext M Θ X) Ξ)
    (r : hom Ξ Ξ')
    : cat_comp (transport (fun Z => hom (cwf_ext M Θ Z) Ξ) e k) r
      = transport (fun Z => hom (cwf_ext M Θ Z) Ξ') e (cat_comp k r).
  Proof. destruct e. reflexivity. Qed.

  Lemma transport_ext_p {Θ Ξ : C} {X X' : Ty Θ} (e : X = X') (r : hom Θ Ξ)
    : transport (fun Z => hom (cwf_ext M Θ Z) Ξ) e (cat_comp (cwf_p M Θ X) r)
      = cat_comp (cwf_p M Θ X') r.
  Proof. destruct e. reflexivity. Qed.

  Lemma transport_ext_tm {Θ Γ : C} {A : Ty Γ} {X X' : Ty Θ} (e : X = X')
    (k : hom (cwf_ext M Θ X) (cwf_ext M Γ A))
    : cwf_ext_tm M (transport (fun Z => hom (cwf_ext M Θ Z) (cwf_ext M Γ A)) e k)
      = transport (fun Z => total_tm_ob M (cwf_ext M Θ Z)) e (cwf_ext_tm M k).
  Proof. destruct e. reflexivity. Qed.

  Lemma transport_ext_el {Θ : C} {X X' : Ty Θ} (e : X = X')
    : transport (fun Z => total_tm_ob M (cwf_ext M Θ Z)) e (cwf_total_el M Θ X)
      = cwf_total_el M Θ X'.
  Proof. destruct e. reflexivity. Qed.

  (** * 2. The weakening of a composite *)

  (** [(h · s)⁺ = h⁺ · s⁺], along [A[h · s] = A[s][h]]. *)
  Lemma cwf_weaken_comp {Γ Δ Θ : C} (h : hom Θ Δ) (s : hom Δ Γ) (A : Ty Γ)
    : transport (fun Z => hom (cwf_ext M Θ Z) (cwf_ext M Γ A)) (ty_subst_comp Ty h s A)
        (cwf_weaken M (cat_comp h s) A)
      = cat_comp (cwf_weaken M h (ty_subst Ty s A)) (cwf_weaken M s A).
  Proof.
    apply path_cwf_ext.
    - refine (transport_ext_comp _ _ _
                @ ap (transport (fun Z => hom (cwf_ext M Θ Z) Γ) (ty_subst_comp Ty h s A))
                     (cwf_p_weaken M _ A)
                @ transport_ext_p _ _ @ _).
      refine (_ @ (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_weaken M s A) @ assoc _ _ _
                   @ ap (fun k => cat_comp k s) (cwf_p_weaken M h _) @ assoc' _ _ _)^).
      reflexivity.
    - refine (transport_ext_tm _ _
                @ ap (transport (fun Z => total_tm_ob M (cwf_ext M Θ Z)) (ty_subst_comp Ty h s A))
                     (cwf_ext_tm_weaken M _ A)
                @ transport_ext_el _ @ _).
      refine (_ @ (cwf_ext_tm_comp M _ _ @ ap (total_tm_fmor M _) (cwf_ext_tm_weaken M s A))^).
      exact ((cwf_ext_tm_weaken M h _)^ @ cwf_ext_tm_subst M _).
  Qed.

End WeakenComp.
