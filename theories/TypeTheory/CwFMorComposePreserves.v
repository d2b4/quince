(** Composites of strict cwf-morphisms preserve the structures. For
    strict cwf-morphisms [F : M -> N] and [G : N -> O], the composite
    [G ∘ F] ([CwFMorphism.cwfmor_compose]) sends a type [B] over [Γ.A]
    to [G(F(B))] moved along [G(F(Γ.A)) = G(F Γ . F A) = G F Γ . G F A],
    which is [G] of [F(B)] moved along [F]'s path, moved along [G]'s
    ([cm_ty_ext_compose]); terms over a comprehension likewise
    ([cm_ext_total_compose]). So when [F] and [G] preserve the base
    type, the unit, identity, Σ- or Π-types, so does [G ∘ F]
    ([preserves_base_compose], [preserves_unit_compose],
    [preserves_id_compose], [preserves_sigma_compose],
    [preserves_pi_compose]): each equation of [G ∘ F] is that of [F]
    under [G] followed by that of [G], the terms compared with their
    types.

    Original. A step towards the 2-cell of Castellan, Clairambault and
    Dybjer, "Undecidability of equality in the free locally cartesian
    closed category (extended version)", Logical Methods in Computer
    Science 13(4), 2017, arXiv 1504.03995v3, section 3.4.1 (page 11):
    the term model's morphism into the glued cwf, followed by a
    projection, is compared with the identity by initiality.

    Contents:
    1. Types and terms over a comprehension
    2. The base type, the unit and identity types
    3. Σ- and Π-types

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFUnit CwFIdentity CwFSigma CwFPi
  CwFMorphism CwFMorUnitId CwFMorSigma CwFMorPi CwFTransport CwFGlueSigma.

Section Compose.

  Context `{Funext} {C D E : PreCategory} {M : CwF C} {N : CwF D} {O : CwF E}
    (F : CwFMor M N) (G : CwFMor N O).

  Local Notation GF := (cwfmor_compose F G).
  Local Notation TyN := (cwf_ty N).
  Local Notation TmN := (cwf_tm N).
  Local Notation TyO := (cwf_ty O).
  Local Notation TmO := (cwf_tm O).

  (** * 1. Types and terms over a comprehension *)

  (** [G B] and [G b] moved along [G e₁ · e₂] are [G] of [B] and [b] moved along [e₁], moved
      along [e₂]. *)
  Lemma transport_ext_compose {X Y : D} (e1 : X = Y) {Z : E} (e2 : cm_fun G Y = Z)
    (B : TyN X) (b : TmN (X; B))
    : ((transport (fun W : E => TyO W) (ap (cm_fun G) e1 @ e2) (cm_ty G B);
        transportD (fun W : E => TyO W) (fun W B' => TmO (W; B')) (ap (cm_fun G) e1 @ e2)
          (cm_ty G B) (cm_tm G b)) : total_tm_ob O Z)
      = (transport (fun W : E => TyO W) e2 (cm_ty G (transport (fun W : D => TyN W) e1 B));
         transportD (fun W : E => TyO W) (fun W B' => TmO (W; B')) e2 _
           (cm_tm G (transportD (fun W : D => TyN W) (fun W B' => TmN (W; B')) e1 B b))).
  Proof. destruct e1, e2. reflexivity. Qed.

  Lemma transport_ty_compose {X Y : D} (e1 : X = Y) {Z : E} (e2 : cm_fun G Y = Z) (B : TyN X)
    : transport (fun W : E => TyO W) (ap (cm_fun G) e1 @ e2) (cm_ty G B)
      = transport (fun W : E => TyO W) e2 (cm_ty G (transport (fun W : D => TyN W) e1 B)).
  Proof. destruct e1, e2. reflexivity. Qed.

  (** [(G ∘ F)(B)⁺ = G(F(B)⁺)⁺]. *)
  Lemma cm_ty_ext_compose {Γ : C} {A : cwf_ty M Γ} (B : cwf_ty M (cwf_ext M Γ A))
    : cm_ty_ext GF B = cm_ty_ext G (cm_ty_ext F B).
  Proof. exact (transport_ty_compose (cm_ext F Γ A) (cm_ext G _ _) (cm_ty F B)). Qed.

  (** [((G ∘ F)(B)⁺; (G ∘ F)(b)⁺) = (G(F(B)⁺)⁺; G(F(b)⁺)⁺)]. *)
  Lemma cm_ext_total_compose {Γ : C} {A : cwf_ty M Γ} {B : cwf_ty M (cwf_ext M Γ A)}
    (b : cwf_tm M (cwf_ext M Γ A; B))
    : ((cm_ty_ext GF B; cm_tm_ext GF b) : total_tm_ob O _)
      = (cm_ty_ext G (cm_ty_ext F B); cm_tm_ext G (cm_tm_ext F b)).
  Proof. exact (transport_ext_compose (cm_ext F Γ A) (cm_ext G _ _) (cm_ty F B) (cm_tm F b)). Qed.

  (** * 2. The base type, the unit and identity types *)

  Definition preserves_base_compose {ob : cwf_ty M (cwf_empty M)} {ob' : TyN (cwf_empty N)}
    {ob'' : TyO (cwf_empty O)} (hF : PreservesBase F ob ob') (hG : PreservesBase G ob' ob'')
    : PreservesBase GF ob ob''
    := transport_ty_compose (cm_empty F) (cm_empty G) (cm_ty F ob)
       @ ap (fun B => transport (fun W : E => TyO W) (cm_empty G) (cm_ty G B)) hF @ hG.

  Example preserves_base_compose_def {ob : cwf_ty M (cwf_empty M)} {ob' : TyN (cwf_empty N)}
    {ob'' : TyO (cwf_empty O)} (hF : PreservesBase F ob ob') (hG : PreservesBase G ob' ob'')
    : preserves_base_compose hF hG
      = transport_ty_compose (cm_empty F) (cm_empty G) (cm_ty F ob)
        @ ap (fun B => transport (fun W : E => TyO W) (cm_empty G) (cm_ty G B)) hF @ hG
    := idpath.

  Definition preserves_unit_compose {U : UnitStr M} {U' : UnitStr N} {U'' : UnitStr O}
    (hF : PreservesUnit F U U') (hG : PreservesUnit G U' U'')
    : PreservesUnit GF U U''
    := fun Γ => ap (cm_ty G) (hF Γ) @ hG (cm_fun F Γ).

  Example preserves_unit_compose_app {U : UnitStr M} {U' : UnitStr N} {U'' : UnitStr O}
    (hF : PreservesUnit F U U') (hG : PreservesUnit G U' U'') (Γ : C)
    : preserves_unit_compose hF hG Γ = ap (cm_ty G) (hF Γ) @ hG (cm_fun F Γ) := idpath.

  Definition preserves_id_compose {J : IdStr M} {J' : IdStr N} {J'' : IdStr O}
    (hF : PreservesId F J J') (hG : PreservesId G J' J'')
    : PreservesId GF J J''
    := fun Γ A a a' => ap (cm_ty G) (hF Γ A a a') @ hG _ (cm_ty F A) (cm_tm F a) (cm_tm F a').

  Example preserves_id_compose_app {J : IdStr M} {J' : IdStr N} {J'' : IdStr O}
    (hF : PreservesId F J J') (hG : PreservesId G J' J'') (Γ : C) (A : cwf_ty M Γ)
    (a a' : cwf_tm M (Γ; A))
    : preserves_id_compose hF hG Γ A a a'
      = ap (cm_ty G) (hF Γ A a a') @ hG _ (cm_ty F A) (cm_tm F a) (cm_tm F a') := idpath.

  (** * 3. Σ- and Π-types *)

  Section Pi.

    Context {Q : PiStr M} {Q' : PiStr N} {Q'' : PiStr O} (hF : PreservesPi F Q Q')
      (hG : PreservesPi G Q' Q'').

    Definition preserves_pi_compose_ty (Γ : C) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A))
      : cm_ty GF (pi_ty Q A B) = pi_ty Q'' (cm_ty GF A) (cm_ty_ext GF B)
      := ap (cm_ty G) (pres_pi_ty hF Γ A B) @ pres_pi_ty hG _ (cm_ty F A) (cm_ty_ext F B)
         @ ap (pi_ty Q'' (cm_ty GF A)) (cm_ty_ext_compose B)^.

    Lemma preserves_pi_compose_lam (Γ : C) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A))
      (b : cwf_tm M (cwf_ext M Γ A; B))
      : transport (fun B' => TmO (cm_fun GF Γ; B')) (preserves_pi_compose_ty Γ A B)
          (cm_tm GF (pi_lam Q b))
        = pi_lam Q'' (cm_tm_ext GF b).
    Proof.
      apply (total_path_transport O _ _ _).
      refine (ap (cm_total G) ((total_transport_fwd N (pres_pi_ty hF Γ A B) _)^
                               @ ap (exist (fun T => TmN (cm_fun F Γ; T)) _)
                                   (pres_pi_lam hF Γ A B b)) @ _).
      refine ((total_transport_fwd O (pres_pi_ty hG _ _ _) _)^
              @ ap (exist (fun T => TmO (cm_fun GF Γ; T)) _)
                  (pres_pi_lam hG _ _ _ (cm_tm_ext F b)) @ _).
      exact (ap (fun w : total_tm_ob O _ =>
                   ((pi_ty Q'' (cm_ty GF A) w.1; pi_lam Q'' w.2) : total_tm_ob O _))
               (cm_ext_total_compose b)^).
    Qed.

    Definition preserves_pi_compose : PreservesPi GF Q Q''
      := @Build_PreservesPi _ _ _ _ _ GF Q Q'' preserves_pi_compose_ty preserves_pi_compose_lam.

    Example preserves_pi_compose_pi_ty (Γ : C) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A))
      : pres_pi_ty preserves_pi_compose Γ A B = preserves_pi_compose_ty Γ A B := idpath.

  End Pi.

  Section Sigma.

    Context {S : SigmaStr M} {S' : SigmaStr N} {S'' : SigmaStr O} (hF : PreservesSigma F S S')
      (hG : PreservesSigma G S' S'').

    Definition preserves_sigma_compose_ty (Γ : C) (A : cwf_ty M Γ)
      (B : cwf_ty M (cwf_ext M Γ A))
      : cm_ty GF (sig_ty S A B) = sig_ty S'' (cm_ty GF A) (cm_ty_ext GF B)
      := ap (cm_ty G) (pres_sig_ty hF Γ A B) @ pres_sig_ty hG _ (cm_ty F A) (cm_ty_ext F B)
         @ ap (sig_ty S'' (cm_ty GF A)) (cm_ty_ext_compose B)^.

    Lemma preserves_sigma_compose_pair (Γ : C) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A))
      (x : sig_tm_pairs M A B)
      : transport (fun B' => TmO (cm_fun GF Γ; B')) (preserves_sigma_compose_ty Γ A B)
          (cm_tm GF (sig_pair S x))
        = sig_pair S'' (cm_pairs GF x).
    Proof.
      apply (total_path_transport O _ _ _).
      refine (ap (cm_total G) ((total_transport_fwd N (pres_sig_ty hF Γ A B) _)^
                               @ ap (exist (fun T => TmN (cm_fun F Γ; T)) _)
                                   (pres_sig_pair hF Γ A B x)) @ _).
      refine ((total_transport_fwd O (pres_sig_ty hG _ _ _) _)^
              @ ap (exist (fun T => TmO (cm_fun GF Γ; T)) _)
                  (pres_sig_pair hG _ _ _ (cm_pairs F x)) @ _).
      srefine (sig_pair_total O S'' (cm_ty_ext_compose B)^ _ _ _ _).
      - reflexivity.
      - refine (total_transport_fwd O _ _ @ _).
        refine (ap (cm_total G) (total_transport_fwd N _ _) @ _).
        exact (total_transport_fwd O _ _)^.
    Qed.

    Definition preserves_sigma_compose : PreservesSigma GF S S''
      := @Build_PreservesSigma _ _ _ _ _ GF S S'' preserves_sigma_compose_ty
           preserves_sigma_compose_pair.

    Example preserves_sigma_compose_sig_ty (Γ : C) (A : cwf_ty M Γ)
      (B : cwf_ty M (cwf_ext M Γ A))
      : pres_sig_ty preserves_sigma_compose Γ A B = preserves_sigma_compose_ty Γ A B := idpath.

  End Sigma.

End Compose.
