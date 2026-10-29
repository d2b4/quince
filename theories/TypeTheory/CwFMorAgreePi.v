(** Agreement of two strict morphisms of categories with families, in
    the sense of [CwFMorAgree], closed under Π-types. When [G1] and [G2]
    both preserve the Π-structures, [Π(A, B)] agrees when [A] and [B]
    do, [λ(b)] when [A] and [b] do, and [λ⁻¹(c)] when [A], [B] and [c]
    do. Each follows from a statement about one cwf, that [Π], [λ] and
    [λ⁻¹] commute with transport along a path of contexts, read through
    [ext_path] over the comprehension.

    Original, toward the uniqueness half of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 10 (page 43), as
    [CwFMorAgree].

    Contents:
    1. Along paths of contexts
    2. Two morphisms

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFWeaken, CwFPi, CwFMorphism,
    CwFTransport, CwFMorPi, CwFMorSigma, CwFMorAgree, CwFMorAgreeExt;
    Categories Category, Functor, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFPi CwFMorphism CwFTransport
  CwFMorPi CwFMorSigma CwFMorAgree CwFMorAgreeExt.

(** * 1. Along paths of contexts *)

Section Transport.

  Context `{Funext} {C : PreCategory} (M : CwF C) (P : PiStr M).

  Local Notation Ty := (cwf_ty M).
  Local Notation TT := (total_tm_ob M).

  Lemma transport_pi_ty {Z Z' : C} (e : Z = Z') {A : Ty Z} {A' : Ty Z'}
    (r : transport (fun W => Ty W) e A = A') {B : Ty (cwf_ext M Z A)} {B' : Ty (cwf_ext M Z' A')}
    (rB : transport (fun W => Ty W) (ext_path M e A A' r) B = B')
    : transport (fun W => Ty W) e (pi_ty P A B) = pi_ty P A' B'.
  Proof. destruct e. cbn in r. destruct r. cbn in rB. destruct rB. reflexivity. Qed.

  Lemma transport_pi_lam {Z Z' : C} (e : Z = Z') {A : Ty Z} {A' : Ty Z'}
    (r : transport (fun W => Ty W) e A = A') {B : Ty (cwf_ext M Z A)} {B' : Ty (cwf_ext M Z' A')}
    {b : cwf_tm M (cwf_ext M Z A; B)} {b' : cwf_tm M (cwf_ext M Z' A'; B')}
    (rb : transport (fun W => TT W) (ext_path M e A A' r) (B; b) = (B'; b'))
    : transport (fun W => TT W) e (pi_ty P A B; pi_lam P b) = (pi_ty P A' B'; pi_lam P b').
  Proof.
    destruct e. cbn in r. destruct r. cbn in rb.
    exact (ap (fun z : TT _ => ((pi_ty P A z.1; pi_lam P z.2) : TT _)) rb).
  Qed.

  Lemma transport_pi_unlam {Z Z' : C} (e : Z = Z') {A : Ty Z} {A' : Ty Z'}
    (r : transport (fun W => Ty W) e A = A') {B : Ty (cwf_ext M Z A)} {B' : Ty (cwf_ext M Z' A')}
    (rB : transport (fun W => Ty W) (ext_path M e A A' r) B = B')
    {c : cwf_tm M (Z; pi_ty P A B)} {c' : cwf_tm M (Z'; pi_ty P A' B')}
    (hc : transport (fun W => TT W) e (pi_ty P A B; c) = (pi_ty P A' B'; c'))
    : transport (fun W => TT W) (ext_path M e A A' r) (B; pi_unlam M P c) = (B'; pi_unlam M P c').
  Proof.
    destruct e. cbn in r. destruct r. cbn in rB. destruct rB. cbn in hc |- *.
    exact (ap (fun c'' => (B; pi_unlam M P c'') : TT _) (total_path_transport M idpath _ _ hc)).
  Qed.

End Transport.

(** * 2. Two morphisms *)

Section Agree.

  Context `{Funext} {C0 C : PreCategory} {M0 : CwF C0} {M : CwF C} `{IsHSet (cat_ob C)}
    (G1 G2 : CwFMor M0 M) {P0 : PiStr M0} {P : PiStr M} (h1 : PreservesPi G1 P0 P)
    (h2 : PreservesPi G2 P0 P).

  Local Notation TT := (total_tm_ob M).
  Local Notation F1 := (cm_fun G1).
  Local Notation F2 := (cm_fun G2).
  Local Notation AgreeTy := (AgreeTy G1 G2).
  Local Notation AgreeTot := (AgreeTot G1 G2).
  Local Notation agree_ext := (agree_ext G1 G2).

  Lemma agree_pi_ty {X : C0} {A : cwf_ty M0 X} {B : cwf_ty M0 (cwf_ext M0 X A)} (hA : AgreeTy A)
    (hB : AgreeTy B) : AgreeTy (pi_ty P0 A B).
  Proof.
    intro e. refine (ap _ (pres_pi_ty h1 X A B) @ _ @ (pres_pi_ty h2 X A B)^).
    apply (transport_pi_ty M P e (hA e)).
    exact (agree_ext_fwd G1 G2 (fun W => cwf_ty M W) e hA (hB _)).
  Qed.

  Lemma agree_lam {X : C0} {A : cwf_ty M0 X} {B : cwf_ty M0 (cwf_ext M0 X A)}
    {b : cwf_tm M0 (cwf_ext M0 X A; B)} (hA : AgreeTy A) (hb : AgreeTot ((B; b) : total_tm_ob M0 _))
    : AgreeTot ((pi_ty P0 A B; pi_lam P0 b) : total_tm_ob M0 _).
  Proof.
    intro e.
    refine (ap (transport (fun W => TT W) e)
              (path_sigma' _ (pres_pi_ty h1 X A B) (pres_pi_lam h1 X A B b)) @ _
            @ (path_sigma' _ (pres_pi_ty h2 X A B) (pres_pi_lam h2 X A B b))^).
    apply (transport_pi_lam M P e (hA e)).
    refine (ap _ (cm_tot_ext G1 B b) @ _ @ (cm_tot_ext G2 B b)^).
    exact (agree_ext_fwd G1 G2 (fun W => TT W) e hA (hb _)).
  Qed.

  Lemma agree_unlam {X : C0} {A : cwf_ty M0 X} {B : cwf_ty M0 (cwf_ext M0 X A)}
    {c : cwf_tm M0 (X; pi_ty P0 A B)} (eX : F1 X = F2 X) (hA : AgreeTy A) (hB : AgreeTy B)
    (hc : AgreeTot ((pi_ty P0 A B; c) : total_tm_ob M0 _))
    : AgreeTot ((B; pi_unlam M0 P0 c) : total_tm_ob M0 _).
  Proof.
    intro e. destruct (path_ishprop (agree_ext eX hA) e).
    apply (agree_ext_back G1 G2 (fun W => TT W) eX hA).
    refine (ap _ (cm_tot_ext G1 B _)^ @ _ @ cm_tot_ext G2 B _).
    refine (ap (fun t => transport (fun W => TT W) _ ((_; t) : TT _)) (preserves_pi_unlam G1 h1 c)
            @ _ @ ap (fun t => (_; t) : TT _) (preserves_pi_unlam G2 h2 c)^).
    apply (transport_pi_unlam M P eX (hA eX)
             (agree_ext_fwd G1 G2 (fun W => cwf_ty M W) eX hA (hB _))).
    exact (ap _ (total_transport_fwd M _ _) @ hc eX @ (total_transport_fwd M _ _)^).
  Qed.

End Agree.
