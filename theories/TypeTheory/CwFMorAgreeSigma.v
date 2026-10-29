(** Agreement of two strict morphisms of categories with families, in
    the sense of [CwFMorAgree], closed under Σ-types. When [G1] and
    [G2] both preserve the Σ-structures, [Σ(A, B)] agrees when [A] and
    [B] do. A pair [⟨a, b⟩] agrees when [a] and [b] do. Then [fst c] and
    [snd c] agree when [c] does: [c] is the pair of its projections, and
    pairing is injective. Each follows from a statement about one cwf:
    [Σ] and pairing commute with transport along a path of contexts, in
    both directions.

    Original, toward the uniqueness half of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 10 (page 43), as
    [CwFMorAgree].

    Contents:
    1. Along paths of contexts
    2. Two morphisms

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFWeaken, CwFSigma,
    CwFMorphism, CwFTransport, CwFMorPi, CwFMorSigma, CwFMorAgree,
    CwFMorAgreeExt; Categories Category, Functor, Elements; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFSigma CwFMorphism
  CwFTransport CwFMorPi CwFMorSigma CwFMorAgree CwFMorAgreeExt.

(** * 1. Along paths of contexts *)

Section Transport.

  Context `{Funext} {C : PreCategory} (M : CwF C) (S : SigmaStr M).

  Local Notation Ty := (cwf_ty M).
  Local Notation TT := (total_tm_ob M).

  Lemma transport_sig_ty {Z Z' : C} (e : Z = Z') {A : Ty Z} {A' : Ty Z'}
    (r : transport (fun W => Ty W) e A = A') {B : Ty (cwf_ext M Z A)} {B' : Ty (cwf_ext M Z' A')}
    (rB : transport (fun W => Ty W) (ext_path M e A A' r) B = B')
    : transport (fun W => Ty W) e (sig_ty S A B) = sig_ty S A' B'.
  Proof. destruct e. cbn in r. destruct r. cbn in rB. destruct rB. reflexivity. Qed.

  Lemma transport_sig_pair {Z Z' : C} (e : Z = Z') {A : Ty Z} {A' : Ty Z'}
    (r : transport (fun W => Ty W) e A = A') {B : Ty (cwf_ext M Z A)} {B' : Ty (cwf_ext M Z' A')}
    (rB : transport (fun W => Ty W) (ext_path M e A A' r) B = B')
    {x : sig_tm_pairs M A B} {x' : sig_tm_pairs M A' B'}
    (ha : transport (fun W => TT W) e (A; x.1) = (A'; x'.1))
    (hb : transport (fun W => TT W) e (ty_subst Ty (cwf_inst M x.1) B; x.2)
          = (ty_subst Ty (cwf_inst M x'.1) B'; x'.2))
    : transport (fun W => TT W) e (sig_ty S A B; sig_pair S x) = (sig_ty S A' B'; sig_pair S x').
  Proof.
    destruct e. cbn in r. destruct r. cbn in rB. destruct rB. cbn in ha, hb.
    destruct x as [a b], x' as [a' b']. cbn in *.
    destruct (total_path_transport M idpath a a' ha). cbn in hb.
    destruct (total_path_transport M idpath b b' hb). reflexivity.
  Qed.

  Lemma transport_sig_unpair {Z Z' : C} (e : Z = Z') {A : Ty Z} {A' : Ty Z'}
    (r : transport (fun W => Ty W) e A = A') {B : Ty (cwf_ext M Z A)} {B' : Ty (cwf_ext M Z' A')}
    (rB : transport (fun W => Ty W) (ext_path M e A A' r) B = B')
    {x : sig_tm_pairs M A B} {x' : sig_tm_pairs M A' B'}
    (hc : transport (fun W => TT W) e (sig_ty S A B; sig_pair S x)
          = (sig_ty S A' B'; sig_pair S x'))
    : (transport (fun W => TT W) e (A; x.1) = (A'; x'.1))
      * (transport (fun W => TT W) e (ty_subst Ty (cwf_inst M x.1) B; x.2)
         = (ty_subst Ty (cwf_inst M x'.1) B'; x'.2)).
  Proof.
    destruct e. cbn in r. destruct r. cbn in rB. destruct rB. cbn in hc.
    destruct (@equiv_inj _ _ _ (sig_pair_equiv _ S Z A B) _ _
                (total_path_transport M idpath _ _ hc)).
    split; reflexivity.
  Qed.

End Transport.

(** * 2. Two morphisms *)

Section Agree.

  Context `{Funext} {C0 C : PreCategory} {M0 : CwF C0} {M : CwF C} `{IsHSet (cat_ob C)}
    (G1 G2 : CwFMor M0 M) {S0 : SigmaStr M0} {S : SigmaStr M} (h1 : PreservesSigma G1 S0 S)
    (h2 : PreservesSigma G2 S0 S).

  Local Notation TT := (total_tm_ob M).
  Local Notation TT0 := (total_tm_ob M0).
  Local Notation F1 := (cm_fun G1).
  Local Notation F2 := (cm_fun G2).
  Local Notation AgreeTy := (AgreeTy G1 G2).
  Local Notation AgreeTot := (AgreeTot G1 G2).

  Lemma agree_sig_ty {X : C0} {A : cwf_ty M0 X} {B : cwf_ty M0 (cwf_ext M0 X A)} (hA : AgreeTy A)
    (hB : AgreeTy B) : AgreeTy (sig_ty S0 A B).
  Proof.
    intro e. refine (ap _ (pres_sig_ty h1 X A B) @ _ @ (pres_sig_ty h2 X A B)^).
    apply (transport_sig_ty M S e (hA e)).
    exact (agree_ext_fwd G1 G2 (fun W => cwf_ty M W) e hA (hB _)).
  Qed.

  Lemma agree_pair {X : C0} {A : cwf_ty M0 X} {B : cwf_ty M0 (cwf_ext M0 X A)}
    {x : sig_tm_pairs M0 A B} (hA : AgreeTy A) (hB : AgreeTy B)
    (ha : AgreeTot ((A; x.1) : TT0 X))
    (hb : AgreeTot ((ty_subst (cwf_ty M0) (cwf_inst M0 x.1) B; x.2) : TT0 X))
    : AgreeTot ((sig_ty S0 A B; sig_pair S0 x) : TT0 X).
  Proof.
    intro e.
    refine (ap (transport (fun W => TT W) e)
              (path_sigma' _ (pres_sig_ty h1 X A B) (pres_sig_pair h1 X A B x)) @ _
            @ (path_sigma' _ (pres_sig_ty h2 X A B) (pres_sig_pair h2 X A B x))^).
    apply (transport_sig_pair M S e (hA e)
             (agree_ext_fwd G1 G2 (fun W => cwf_ty M W) e hA (hB _))).
    - exact (ha e).
    - exact (ap _ (total_transport_fwd M _ _) @ hb e @ (total_transport_fwd M _ _)^).
  Qed.

  (** [G c] is the pair of [G]'s images of [c]'s projections. *)
  Lemma cm_sig_tot (G : CwFMor M0 M) (h : PreservesSigma G S0 S) {X : C0} {A : cwf_ty M0 X}
    {B : cwf_ty M0 (cwf_ext M0 X A)} (c : cwf_tm M0 (X; sig_ty S0 A B))
    : ((cm_ty G (sig_ty S0 A B); cm_tm G c) : TT _)
      = (sig_ty S (cm_ty G A) (cm_ty_ext G B); sig_pair S (cm_pairs G (sig_unpair M0 S0 c))).
  Proof.
    refine (ap (fun c' : cwf_tm M0 (X; sig_ty S0 A B) =>
                  ((cm_ty G (sig_ty S0 A B); cm_tm G c') : TT _))
              (@eisretr _ _ _ (sig_pair_equiv _ S0 X A B) c)^ @ _).
    exact (path_sigma' _ (pres_sig_ty h X A B) (pres_sig_pair h X A B _)).
  Qed.

  Lemma agree_unpair {X : C0} {A : cwf_ty M0 X} {B : cwf_ty M0 (cwf_ext M0 X A)}
    {c : cwf_tm M0 (X; sig_ty S0 A B)} (hA : AgreeTy A) (hB : AgreeTy B)
    (hc : AgreeTot ((sig_ty S0 A B; c) : TT0 X))
    : AgreeTot ((A; sig_fst S0 c) : TT0 X)
      * AgreeTot ((ty_subst (cwf_ty M0) (cwf_inst M0 (sig_fst S0 c)) B; sig_snd S0 c) : TT0 X).
  Proof.
    srefine (_, _); intro e;
      pose proof (transport_sig_unpair M S e (hA e)
                    (agree_ext_fwd G1 G2 (fun W => cwf_ty M W) e hA (hB _))
                    (ap _ (cm_sig_tot G1 h1 c)^ @ hc e @ cm_sig_tot G2 h2 c)) as h.
    - exact (fst h).
    - exact (ap _ (total_transport_fwd M _ _)^ @ snd h @ total_transport_fwd M _ _).
  Qed.

End Agree.
