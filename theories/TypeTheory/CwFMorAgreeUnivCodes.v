(** Agreement of two strict morphisms at the codes of a universe. For
    [G1 G2 : CwFMor M0 M] into a cwf whose objects form a set, both
    preserving universes [(U₀, El₀)] and [(U, El)] ([CwFMorUniv]), a
    code agrees, in the sense of [CwFMorAgree], exactly when the two
    codes it is sent to ([CwFMorUnivCodes]) agree along every path of
    contexts ([agree_code_fwd], [agree_code_back]). When both morphisms
    preserve the codes of the unit type, of Π or of Σ, the code of the
    unit agrees, and so do the codes of Π and Σ of agreeing codes.

    Original, toward the uniqueness half of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 10 (page 43), with
    the codes of Hofmann, "Syntax and semantics of dependent types"
    (1997), section 2.1.6, page 13, which that theorem does not cover;
    as [CwFMorAgreeUniv] does for the universe.

    Contents:
    1. Along paths of contexts
    2. A code with its type
    3. Two morphisms

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFWeaken, CwFTransport, CwFUnit,
    CwFPi, CwFSigma, CwFUniverse, CwFUniverseCodes, CwFUniverseSigma,
    CwFMorphism, CwFMorSigma, CwFMorAgree, CwFMorUniv, CwFMorAgreeUniv,
    CwFMorUnivCodes; Categories Category, Functor, Elements; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTransport CwFUnit CwFPi
  CwFSigma CwFUniverse CwFUniverseCodes CwFUniverseSigma CwFMorphism CwFMorSigma CwFMorAgree
  CwFMorUniv CwFMorAgreeUniv CwFMorUnivCodes.

(** * 1. Along paths of contexts *)

Section Transport.

  Context `{Funext} {C : PreCategory} (M : CwF C) (V : UnivStr M).

  Local Notation TT := (total_tm_ob M).
  Local Notation UT := (fun W => cwf_tm M (W; univ_ty V W)).
  Local Notation El := (univ_el V).

  (** A code with its type moves as the code alone. *)
  Lemma transport_univ_tot {Z Z' : C} (e : Z = Z') (x : UT Z)
    : transport (fun W => TT W) e ((univ_ty V Z; x) : TT Z) = (univ_ty V Z'; transport UT e x).
  Proof. destruct e. reflexivity. Qed.

  Context `{IsHSet (cat_ob C)}.

  Lemma transport_univ_pi {P : PiStr M} (W : UnivPi V P) {Z Z' : C} (e : Z = Z') {a : UT Z}
    {a' : UT Z'} (ra : transport UT e a = a') {b : UT (cwf_ext M Z (El a))}
    {b' : UT (cwf_ext M Z' (El a'))} (f : cwf_ext M Z (El a) = cwf_ext M Z' (El a'))
    (rb : transport UT f b = b')
    : transport UT e (univ_pi W a b) = univ_pi W a' b'.
  Proof. destruct e, ra. destruct (path_ishprop idpath f), rb. reflexivity. Qed.

  Lemma transport_univ_sig {S : SigmaStr M} (Y : UnivSigma V S) {Z Z' : C} (e : Z = Z') {a : UT Z}
    {a' : UT Z'} (ra : transport UT e a = a') {b : UT (cwf_ext M Z (El a))}
    {b' : UT (cwf_ext M Z' (El a'))} (f : cwf_ext M Z (El a) = cwf_ext M Z' (El a'))
    (rb : transport UT f b = b')
    : transport UT e (univ_sig Y a b) = univ_sig Y a' b'.
  Proof. destruct e, ra. destruct (path_ishprop idpath f), rb. reflexivity. Qed.

End Transport.

(** * 2. A code with its type *)

Lemma cm_total_code `{Funext} {C0 C : PreCategory} {M0 : CwF C0} {M : CwF C} (G : CwFMor M0 M)
  {V0 : UnivStr M0} {V : UnivStr M} (hv : PreservesUniv G V0 V) {X : C0}
  (a : cwf_tm M0 (X; univ_ty V0 X))
  : cm_total G ((univ_ty V0 X; a) : total_tm_ob M0 X)
    = (univ_ty V (cm_fun G X); cm_code G hv a).
Proof. exact (total_transport_fwd M _ _)^. Qed.

(** * 3. Two morphisms *)

Section Agree.

  Context `{Funext} {C0 C : PreCategory} {M0 : CwF C0} {M : CwF C} `{IsHSet (cat_ob C)}
    (G1 G2 : CwFMor M0 M) {V0 : UnivStr M0} {V : UnivStr M}
    (hv1 : PreservesUniv G1 V0 V) (hv2 : PreservesUniv G2 V0 V).

  Local Notation TT := (total_tm_ob M).
  Local Notation UT := (fun W => cwf_tm M (W; univ_ty V W)).
  Local Notation UT0 := (fun W => cwf_tm M0 (W; univ_ty V0 W)).
  Local Notation F1 := (cm_fun G1).
  Local Notation F2 := (cm_fun G2).
  Local Notation AgreeTot := (AgreeTot G1 G2).

  Lemma agree_code_fwd {X : C0} {a : UT0 X} (ha : AgreeTot ((univ_ty V0 X; a) : total_tm_ob M0 X))
    (e : F1 X = F2 X)
    : transport UT e (cm_code G1 hv1 a) = cm_code G2 hv2 a.
  Proof.
    apply (total_path_transport M idpath).
    refine ((transport_univ_tot M V e _)^ @ _).
    exact (ap _ (cm_total_code G1 hv1 a)^ @ ha e @ cm_total_code G2 hv2 a).
  Qed.

  Lemma agree_code_back {X : C0} {a : UT0 X}
    (h : forall e : F1 X = F2 X, transport UT e (cm_code G1 hv1 a) = cm_code G2 hv2 a)
    : AgreeTot ((univ_ty V0 X; a) : total_tm_ob M0 X).
  Proof.
    intro e.
    exact (ap _ (cm_total_code G1 hv1 a) @ transport_univ_tot M V e _
           @ ap (fun x => (univ_ty V (F2 X); x) : TT _) (h e) @ (cm_total_code G2 hv2 a)^).
  Qed.

  (** A code over [X.El a] moves, along [G1]'s path to
      [F1 X . El(F1 a)], the agreement path and back along [G2]'s. *)
  Lemma agree_code_ext {X : C0} {a : UT0 X} (ha : AgreeTot ((univ_ty V0 X; a) : total_tm_ob M0 X))
    {b : UT0 (cwf_ext M0 X (univ_el V0 a))}
    (hb : AgreeTot ((univ_ty V0 _; b) : total_tm_ob M0 _)) (e : F1 X = F2 X)
    : transport UT ((cm_code_ext_path G1 hv1 X a)^
                    @ agree_ext G1 G2 e (agree_univ_el G1 G2 hv1 hv2 ha)
                    @ cm_code_ext_path G2 hv2 X a)
        (cm_code_ext G1 hv1 b)
      = cm_code_ext G2 hv2 b.
  Proof.
    unfold cm_code_ext. refine (transport_pp UT _ _ _ @ ap _ _).
    refine (transport_pp UT _ _ _ @ ap _ (transport_Vp UT _ _) @ _).
    exact (agree_code_fwd hb _).
  Qed.

  Lemma agree_univ_unit {NU0 : UnitStr M0} {NU : UnitStr M} {c0 : UnivUnit V0 NU0}
    {c : UnivUnit V NU} (hu1 : PreservesUnivUnit G1 hv1 c0 c) (hu2 : PreservesUnivUnit G2 hv2 c0 c)
    (X : C0)
    : AgreeTot ((univ_ty V0 X; univ_unit_code c0 X) : total_tm_ob M0 X).
  Proof.
    apply agree_code_back. intro e.
    exact (ap _ (hu1 X) @ apD (univ_unit_code c) e @ (hu2 X)^).
  Qed.

  Lemma agree_univ_pi {P0 : PiStr M0} {P : PiStr M} {W0 : UnivPi V0 P0} {W : UnivPi V P}
    (hp1 : PreservesUnivPi G1 hv1 W0 W) (hp2 : PreservesUnivPi G2 hv2 W0 W) {X : C0}
    {a : UT0 X} {b : UT0 (cwf_ext M0 X (univ_el V0 a))}
    (ha : AgreeTot ((univ_ty V0 X; a) : total_tm_ob M0 X))
    (hb : AgreeTot ((univ_ty V0 _; b) : total_tm_ob M0 _))
    : AgreeTot ((univ_ty V0 X; univ_pi W0 a b) : total_tm_ob M0 X).
  Proof.
    apply agree_code_back. intro e.
    refine (ap _ (hp1 X a b) @ _ @ (hp2 X a b)^).
    exact (transport_univ_pi M V W e (agree_code_fwd ha e) _ (agree_code_ext ha hb e)).
  Qed.

  Lemma agree_univ_sig {S0 : SigmaStr M0} {S : SigmaStr M} {Y0 : UnivSigma V0 S0}
    {Y : UnivSigma V S} (hs1 : PreservesUnivSigma G1 hv1 Y0 Y)
    (hs2 : PreservesUnivSigma G2 hv2 Y0 Y) {X : C0}
    {a : UT0 X} {b : UT0 (cwf_ext M0 X (univ_el V0 a))}
    (ha : AgreeTot ((univ_ty V0 X; a) : total_tm_ob M0 X))
    (hb : AgreeTot ((univ_ty V0 _; b) : total_tm_ob M0 _))
    : AgreeTot ((univ_ty V0 X; univ_sig Y0 a b) : total_tm_ob M0 X).
  Proof.
    apply agree_code_back. intro e.
    refine (ap _ (hs1 X a b) @ _ @ (hs2 X a b)^).
    exact (transport_univ_sig M V Y e (agree_code_fwd ha e) _ (agree_code_ext ha hb e)).
  Qed.

End Agree.
