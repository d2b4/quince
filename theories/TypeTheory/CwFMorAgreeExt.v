(** Agreement of two strict morphisms of categories with families, in
    the sense of [CwFMorAgree], on comprehensions. One morphism [G]
    sends [p] and [q] to [p] and [q] along its path
    [G (X.A) = G X . G A] ([cm_p_ext], [cm_q_ext], from [cm_ext_pq]).
    For two, [p] and [q] agree once the context and the type agree,
    and a substitution [u] into [X.A] agrees when [u · p] and [q[u]]
    do, since [M]'s comprehension determines [u] by them
    ([path_cwf_ext]). A family over a comprehension moves along the
    path [agree_ext] as along [cm_ext] and [ext_path]
    ([agree_ext_fwd], [agree_ext_back]); [cm_tot_ext] reads [F]'s term
    over [F X . F A] with its type.

    Original, toward the uniqueness half of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 10 (page 43), as
    [CwFMorAgree].

    Contents:
    1. Along paths of contexts
    2. One morphism
    3. Two morphisms
    4. Families over a comprehension

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFWeaken, CwFMorphism,
    CwFTransport, CwFMorPi, CwFMorSigma, CwFMorAgree; Categories Category,
    Functor, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFMorphism CwFTransport
  CwFMorPi CwFMorSigma CwFMorAgree.

(** * 1. Along paths of contexts *)

(** A composite path at either end of a substitution, split into a
    transport at that end. *)
Lemma hom_transport_concat_l {C : PreCategory} {X X' X'' Y Y' : C} (e : X = X') (e' : X' = X'')
  (f : Y = Y') (h : hom X Y)
  : hom_transport (e @ e') f h = transport (fun Z => hom Z Y') e' (hom_transport e f h).
Proof. destruct e, e', f. reflexivity. Qed.

Lemma hom_transport_concat_r {C : PreCategory} {X X' Y Y' Y'' : C} (e : X = X') (f : Y = Y')
  (f' : Y' = Y'') (h : hom X Y)
  : hom_transport e (f @ f') h = transport (fun Z => hom X' Z) f' (hom_transport e f h).
Proof. destruct e, f, f'. reflexivity. Qed.

Lemma hom_transport_target_pp {C : PreCategory} {X X' Y Y' Y'' : C} (e : X = X') (f : Y = Y')
  (f' : Y' = Y'') (h : hom X Y)
  : hom_transport e (f @ f') h = hom_transport e f' (transport (fun Z => hom X Z) f h).
Proof. destruct e, f, f'. reflexivity. Qed.

(** A substitution into a comprehension carried along paths of its
    ends: its projection and its term. *)
Section ExtTransport.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Lemma ext_hom_transport_p {Z Z' Γ Γ' : C} (e : Z = Z') (eΓ : Γ = Γ') {A : cwf_ty M Γ}
    {A' : cwf_ty M Γ'} (r : transport (fun W => cwf_ty M W) eΓ A = A') (v : hom Z (cwf_ext M Γ A))
    : cat_comp (hom_transport e (ext_path M eΓ A A' r) v) (cwf_p M Γ' A')
      = hom_transport e eΓ (cat_comp v (cwf_p M Γ A)).
  Proof. destruct eΓ. cbn in r. destruct r, e. reflexivity. Qed.

  Lemma ext_hom_transport_tm {Z Z' Γ Γ' : C} (e : Z = Z') (eΓ : Γ = Γ') {A : cwf_ty M Γ}
    {A' : cwf_ty M Γ'} (r : transport (fun W => cwf_ty M W) eΓ A = A') (v : hom Z (cwf_ext M Γ A))
    : cwf_ext_tm M (hom_transport e (ext_path M eΓ A A' r) v)
      = transport (fun W => total_tm_ob M W) e (cwf_ext_tm M v).
  Proof. destruct eΓ. cbn in r. destruct r, e. reflexivity. Qed.

End ExtTransport.

(** * 2. One morphism *)

(** One strict morphism on [p] and [q], along its path
    [F (X.A) = F X . F A]. *)
Section Single.

  Context `{Funext} {C0 C : PreCategory} {M0 : CwF C0} {M : CwF C} (G : CwFMor M0 M).

  Lemma cm_p_ext (X : C0) (A : cwf_ty M0 X)
    : transport (fun Z => hom Z (cm_fun G X)) (cm_ext G X A) (fmor (cm_fun G) (cwf_p M0 X A))
      = cwf_p M (cm_fun G X) (cm_ty G A).
  Proof.
    exact ((fst (transport_cwf_ext_data M (cm_ext G X A) _))^ @ ap pr1 (cm_ext_pq G X A)).
  Qed.

  Lemma cm_q_ext (X : C0) (A : cwf_ty M0 X)
    : transport (total_tm_ob M) (cm_ext G X A) (cm_total G (cwf_total_el M0 X A))
      = cwf_total_el M (cm_fun G X) (cm_ty G A).
  Proof.
    refine (ap (transport (fun Z => total_tm_ob M Z) (cm_ext G X A))
              (total_transport_fwd M (cm_ty_subst G (cwf_p M0 X A) A) (cm_tm G (cwf_q M0 X A)))^
            @ _).
    refine ((snd (transport_cwf_ext_data M (A := cm_ty G A) (cm_ext G X A) (_; _)))^ @ _).
    exact (ap (fun y : cwf_ext_data M _ _ _ => ((ty_subst (cwf_ty M) y.1 _; y.2) : total_tm_ob M _))
             (cm_ext_pq G X A)).
  Qed.

  (** [F b] over [F X . F A], with its type, is [F b] carried along
      [cm_ext]. *)
  Lemma cm_tot_ext {X : C0} {A : cwf_ty M0 X} (B : cwf_ty M0 (cwf_ext M0 X A))
    (b : cwf_tm M0 (cwf_ext M0 X A; B))
    : ((cm_ty_ext G B; cm_tm_ext G b) : total_tm_ob M _)
      = transport (fun Z => total_tm_ob M Z) (cm_ext G X A) (cm_ty G B; cm_tm G b).
  Proof. unfold cm_ty_ext, cm_tm_ext. destruct (cm_ext G X A). reflexivity. Qed.

End Single.

(** * 3. Two morphisms *)

Section Agree.

  Context `{Funext} {C0 C : PreCategory} {M0 : CwF C0} {M : CwF C} `{IsHSet (cat_ob C)}
    (G1 G2 : CwFMor M0 M).

  Local Notation TT := (total_tm_ob M).
  Local Notation F1 := (cm_fun G1).
  Local Notation F2 := (cm_fun G2).
  Local Notation AgreeTy := (AgreeTy G1 G2).
  Local Notation AgreeTot := (AgreeTot G1 G2).
  Local Notation AgreeSub := (AgreeSub G1 G2).
  Local Notation agree_ext := (agree_ext G1 G2).

  Lemma agree_p {X : C0} {A : cwf_ty M0 X} (eX : F1 X = F2 X) (hA : AgreeTy A)
    : AgreeSub (cwf_p M0 X A).
  Proof.
    intros e f. destruct (path_ishprop (agree_ext eX hA) e), (path_ishprop eX f).
    unfold agree_ext. refine (hom_transport_concat_l _ _ _ _ @ _).
    refine (ap (transport (fun Z => hom Z (F2 X)) (cm_ext G2 X A)^)
              (ext_path_p M eX _ _ (hA eX) _ _ (cm_p_ext G1 X A)) @ _).
    exact (ap _ (cm_p_ext G2 X A)^ @ transport_Vp (fun Z => hom Z (F2 X)) _ _).
  Qed.

  Lemma agree_q {X : C0} {A : cwf_ty M0 X} (eX : F1 X = F2 X) (hA : AgreeTy A)
    : AgreeTot (cwf_total_el M0 X A).
  Proof.
    intro e. destruct (path_ishprop (agree_ext eX hA) e). unfold agree_ext.
    refine (transport_pp TT _ _ _ @ _).
    refine (ap (transport TT (cm_ext G2 X A)^)
              (ext_path_q M eX _ _ (hA eX) _ _ (cm_q_ext G1 X A)) @ _).
    exact (ap _ (cm_q_ext G2 X A)^ @ transport_Vp TT _ _).
  Qed.

  (** A substitution into a comprehension agrees when its projection
      and its term do. *)
  Lemma agree_ext_hom {Y X : C0} {A : cwf_ty M0 X} {u : hom Y (cwf_ext M0 X A)}
    (eY : F1 Y = F2 Y) (eX : F1 X = F2 X) (hA : AgreeTy A)
    (hp : AgreeSub (cat_comp u (cwf_p M0 X A))) (hq : AgreeTot (cwf_ext_tm M0 u))
    : AgreeSub u.
  Proof.
    intros e f. destruct (path_ishprop eY e), (path_ishprop (agree_ext eX hA) f).
    unfold agree_ext.
    apply (equiv_inj (transport (fun Z => hom (F2 Y) Z) (cm_ext G2 X A))).
    refine (ap _ (hom_transport_concat_r _ _ _ _) @ transport_pV _ _ _ @ _).
    refine (hom_transport_target_pp _ _ _ _ @ _). apply path_cwf_ext.
    - refine (ext_hom_transport_p _ _ _ _ _ @ ap (hom_transport _ _) (cm_ext_hom_p G1 u) @ _).
      exact (hp _ _ @ (cm_ext_hom_p G2 u)^).
    - refine (ext_hom_transport_tm _ _ _ _ _ @ ap (transport TT _) (cm_ext_tm G1 u) @ _).
      exact (hq _ @ (cm_ext_tm G2 u)^).
  Qed.

  (** * 4. Families over a comprehension *)

  (** Along [agree_ext], a family over [C] moves as along [G1]'s path
      [cm_ext], [ext_path] and back along [G2]'s. *)
  Lemma agree_ext_fwd {X : C0} {A : cwf_ty M0 X} (P : C -> Type) (eX : F1 X = F2 X)
    (hA : AgreeTy A) {x1 : P (F1 (cwf_ext M0 X A))} {x2 : P (F2 (cwf_ext M0 X A))}
    (h : transport P (agree_ext eX hA) x1 = x2)
    : transport P (ext_path M eX _ _ (hA eX)) (transport P (cm_ext G1 X A) x1)
      = transport P (cm_ext G2 X A) x2.
  Proof.
    refine ((transport_pp P _ _ _)^ @ _).
    refine ((transport_pV P (cm_ext G2 X A) _)^ @ ap _ _).
    exact ((transport_pp P _ _ _)^ @ h).
  Qed.

  Lemma agree_ext_back {X : C0} {A : cwf_ty M0 X} (P : C -> Type) (eX : F1 X = F2 X)
    (hA : AgreeTy A) {x1 : P (F1 (cwf_ext M0 X A))} {x2 : P (F2 (cwf_ext M0 X A))}
    (h : transport P (ext_path M eX _ _ (hA eX)) (transport P (cm_ext G1 X A) x1)
         = transport P (cm_ext G2 X A) x2)
    : transport P (agree_ext eX hA) x1 = x2.
  Proof.
    refine (transport_pp P _ _ _ @ ap _ (transport_pp P _ _ _ @ h) @ _).
    exact (transport_Vp P _ _).
  Qed.

End Agree.
