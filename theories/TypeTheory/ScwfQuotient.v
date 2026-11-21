(** The free simply typed category with families over a set [B] as a
    quotient, and its isomorphism with [FreeSCwF]'s scwf of variables.
    Its substitutions [Δ -> Γ] and terms of type [A] in [Δ] are the raw
    ones of [ScwfSyntax] up to the scwf equations, HoTT's set quotients;
    the operations pass to classes. Evaluation on classes is an
    equivalence onto the tuples of variables [fsub Δ Γ] and the
    variables [fvar Δ A], and it carries each operation to the free
    scwf's own: identity and composition in its category of contexts,
    the empty tuple, the projection [fp], the pair, the last variable,
    and substitution as projection from a tuple. So the scwf generated
    by the operations and equations is, sort by sort and operation by
    operation, the free scwf of variables.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, the proof of Proposition 4 (page 18): the initial
    [B]-scwf built "as in Construction 1", and the one built as a typed
    version of Construction 2, here [FreeSCwF]. The paper says only
    that both constructions give the initial [B]-scwf; here the two are
    compared directly, on the sorts with the operations, as bijections
    commuting with them, not as an isomorphism of objects of a category
    of scwfs.

    Contents:
    1. Classes
    2. The operations on classes
    3. Evaluation on classes
    4. The isomorphism with the free scwf of variables

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Colimits.Quotient.
From Quince.Hierarchy Require Import List.
From Quince.Categories Require Import Category.
From Quince.TypeTheory Require Import FreeSCwF ScwfSyntax ScwfSyntaxNormal.

Section Quotient.

  Context {B : HSet}.

  (** * 1. Classes *)

  Definition fsyq_sub (Δ Γ : list B) : Type := Quotient (@fsyseq B Δ Γ).

  Definition fsyq_tm (Δ : list B) (A : B) : Type := Quotient (@fsyteq B Δ A).

  Global Instance ishset_fsyq_sub (Δ Γ : list B) : IsHSet (fsyq_sub Δ Γ) := _.

  Global Instance ishset_fsyq_tm (Δ : list B) (A : B) : IsHSet (fsyq_tm Δ A) := _.

  Definition fsyq_cls {Δ Γ : list B} (g : fsysub Δ Γ) : fsyq_sub Δ Γ := class_of _ g.

  Definition fsyq_tcls {Δ : list B} {A : B} (a : fsytm Δ A) : fsyq_tm Δ A := class_of _ a.

  Example fsyq_cls_id (Γ : list B) : fsyq_cls (fsys_id Γ) = class_of _ (fsys_id Γ) := idpath.

  Example fsyq_tcls_q (Γ : list B) (A : B) : fsyq_tcls (fsyt_q Γ A) = class_of _ (fsyt_q Γ A)
    := idpath.

  (** * 2. The operations on classes *)

  Definition fsyq_id (Γ : list B) : fsyq_sub Γ Γ := fsyq_cls (fsys_id Γ).

  Definition fsyq_bang (Δ : list B) : fsyq_sub Δ nil := fsyq_cls (fsys_bang Δ).

  Definition fsyq_p (Γ : list B) (A : B) : fsyq_sub (cons A Γ) Γ := fsyq_cls (fsys_p Γ A).

  Definition fsyq_q (Γ : list B) (A : B) : fsyq_tm (cons A Γ) A := fsyq_tcls (fsyt_q Γ A).

  Example fsyq_p_unfold (Γ : list B) (A : B) : fsyq_p Γ A = fsyq_cls (fsys_p Γ A) := idpath.

  Definition fsyq_comp {Θ Δ Γ : list B} (g : fsyq_sub Δ Γ) (d : fsyq_sub Θ Δ) : fsyq_sub Θ Γ.
  Proof.
    revert g. srefine (Quotient_rec _ _ (fun g => _) _).
    - exact (Quotient_rec _ _ (fun d => fsyq_cls (fsys_comp g d))
               (fun d d' h => qglue (fsyseq_comp (fsyseq_refl g) h)) d).
    - intros g g' h. revert d. srapply Quotient_ind_hprop. intro d.
      exact (qglue (fsyseq_comp h (fsyseq_refl d))).
  Defined. (* computes: [fsyq_comp_cls] *)

  Example fsyq_comp_cls {Θ Δ Γ : list B} (g : fsysub Δ Γ) (d : fsysub Θ Δ)
    : fsyq_comp (fsyq_cls g) (fsyq_cls d) = fsyq_cls (fsys_comp g d)
    := idpath.

  Definition fsyq_pair {Δ Γ : list B} {A : B} (g : fsyq_sub Δ Γ) (a : fsyq_tm Δ A)
    : fsyq_sub Δ (cons A Γ).
  Proof.
    revert g. srefine (Quotient_rec _ _ (fun g => _) _).
    - exact (Quotient_rec _ _ (fun a => fsyq_cls (fsys_pair g a))
               (fun a a' h => qglue (fsyseq_pair (fsyseq_refl g) h)) a).
    - intros g g' h. revert a. srapply Quotient_ind_hprop. intro a.
      exact (qglue (fsyseq_pair h (fsyteq_refl a))).
  Defined. (* computes: [fsyq_pair_cls] *)

  Example fsyq_pair_cls {Δ Γ : list B} {A : B} (g : fsysub Δ Γ) (a : fsytm Δ A)
    : fsyq_pair (fsyq_cls g) (fsyq_tcls a) = fsyq_cls (fsys_pair g a)
    := idpath.

  Definition fsyq_tsub {Δ Γ : list B} {A : B} (a : fsyq_tm Γ A) (g : fsyq_sub Δ Γ)
    : fsyq_tm Δ A.
  Proof.
    revert a. srefine (Quotient_rec _ _ (fun a => _) _).
    - exact (Quotient_rec _ _ (fun g => fsyq_tcls (fsyt_sub a g))
               (fun g g' h => qglue (fsyteq_sub (fsyteq_refl a) h)) g).
    - intros a a' h. revert g. srapply Quotient_ind_hprop. intro g.
      exact (qglue (fsyteq_sub h (fsyseq_refl g))).
  Defined. (* computes: [fsyq_tsub_cls] *)

  Example fsyq_tsub_cls {Δ Γ : list B} {A : B} (a : fsytm Γ A) (g : fsysub Δ Γ)
    : fsyq_tsub (fsyq_tcls a) (fsyq_cls g) = fsyq_tcls (fsyt_sub a g)
    := idpath.

  (** * 3. Evaluation on classes *)

  Definition fsyq_ev {Δ Γ : list B} : fsyq_sub Δ Γ -> fsub Δ Γ
    := Quotient_rec _ _ fsys_ev (fun g g' h => fsyseq_ev h).

  Definition fsyq_tev {Δ : list B} {A : B} : fsyq_tm Δ A -> fvar Δ A
    := Quotient_rec _ _ fsyt_ev (fun a a' h => fsyteq_ev h).

  (** [q] is the last variable. *)
  Example fsyq_tev_q (Γ : list B) (A : B) : fsyq_tev (fsyq_q Γ A) = inr idpath := idpath.

  Global Instance isequiv_fsyq_ev (Δ Γ : list B) : IsEquiv (@fsyq_ev Δ Γ).
  Proof.
    snapply (isequiv_adjointify _ (fun σ => fsyq_cls (fsys_quote Γ (fproj σ)))).
    - intro σ. exact (fsys_ev_quote Γ (fproj σ) @ ftab_fproj B σ).
    - srapply Quotient_ind_hprop. intro g. exact (qglue (fsyseq_sym (fsys_norm g))).
  Defined. (* data: the inverse, quotation, is computed with in [fsyq_ev_inv] *)

  Example fsyq_ev_inv (Δ Γ : list B) (σ : fsub Δ Γ)
    : (@fsyq_ev Δ Γ)^-1 σ = fsyq_cls (fsys_quote Γ (fproj σ))
    := idpath.

  Global Instance isequiv_fsyq_tev (Δ : list B) (A : B) : IsEquiv (@fsyq_tev Δ A).
  Proof.
    snapply (isequiv_adjointify _ (fun v => fsyq_tcls (fsyt_var Δ A v))).
    - intro v. exact (fsyt_ev_var Δ A v).
    - srapply Quotient_ind_hprop. intro a. exact (qglue (fsyteq_sym (fsyt_norm a))).
  Defined. (* data: the inverse, the variable, is computed with in [fsyq_tev_inv] *)

  Example fsyq_tev_inv (Δ : list B) (A : B) (v : fvar Δ A)
    : (@fsyq_tev Δ A)^-1 v = fsyq_tcls (fsyt_var Δ A v)
    := idpath.

  (** * 4. The isomorphism with the free scwf of variables *)

  (** Substitutions up to the equations are tuples of variables. *)
  Definition equiv_fsyq_sub (Δ Γ : list B) : fsyq_sub Δ Γ <~> fsub Δ Γ
    := Build_Equiv _ _ fsyq_ev _.

  (** Terms up to the equations are variables. *)
  Definition equiv_fsyq_tm (Δ : list B) (A : B) : fsyq_tm Δ A <~> fvar Δ A
    := Build_Equiv _ _ fsyq_tev _.

  Example equiv_fsyq_tm_q (Γ : list B) (A : B)
    : equiv_fsyq_tm (cons A Γ) A (fsyq_q Γ A) = inr idpath
    := idpath.

  Lemma fsyq_ev_id (Γ : list B) : fsyq_ev (fsyq_id Γ) = cat_id (A := fctx_precategory B) Γ.
  Proof. reflexivity. Qed.

  Lemma fsyq_ev_bang (Δ : list B) : fsyq_ev (fsyq_bang Δ) = tt.
  Proof. reflexivity. Qed.

  Lemma fsyq_ev_p (Γ : list B) (A : B) : fsyq_ev (fsyq_p Γ A) = fp Γ A.
  Proof. reflexivity. Qed.

  Lemma fsyq_ev_comp {Θ Δ Γ : list B} (g : fsyq_sub Δ Γ) (d : fsyq_sub Θ Δ)
    : fsyq_ev (fsyq_comp g d)
      = cat_comp (A := fctx_precategory B) (a := Θ) (b := Δ) (c := Γ) (fsyq_ev d) (fsyq_ev g).
  Proof.
    revert g. srapply Quotient_ind_hprop. intro g.
    revert d. srapply Quotient_ind_hprop. intro d. reflexivity.
  Qed.

  Lemma fsyq_ev_pair {Δ Γ : list B} {A : B} (g : fsyq_sub Δ Γ) (a : fsyq_tm Δ A)
    : fsyq_ev (fsyq_pair g a) = ((fsyq_ev g, fsyq_tev a) : fsub Δ (cons A Γ)).
  Proof.
    revert g. srapply Quotient_ind_hprop. intro g.
    revert a. srapply Quotient_ind_hprop. intro a. reflexivity.
  Qed.

  Lemma fsyq_tev_tsub {Δ Γ : list B} {A : B} (a : fsyq_tm Γ A) (g : fsyq_sub Δ Γ)
    : fsyq_tev (fsyq_tsub a g) = fproj (fsyq_ev g) A (fsyq_tev a).
  Proof.
    revert a. srapply Quotient_ind_hprop. intro a.
    revert g. srapply Quotient_ind_hprop. intro g. reflexivity.
  Qed.

End Quotient.
