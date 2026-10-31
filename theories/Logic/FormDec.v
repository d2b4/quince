(** Decidable equality of terms and formulas. Over a binding signature
    whose operations have decidable equality, terms have decidable
    equality ([decidablepaths_tm]); over a first-order signature whose
    function and predicate symbols have decidable equality, so do
    formulas ([decidablepaths_form]). Membership of a list over a type
    with decidable equality is decidable ([inlist_dec]). Arguments are
    functions on [Fin k], compared at each of their finitely many
    points ([decidable_forall_fin]).

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory
    (extended version)", arXiv 2006.04399v2, Definition 5 and Fact 6,
    p. 6, where terms and formulas over a signature of data types are
    discrete.

    Contents:
    1. Quantifiers over [Fin k]
    2. Terms
    3. Formulas
    4. Membership of a list

    Layer: Logic.
    Dependencies: Logic Syntax; TypeTheory Binding; Hierarchy FinSets,
    List; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List.
From Quince.TypeTheory Require Import Binding.
From Quince.Logic Require Import Syntax.

Local Open Scope list_scope.

(** * 1. Quantifiers over [Fin k] *)

(** A decidable family over [Fin k] holds everywhere or fails
    somewhere, decidably. *)
Definition decidable_forall_fin (k : nat)
  : forall (P : Fin k -> Type), (forall i, Decidable (P i)) -> Decidable (forall i, P i).
Proof.
  induction k as [|k IH]; intros P hP.
  - left. intros [].
  - destruct (IH (fun i => P (inl i)) (fun i => hP (inl i))) as [a|na].
    + destruct (hP (inr tt)) as [b|nb].
      * left. intros [i|[]]; [exact (a i)|exact b].
      * right. intro h. exact (nb (h (inr tt))).
    + right. intro h. exact (na (fun i => h (inl i))).
Defined. (* data: the decision is the result *)

Example decidable_forall_fin_example
  : (if decidable_forall_fin 2 (fun i => i = i) (fun i => dec_paths i i) then true else false)
    = true
  := idpath.

(** * 2. Terms *)

Section TmDec.

  Context `{Funext} {Sg : BindingSig} `{DecidablePaths (sig_op Sg)}.

  (** A term's head: a variable, or an operation with its arguments. *)
  Definition tm_out {n : nat} (t : Tm Sg n)
    : Fin n + {c : sig_op Sg & forall i, Tm Sg (sig_bind c i + n)}
    := match t with @tvar _ _ x => inl x | @top _ _ c ts => inr (c; ts) end.

  Lemma top_inj {n : nat} (c : sig_op Sg) (ts ts' : forall i, Tm Sg (sig_bind c i + n))
    (p : top c ts = top c ts') : ts = ts'.
  Proof.
    pose (r := path_sum_inr _ (ap tm_out p)).
    assert (e : r..1 = idpath) by apply path_ishprop.
    exact (ap (fun q => transport (fun c' => forall i, Tm Sg (sig_bind c' i + n)) q ts) e^
           @ r..2).
  Qed.

  Definition tm_dec {n : nat} (s t : Tm Sg n) : Decidable (s = t).
  Proof.
    revert t. induction s as [n x | n c ts IH]; intros t;
      [revert x | revert c ts IH]; destruct t as [n' y | n' c' ts'];
      [intros x | intros x | intros c ts IH | intros c ts IH].
    - destruct (dec_paths x y) as [p|np].
      + left. exact (ap tvar p).
      + right. intro q. exact (np (path_sum_inl _ (ap tm_out q))).
    - right. intro q. exact (inl_ne_inr _ _ (ap tm_out q)).
    - right. intro q. exact (inr_ne_inl _ _ (ap tm_out q)).
    - destruct (dec_paths c c') as [p|np].
      + destruct p.
        destruct (decidable_forall_fin _ (fun i => ts i = ts' i) (fun i => IH i (ts' i)))
          as [a|na].
        * left. exact (ap (top c) (path_forall _ _ a)).
        * right. intro q. exact (na (apD10 (top_inj c ts ts' q))).
      + right. intro q. exact (np (ap pr1 (path_sum_inr _ (ap tm_out q)))).
  Defined. (* data: the decision is the result *)

  Global Instance decidablepaths_tm {n : nat} : DecidablePaths (Tm Sg n) := tm_dec.

End TmDec.

(** * 3. Formulas *)

Section FormDec.

  Context `{Funext} {Sg : FolSig} `{DecidablePaths (fol_func Sg)}
    `{DecidablePaths (fol_pred Sg)}.

  Global Instance decidablepaths_term {n : nat} : DecidablePaths (term Sg n)
    := @decidablepaths_tm _ (term_sig Sg) _ n.

  (** The heads of formulas, and the parts of each. *)
  Definition fshape_is {n : nat} (φ : form Sg n) (s : FormShape) : Type
    := match φ, s with
       | @fbot _ _, sh_bot | @fatom _ _ _ _, sh_atom => Unit
       | @fimp _ _ _ _, sh_imp _ _ | @fand _ _ _ _, sh_and _ _ | @forr _ _ _ _, sh_or _ _ => Unit
       | @fall _ _ _, sh_all _ | @fex _ _ _, sh_ex _ => Unit
       | _, _ => Empty
       end.

  Definition fhead_is {n : nat} (φ ψ : form Sg n) : Type := fshape_is φ (form_shape ψ).

  Definition fatom_out {n : nat} (φ : form Sg n)
    : Unit + {P : fol_pred Sg & Fin (fol_pred_arity P) -> term Sg n}
    := match φ with @fatom _ _ P v => inr (P; v) | _ => inl tt end.

  Definition fleft {n : nat} (φ : form Sg n) : form Sg n
    := match φ in form _ k return form Sg k with
       | @fimp _ _ a _ | @fand _ _ a _ | @forr _ _ a _ => a | _ => fbot end.

  Definition fright {n : nat} (φ : form Sg n) : form Sg n
    := match φ in form _ k return form Sg k with
       | @fimp _ _ _ b | @fand _ _ _ b | @forr _ _ _ b => b | _ => fbot end.

  Definition fbody {n : nat} (φ : form Sg n) : form Sg (S n)
    := match φ in form _ k return form Sg (S k) with @fall _ _ a | @fex _ _ a => a | _ => fbot end.

  Lemma fatom_inj {n : nat} (P : fol_pred Sg) (v v' : Fin (fol_pred_arity P) -> term Sg n)
    (p : fatom P v = fatom P v') : v = v'.
  Proof.
    pose (r := path_sum_inr _ (ap fatom_out p)).
    assert (e : r..1 = idpath) by apply path_ishprop.
    exact (ap (fun q => transport (fun P' => Fin (fol_pred_arity P') -> term Sg n) q v) e^
           @ r..2).
  Qed.

  Definition form_dec {n : nat} (φ ψ : form Sg n) : Decidable (φ = ψ).
  Proof.
    revert ψ.
    induction φ as [n | n P v | n a IHa b IHb | n a IHa b IHb | n a IHa b IHb
                   | n a IHa | n a IHa];
      intros ψ;
      [ | revert P v | revert a IHa b IHb | revert a IHa b IHb | revert a IHa b IHb
      | revert a IHa | revert a IHa ];
      destruct ψ as [n' | n' P' v' | n' a' b' | n' a' b' | n' a' b' | n' a' | n' a' ]; intros;
      try (right; intro p;
           match type of p with ?l = _ => exact (transport (fhead_is l) p tt) end; fail).
    - left. reflexivity.
    - destruct (dec_paths P P') as [p|np].
      + destruct p.
        destruct (decidable_forall_fin _ (fun i => v i = v' i) (fun i => dec_paths _ _))
          as [h|nh].
        * left. exact (ap (fatom P) (path_forall _ _ h)).
        * right. intro q. exact (nh (apD10 (fatom_inj P v v' q))).
      + right. intro q. exact (np (ap pr1 (path_sum_inr _ (ap fatom_out q)))).
    - destruct (IHa a') as [pa|na]; [destruct (IHb b') as [pb|nb]|].
      + left. exact (ap011 fimp pa pb).
      + right. intro q. exact (nb (ap fright q)).
      + right. intro q. exact (na (ap fleft q)).
    - destruct (IHa a') as [pa|na]; [destruct (IHb b') as [pb|nb]|].
      + left. exact (ap011 fand pa pb).
      + right. intro q. exact (nb (ap fright q)).
      + right. intro q. exact (na (ap fleft q)).
    - destruct (IHa a') as [pa|na]; [destruct (IHb b') as [pb|nb]|].
      + left. exact (ap011 forr pa pb).
      + right. intro q. exact (nb (ap fright q)).
      + right. intro q. exact (na (ap fleft q)).
    - destruct (IHa a') as [pa|na].
      + left. exact (ap fall pa).
      + right. intro q. exact (na (ap fbody q)).
    - destruct (IHa a') as [pa|na].
      + left. exact (ap fex pa).
      + right. intro q. exact (na (ap fbody q)).
  Defined. (* data: the decision is the result *)

  Global Instance decidablepaths_form {n : nat} : DecidablePaths (form Sg n) := form_dec.

End FormDec.

(** [∀x. ∃y. R x y] is not [∀x. ∃y. R y x]. *)
Example form_dec_rel_total `{Funext}
  : (if form_dec (Sg := rel_sig) (H0 := fun a : Empty => match a with end)
          rel_total (fall (fex (rel_atom (n := 2) var0 var1)))
     then true else false) = false
  := idpath.

(** * 4. Membership of a list *)

Fixpoint inlist_dec {A : Type} `{DecidablePaths A} (a : A) (l : list A) : Decidable (InList a l)
  := match l with
     | nil => inr idmap
     | b :: m =>
         match dec_paths b a with
         | inl p => inl (inl p)
         | inr np =>
             match inlist_dec a m with
             | inl i => inl (inr i)
             | inr ni => inr (fun h => match h with inl p => np p | inr i => ni i end)
             end
         end
     end.

Example inlist_dec_example
  : (if inlist_dec 2%nat (1%nat :: 2%nat :: nil) then true else false) = true
  := idpath.
