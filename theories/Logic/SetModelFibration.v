(** The set-theoretic first-order fibration of a many-sorted model.
    For carriers [A σ], one set for each sort, a sequence of sorts
    [(σ₁, …, σₙ)] is read as the product [A σ₁ × ⋯ × A σₙ]
    ([sm_car]), and the concatenation of two sequences as the product
    of their products ([sm_app_equiv]). The base category ([sm_base])
    has the sequences as objects and the functions between their
    products as morphisms; a morphism [(σ₁, …, σₙ) -> (τ₁, …, τₘ)] is
    an [m]-tuple of functions [A σ₁ × ⋯ × A σₙ -> A τᵢ]
    ([sm_hom_tuple]). It has finite products, concatenation and the
    empty sequence, and the subsets of the products, reindexed by
    preimage, make its total category a first-order fibration over it
    ([sm_first_order]), whose fibres are Boolean under excluded middle.

    A set model of a signature of [Logic/SortedRegularSyntax]
    ([SetModel]) gives each sort a carrier, each constant an element,
    each function symbol [F : σ₁, …, σₙ -> σₙ₊₁] a function
    [A σ₁ × ⋯ × A σₙ -> A σₙ₊₁] and each relation symbol a subset of
    the product of its sorts. The fibration depends only on the
    carriers; a function symbol is a base morphism ([sm_func_mor]) and
    a relation symbol an object of the total category ([sm_rel_ob]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Example 4.2.3, pp. 235-236, read rendered from a
    scan: the model (a)-(c), the base category of sequences of types
    and tuples of functions, the power posets reindexed by preimage,
    their Grothendieck construction, Boolean fibres, and [∐], [∏] and
    equality along the projection and the diagonal. Differences: Jacobs
    leaves the finite products of the base to the reader; here they are
    concatenation and the empty sequence ([Logic/ProductClosedPowerset]
    proves the products). His signature's constants are nullary
    function symbols; [SortedSig] lists them apart. A morphism here is
    one function into the product, equivalent to his [m]-tuple.

    Contents:
    1. Products of carriers
    2. The base category and the fibration
    3. Set models
    4. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets FinSets List.
From Quince.Categories Require Import Category BinProduct Terminal.
From Quince.Logic Require Import Hyperdoctrine FibredPreorder FirstOrderFibration
  PowersetHyperdoctrine IndexedFibration ProductClosedPowerset SortedRegularSyntax.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Local Instance sm_le (Y : Type) : Le (Y -> HProp) | 0 := subset.

(** * 1. Products of carriers *)

Section Carriers.

  Context {S : Type} (A : S -> HSet).

  (** [A σ₁ × ⋯ × A σₙ], ending in [Unit]. *)
  Fixpoint sm_car (l : list S) : HSet
    := match l with
       | nil => Build_HSet Unit
       | s :: l => Build_HSet (A s * sm_car l)
       end.

  Fixpoint sm_join (l m : list S) : sm_car l * sm_car m -> sm_car (l ++ m)
    := match l with
       | nil => fun w => snd w
       | s :: l => fun w => (fst (fst w), sm_join l m (snd (fst w), snd w))
       end.

  Fixpoint sm_split (l m : list S) : sm_car (l ++ m) -> sm_car l * sm_car m
    := match l with
       | nil => fun z => (tt, z)
       | s :: l => fun z => ((fst z, fst (sm_split l m (snd z))), snd (sm_split l m (snd z)))
       end.

  Lemma sm_join_split (l m : list S) (z : sm_car (l ++ m)) : sm_join l m (sm_split l m z) = z.
  Proof.
    induction l as [| s l IH].
    - reflexivity.
    - destruct z as [x z]. exact (ap (pair x) (IH z)).
  Qed.

  Lemma sm_split_join (l m : list S) (w : sm_car l * sm_car m) : sm_split l m (sm_join l m w) = w.
  Proof.
    induction l as [| s l IH]; destruct w as [x y].
    - destruct x. reflexivity.
    - destruct x as [x0 x]. cbn. rewrite (IH (x, y)). reflexivity.
  Qed.

  (** The product of a concatenation is the product of the products;
      its inverse, the pairing, is [sm_join]. *)
  Definition sm_app_equiv (l m : list S) : sm_car (l ++ m) <~> sm_car l * sm_car m
    := equiv_adjointify (sm_split l m) (sm_join l m) (sm_split_join l m) (sm_join_split l m).

  (** The [m]-tuples of functions out of [A σ₁ × ⋯ × A σₙ] into the
      sorts of [m]. *)
  Fixpoint sm_tuple (l m : list S) : Type
    := match m with
       | nil => Unit
       | t :: m => (sm_car l -> A t) * sm_tuple l m
       end.

  Definition sm_hom_tuple `{Funext} (l m : list S) : (sm_car l -> sm_car m) <~> sm_tuple l m.
  Proof.
    induction m as [| t m IH]; cbn.
    - exact equiv_contr_unit.
    - refine (equiv_functor_prod_l IH oE _).
      exact (equiv_inverse (equiv_prod_coind (fun _ : sm_car l => A t) (fun _ => sm_car m))).
  Defined. (* data: Examples compute with it *)

End Carriers.

(** * 2. The base category and the fibration *)

Section Fibration.

  Context `{Funext} {S : Type} (A : S -> HSet).

  Definition sm_base : PreCategory := pcp_base (sm_car A).

  Definition sm_bp : forall a b : sm_base, BinProduct a b := pcp_bp (sm_car A) app (sm_app_equiv A).

  Lemma sm_terminal : IsTerminal (C := sm_base) nil.
  Proof. exact (pcp_terminal (sm_car A) nil _). Qed.

  Local Notation PI := (hd_indexed (pcp_hyperdoctrine (sm_car A) app (sm_app_equiv A))).

  Theorem sm_first_order
    : IsFirstOrderFibration (ipf_cleaving _ PI) sm_bp nil
        (ipf_top _ PI (H2 := fun _ => _)) (@ipf_meet _ _ _ _ PI (fun _ => _))
        (ipf_bot _ PI (H3 := fun _ => _)) (@ipf_join _ _ _ _ PI (fun _ => _))
        (@ipf_imp _ _ _ _ PI (fun a => pow_imp))
        (@ipf_eq _ _ _ _ PI sm_bp (@pcp_eq (list S) (sm_car A) app (sm_app_equiv A)))
        (@ipf_ex _ _ _ _ PI sm_bp (@pcp_ex (list S) (sm_car A) app (sm_app_equiv A)))
        (@ipf_all _ _ _ _ PI sm_bp (@pcp_all _ (list S) (sm_car A) app (sm_app_equiv A))).
  Proof. exact (pcp_first_order (sm_car A) app (sm_app_equiv A) nil _). Qed.

  (** The fibres, the subsets of [A σ₁ × ⋯ × A σₙ], are Boolean under
      excluded middle. *)
  Lemma sm_lem `{ExcludedMiddle} {l : list S} (U : sm_car A l -> HProp)
    : ⊤ ≤ U ⊔ pow_imp U ⊥.
  Proof. exact (pcp_lem (sm_car A) U). Qed.

End Fibration.

(** * 3. Set models *)

(** The sorts [σ₁, …, σₙ] of a family over [Fin n], in order. *)
Fixpoint fin_seq {T : Type} {n : nat} : (Fin n -> T) -> list T
  := match n with
     | O => fun _ => nil
     | S n => fun f => fin_seq (fun k => f (inl k)) ++ (f (inr tt) :: nil)
     end.

Record SetModel (Sg : SortedSig) := {
  smod_car : ss_sort Sg -> HSet ;
  smod_const : forall c : ss_const Sg, smod_car (ss_const_sort c) ;
  smod_func : forall F : ss_func Sg,
      sm_car smod_car (fin_seq (ss_func_dom F)) -> smod_car (ss_func_cod F) ;
  smod_rel : forall R : ss_rel Sg, sm_car smod_car (fin_seq (ss_rel_dom R)) -> HProp }.

Arguments Build_SetModel {Sg} smod_car smod_const smod_func smod_rel.
Arguments smod_car {Sg} _ X.
Arguments smod_const {Sg} _ c.
Arguments smod_func {Sg} _ F _.
Arguments smod_rel {Sg} _ R _.

Section Model.

  Context `{Funext} {Sg : SortedSig} (M : SetModel Sg).

  Local Notation A := (smod_car M).
  Local Notation PI := (hd_indexed (pcp_hyperdoctrine (sm_car A) app (sm_app_equiv A))).

  (** A function symbol [F : σ₁, …, σₙ -> σ] as a base morphism
      [(σ₁, …, σₙ) -> (σ)]. *)
  Definition sm_func_mor (F : ss_func Sg)
    : @hom (sm_base A) _ (fin_seq (ss_func_dom F)) (ss_func_cod F :: nil)
    := fun x => (smod_func M F x, tt).

  (** A relation symbol [P : σ₁, …, σₙ] as the object
      [((σ₁, …, σₙ), [[P]])] of the total category. *)
  Definition sm_rel_ob (R : ss_rel Sg) : @ipf_ob (sm_base A) (fun l => sm_car A l -> HProp)
    := (fin_seq (ss_rel_dom R); smod_rel M R).

End Model.

(** * 4. Examples *)

Section Examples.

  Context `{Funext}.

  (** The pointed magma signature on the booleans: [true], [andb] and
      the subset [{b | b = true}]. *)
  Definition bool_pm_model : SetModel pointed_magma_rsig
    := Build_SetModel (Sg := pointed_magma_rsig) (fun _ => Build_HSet Bool) (fun _ => true)
         (fun _ w => andb (fst w) (fst (snd w))) (fun _ w => Build_HProp (fst w = true)).

  Local Notation A := (smod_car bool_pm_model).

  (** The arguments of [andb] form the sequence [(σ, σ)], read as
      [Bool × (Bool × Unit)]; concatenation pairs them. *)
  Example bool_pm_func_dom : fin_seq (ss_func_dom (s := pointed_magma_rsig) tt) = tt :: tt :: nil
    := idpath.

  Example bool_pm_join (x y : Bool)
    : sm_join A (tt :: nil) (tt :: nil) ((x, tt), (y, tt)) = (x, (y, tt))
    := idpath.

  Example bool_pm_rel_ob : (sm_rel_ob bool_pm_model tt).1 = tt :: nil := idpath.

  Local Notation PI := (hd_indexed (pcp_hyperdoctrine (sm_car A) app (sm_app_equiv A))).

  (** Reindexing the relation symbol along the function symbol gives
      the pairs whose conjunction is [true]. *)
  Example bool_pm_rx_rel (x y : Bool)
    : ipf_val _ PI (fpo_rx (ipf_cleaving _ PI) (sm_func_mor bool_pm_model tt)
                     (ipf_mk _ PI (smod_rel bool_pm_model tt))) (x, (y, tt))
      = Build_HProp (andb x y = true)
    := idpath.

  (** The existential quantifier along the projection
      [(σ, σ) -> (σ)] of the relation [x = y] holds at every [x]. *)
  Example bool_pm_ex (x : Bool)
    : @pcp_ex (list (ss_sort pointed_magma_rsig)) (sm_car A) app (sm_app_equiv A)
        (tt :: nil) (tt :: nil) (fun w => Build_HProp (fst w = fst (snd w))) (x, tt).
  Proof. exact (tr ((x, tt); idpath)). Qed.

  (** A base morphism [(σ, σ) -> (σ, σ)] is a pair of functions: the
      swap's first is the second projection. *)
  Example bool_pm_tuple
    : fst (sm_hom_tuple A (tt :: tt :: nil) (tt :: tt :: nil)
             (fun w => (fst (snd w), (fst w, tt)) : sm_car A (tt :: tt :: nil)))
        (true, (false, tt))
      = false
    := idpath.

End Examples.
