(** Tuples of terms as morphisms of the syntactic category R(T), and
    the powers of [{x | ⊤}]. The object [{x̄ | ⊤}] in [n] variables is
    [rt_pow n]. A tuple [t̄ : Fin m -> term n] gives the morphism
    [rt_tuple t̄ : {x̄ | ⊤} -> {ȳ | ⊤}], the class of its graph
    [ȳ = t̄(x̄)] ([rgraph]); composing two tuples substitutes the
    first in the second ([rt_tuple_comp]), and the tuple of the
    variables is the identity ([rt_tuple_var]). [{x̄, x | ⊤}] with
    the projections [rt_wk n] (the first [n] variables) and
    [rt_var] of the last is a binary product of [{x̄ | ⊤}] and
    [{x | ⊤}] ([isbinproduct_rt_pow]): it is a retract of the product
    [{(x̄, x) | ⊤ ∧ ⊤}] of [Logic/RegularProduct], by the inclusions
    both ways ([isbinproduct_retract]).

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 6, p. 29:
    the interpretation [U] of a term [t(z̄)] is its graph
    [{(z̄, y) | t(z̄) = y}], and [X̄^(U) = X₁^(U) × ... × Xₙ^(U)]. Butz
    takes [X^(U) = {x | x = x}]; here it is [{x | ⊤}], provably
    equivalent and so isomorphic.

    Contents:
    1. Products along a retraction
    2. Tuples of terms
    3. The powers of [{x | ⊤}]
    4. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus, RegularBlock,
    RegularFunctional, RegularCompose, RegularSynCat, RegularTerminal,
    RegularProduct, RegularCover, RegularMonic; Categories Category,
    BinProduct; TypeTheory Binding, Substitution; Hierarchy FinSets,
    FinBlocks; HoTT Basics, Types, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category BinProduct.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularBlock RegularFunctional
  RegularCompose RegularSynCat RegularTerminal RegularProduct RegularCover RegularMonic.

(** * 1. Products along a retraction *)

(** An object [q] with [s : q -> p] and [t : p -> q] inverse to each
    other is a product with the projections of [p] after [s]. *)
Lemma isbinproduct_retract {C : PreCategory} {a b p q : C} {p1 : hom p a} {p2 : hom p b}
  (P : IsBinProduct p1 p2) (s : hom q p) (t : hom p q)
  (st : cat_comp s t = cat_id q) (ts : cat_comp t s = cat_id p)
  : IsBinProduct (cat_comp s p1) (cat_comp s p2).
Proof.
  intros c f g.
  pose (B := Build_BinProduct C a b p p1 p2 P).
  assert (e : cat_comp (cat_comp (bp_pair B f g) t) s = bp_pair B f g)
    by exact (assoc' _ _ _ @ ap (cat_comp _) ts @ id_right _).
  refine (Build_Contr _ (cat_comp (bp_pair B f g) t;
            (assoc _ _ _ @ ap (fun w => cat_comp w p1) e @ bp_pair_pr1 B f g,
             assoc _ _ _ @ ap (fun w => cat_comp w p2) e @ bp_pair_pr2 B f g)) _).
  intros [h [e1 e2]]. apply path_sigma_hprop. cbn.
  refine (ap (fun w => cat_comp w t)
            (bp_unique B (cat_comp h s) (bp_pair B f g) (assoc' _ _ _ @ e1 @ (bp_pair_pr1 B f g)^)
               (assoc' _ _ _ @ e2 @ (bp_pair_pr2 B f g)^))^ @ _).
  exact (assoc' _ _ _ @ ap (cat_comp h) st @ id_right _).
Defined. (* data: the pairing, which the powers use *)

(** * 2. Tuples of terms *)

Section Tuples.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.

  (** [{x̄ | ⊤}], in [n] variables. *)
  Definition rt_pow (n : nat) : rt_ob (Sg := Sg) := (n; rtop).

  Definition rfun_tuple {n m : nat} (ts : Fin m -> term Sg n) : rfun T (rt_pow n) (rt_pow m)
    := (rgraph rtop ts; rgraph_functional T (p := rtop) (rd_top rtop)).

  Definition rt_tuple {n m : nat} (ts : Fin m -> term Sg n) : rt_hom T (rt_pow n) (rt_pow m)
    := class_of _ (rfun_tuple ts).

  (** The graph of [ū(t̄)] implies the composite of the graphs. *)
  Lemma rd_graph_comp {n k l : nat} {r : rform Sg n} {r' : rform Sg k} {ts : Fin k -> term Sg n}
    (d0 : rderiv T r (rsubst r' ts)) (us : Fin l -> term Sg k)
    : rderiv T (rgraph r (fun i => subst (us i) ts)) (rcomp (rgraph r ts) (rgraph r' us)).
  Proof.
    pose proof (rd_rcomp_intro_at T (rgraph r ts) (rgraph r' us) (ovar l n)
                  (fun i => subst (ts i) (ovar l n)) (bvar l n)) as d.
    rewrite !rgraph_at, rsubst_join_var in d.
    refine (rd_cut _ _ _ _ d).
    refine (rd_and_intro T _ _ _ (rd_and_intro T _ _ _ (rd_and_fst T _ _) (rd_reqs_refl T _))
              (rd_and_intro T _ _ _ _ _)).
    - exact (transport (rderiv T _) (rsubst_rsubst r' ts (ovar l n))
               (rd_cut _ _ _ (rd_and_fst T _ _) (rd_subst _ _ (ovar l n) d0))).
    - exact (transport (fun φ => rderiv T _ (reqs φ _))
               (path_forall _ _ (fun i => subst_subst (us i) ts (ovar l n))) (rd_and_snd T _ _)).
  Qed.

  (** Composition is substitution. *)
  Lemma rt_tuple_comp {n k l : nat} (ts : Fin k -> term Sg n) (us : Fin l -> term Sg k)
    : rt_comp T (rt_tuple ts) (rt_tuple us) = rt_tuple (fun i => subst (us i) ts).
  Proof.
    exact (rt_eq_of_deriv T (rfun_tuple _) (rfun_comp T (rfun_tuple ts) (rfun_tuple us))
             (rd_graph_comp (r' := rtop) (rd_top _) us))^.
  Qed.

  Lemma rt_tuple_var {n : nat} : rt_tuple (tvar (n := n)) = cat_id (A := rt_cat T) (rt_pow n).
  Proof. exact (rt_eq_of_deriv T (rfun_tuple (tvar (n := n))) (rfun_id T (rt_pow n)) (rd_refl _)). Qed.

  (** A tuple of terms is determined by the terms. *)
  Lemma rt_tuple_ext {n m : nat} {ts us : Fin m -> term Sg n} (p : forall i, ts i = us i)
    : rt_tuple ts = rt_tuple us.
  Proof. exact (ap rt_tuple (path_forall _ _ p)). Qed.

End Tuples.

(** * 3. The powers of [{x | ⊤}] *)

Section Powers.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.

  Local Notation rt_pow := (rt_pow (Sg := Sg)).
  Local Notation rt_tuple := (rt_tuple T).

  (** The projection to a variable. *)
  Definition rt_var {n : nat} (x : Fin n) : rt_hom T (rt_pow n) (rt_pow 1)
    := rt_tuple (fun _ => tvar x).

  (** The first [n] of [n + 1] variables. *)
  Definition rt_wk (n : nat) : rt_hom T (rt_pow (S n)) (rt_pow n)
    := rt_tuple (fun i : Fin n => tvar (inl i : Fin (S n))).

  Definition rprod_top_deriv (n : nat)
    : rderiv T (rtop (n := S n)) (rprod_form (rtop (n := n)) (rtop (n := 1)))
    := rd_and_intro T _ _ _ (rd_top _) (rd_top _).

  (** The inclusions between [{x̄, x | ⊤}] and [{(x̄, x) | ⊤ ∧ ⊤}]. *)
  Definition rfun_split (n : nat) : rfun T (rt_pow (S n)) (rt_prod (rt_pow n) (rt_pow 1))
    := rfun_incl T (rprod_top_deriv n).

  Definition rfun_join (n : nat) : rfun T (rt_prod (rt_pow n) (rt_pow 1)) (rt_pow (S n))
    := rfun_incl T (rd_top (rprod_form (rtop (n := n)) (rtop (n := 1)))).

  Local Definition rtop_rsubst_var (n : nat)
    : rderiv T (rtop (n := S n)) (rsubst (rprod_form (rtop (n := n)) (rtop (n := 1))) tvar)
    := transport (rderiv T rtop) (rsubst_var _)^ (rprod_top_deriv n).

  Lemma rt_split_pr1 (n : nat)
    : rt_comp T (class_of _ (rfun_split n)) (rt_pr1 T _ _) = rt_wk n.
  Proof.
    exact (rt_eq_of_deriv T (rfun_tuple T _) (rfun_comp T (rfun_split n) (rfun_pr1 T _ _))
             (rd_graph_comp T (r := rtop) (ts := tvar) (rtop_rsubst_var n) _))^.
  Qed.

  Lemma rt_split_pr2 (n : nat)
    : rt_comp T (class_of _ (rfun_split n)) (rt_pr2 T _ _) = rt_var (inr tt : Fin (S n)).
  Proof.
    refine ((rt_eq_of_deriv T (rfun_tuple T _) (rfun_comp T (rfun_split n) (rfun_pr2 T _ _))
              (rd_graph_comp T (r := rtop) (ts := tvar) (rtop_rsubst_var n) _))^
            @ rt_tuple_ext T _).
    intros [[]|[]]; reflexivity.
  Qed.

  Lemma rt_split_join (n : nat)
    : rt_comp T (class_of _ (rfun_split n)) (class_of _ (rfun_join n))
      = cat_id (A := rt_cat T) (rt_pow (S n)).
  Proof.
    exact (rt_eq_of_deriv T (rfun_id T _) (rfun_comp T (rfun_split n) (rfun_join n))
             (rd_graph_comp T (r := rtop) (ts := tvar) (rtop_rsubst_var n) tvar))^.
  Qed.

  Lemma rt_join_split (n : nat)
    : rt_comp T (class_of _ (rfun_join n)) (class_of _ (rfun_split n))
      = cat_id (A := rt_cat T) (rt_prod (rt_pow n) (rt_pow 1)).
  Proof.
    exact (rt_eq_of_deriv T (rfun_id T _) (rfun_comp T (rfun_join n) (rfun_split n))
             (rd_graph_comp T (r := rprod_form rtop rtop) (r' := rtop) (ts := tvar) (rd_top _) tvar))^.
  Qed.

  (** [{x̄, x | ⊤}] is the product of [{x̄ | ⊤}] and [{x | ⊤}]. *)
  Definition isbinproduct_rt_pow (n : nat)
    : @IsBinProduct (rt_cat T) (rt_pow n) (rt_pow 1) (rt_pow (S n)) (rt_wk n) (rt_var (inr tt : Fin (S n))).
  Proof.
    refine (transport (fun w => @IsBinProduct (rt_cat T) _ _ _ w _) (rt_split_pr1 n)
              (transport (fun w => @IsBinProduct (rt_cat T) _ _ _ _ w) (rt_split_pr2 n) _)).
    exact (isbinproduct_retract (isbinproduct_rt_prod T (rt_pow n) (rt_pow 1))
             (C := rt_cat T) (class_of _ (rfun_split n)) (class_of _ (rfun_join n))
             (rt_split_join n) (rt_join_split n)).
  Defined. (* data: the pairing, which the comparison with [fpow] uses *)

  Definition rt_pow_binproduct (n : nat) : @BinProduct (rt_cat T) (rt_pow n) (rt_pow 1)
    := Build_BinProduct (rt_cat T) _ _ (rt_pow (S n)) (rt_wk n) (rt_var (inr tt : Fin (S n)))
         (isbinproduct_rt_pow n).

  (** A variable after weakening is the weakened variable. *)
  Lemma rt_wk_var {n : nat} (x : Fin n)
    : rt_comp T (rt_wk n) (rt_var x) = rt_var (inl x : Fin (S n)).
  Proof. exact (rt_tuple_comp T _ _). Qed.

End Powers.

(** * 4. Examples *)

Example rt_pow_unfold {Sg : FolSig} (n : nat) : rt_pow (Sg := Sg) n = (n; rtop) := idpath.

(** The tuple of the variables is the identity's formula. *)
Example rfun_tuple_var {Sg : FolSig} `{Funext} (T : RegTheory Sg) (n : nat)
  : (rfun_tuple T (tvar (n := n))).1 = rid_form rtop := idpath.

(** The projection to [x₀] of [{x₁, x₀ | ⊤}] is the graph of [x₀]. *)
Example rt_var_last {Sg : FolSig} `{Funext} (T : RegTheory Sg)
  : rt_var T (inr tt : Fin 2) = class_of _ (rfun_tuple T (fun _ : Fin 1 => tvar (inr tt : Fin 2)))
  := idpath.
