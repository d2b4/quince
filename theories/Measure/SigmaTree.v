(** The generated σ-algebra by well-founded trees, and Dynkin's theorem
    at every universe. [Dynkin]'s theorem reads the generated σ-algebra
    one universe above the λ-system it lands in, so it does not apply to
    a λ-system that mentions the generated σ-algebra itself, as the
    subsets on which two measures on it agree do. Here the subsets with
    a tree, built from members of the family by [⊥], complements and
    unions of sequences, stand between: by induction on its tree each
    lies in the generated λ-system at any universe; under countable
    choice for sets ([HasTrChoice 0 nat]) they are a σ-algebra, the trees
    a W-type and so a set, so every member of the generated σ-algebra
    has a tree.

    Original; Durrett, *Probability: Theory and Examples*, 5th edition
    (version of January 11, 2019), Theorem A.1.4, p. 456, for the
    statement of Dynkin's theorem, which [dynkin_choice] proves under
    [ExcludedMiddle] and [HasTrChoice 0 nat], for λ-systems closed under
    complements and disjoint unions where Durrett's are closed under
    proper differences and increasing unions (an equivalent definition).

    Contents:
    1. Trees and the subsets they name
    2. The subsets with a tree are a σ-algebra
    3. Dynkin's theorem at every universe

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Types.WType Truncations.Core Universes.TruncType
  ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets Projective.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated PiLambda Dynkin.

Local Open Scope hierarchy_scope.

(** * 1. Trees and the subsets they name *)

Section Tree.

  Context {X : Type} (C : (X -> HProp) -> Type).

  (** A leaf names a member of the family, or [⊥]; a node takes the
      complement of one tree or the union of a sequence of them. *)
  Definition tree_label : Type := {U : X -> HProp & merely (C U)} + (Unit + (Unit + Unit)).

  Definition tree_arity (a : tree_label) : Type
    := match a with
       | inl _ => Empty
       | inr (inl _) => Empty
       | inr (inr (inl _)) => Unit
       | inr (inr (inr _)) => nat
       end.

  Definition sigma_tree : Type := W tree_label tree_arity.

  Fixpoint tree_subset `{ua : Univalence} (w : sigma_tree) : X -> HProp
    := match w with
       | w_sup (inl b) _ => b.1
       | w_sup (inr (inl _)) _ => ⊥
       | w_sup (inr (inr (inl _))) f => complement (tree_subset (f tt))
       | w_sup (inr (inr (inr _))) f => sup (fun n => tree_subset (f n))
       end.

  Definition tree_leaf (U : X -> HProp) (c : C U) : sigma_tree
    := w_sup _ _ (inl (U; tr c)) Empty_rec.

  Definition tree_bot : sigma_tree := w_sup _ _ (inr (inl tt)) Empty_rec.

  Definition tree_compl (w : sigma_tree) : sigma_tree
    := w_sup _ _ (inr (inr (inl tt))) (fun _ => w).

  Definition tree_sup (f : nat -> sigma_tree) : sigma_tree := w_sup _ _ (inr (inr (inr tt))) f.

  Example tree_subset_compl `{ua : Univalence} (w : sigma_tree)
    : tree_subset (tree_compl w) = complement (tree_subset w) := idpath.

  Example tree_subset_sup `{ua : Univalence} (f : nat -> sigma_tree)
    : tree_subset (tree_sup f) = sup (fun n => tree_subset (f n)) := idpath.

  Example tree_subset_leaf `{ua : Univalence}
      (U : X -> HProp) (c : C U) : tree_subset (tree_leaf U c) = U := idpath.

  Example tree_subset_bot `{ua : Univalence} : tree_subset tree_bot = ⊥ := idpath.

  (** A subset is named by a tree. *)
  Definition measurable_tree `{ua : Univalence} : Measurable X
    := fun U => merely {w : sigma_tree & tree_subset w = U}.

  (** Every subset named by a tree is in the λ-system the family
      generates, at any universe, when the family is a π-system. *)
  Lemma tree_lambda `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsPiSystem C} (w : sigma_tree)
    : lambda_generated C (tree_subset w).
  Proof.
    induction w as [[[U c] | [[] | [[] | []]]] f IH].
    - exact (Trunc_rec (IsTrunc0 := @lambda_hprop _ _ (islambdasystem_generated C) U)
               (lambda_generated_base C U) c).
    - exact (lambda_bot (lambda_generated C)).
    - exact (lambda_compl (lambda_generated C) _ (IH tt)).
    - exact (pi_lambda_sup (lambda_generated C) _ IH).
  Qed.

End Tree.

(** * 2. The subsets with a tree are a σ-algebra *)

Definition issigmaalgebra_tree `{ua : Univalence} `{HasTrChoice 0 nat} {X : Type}
  (C : (X -> HProp) -> Type)
  : @IsSigmaAlgebra X (measurable_tree C).
Proof.
  snapply Build_IsSigmaAlgebra.
  - intros U. exact _.
  - exact (tr (tree_bot C; idpath)).
  - intros U V t c. refine (Trunc_functor (-1) _ t). intros [w p].
    refine (tree_compl C w; _). cbn. rewrite p.
    apply path_subset; intros x; [exact (snd (c x)) | exact (fst (c x))].
  - intros U t.
    refine (Trunc_functor (-1) _ (hasochoice (fun n => {w : sigma_tree C & tree_subset C w = U n})
                                    (fun n => _) t)).
    intros f. exact (tree_sup C (fun n => (f n).1); ap sup (path_forall _ _ (fun n => (f n).2))).
Defined. (* computes: its measurability proofs are compared by conversion, as in the measurable_bot examples *)

Example measurable_tree_bot `{ua : Univalence} `{HasTrChoice 0 nat} {X : Type}
  (C : (X -> HProp) -> Type)
  : @measurable_bot X _ (issigmaalgebra_tree C) = tr (tree_bot C; idpath) := idpath.

(** Every member of the generated σ-algebra has a tree. *)
Lemma generated_tree `{ua : Univalence} `{HasTrChoice 0 nat} {X : Type} (C : (X -> HProp) -> Type)
  (U : X -> HProp) (g : measurable_generated C U)
  : measurable_tree C U.
Proof. exact (g _ (issigmaalgebra_tree C) (fun V c => tr (tree_leaf C V c; idpath))). Qed.

(** * 3. Dynkin's theorem at every universe *)

(** A λ-system that contains a π-system contains the σ-algebra it
    generates, read at any universe. *)
Theorem dynkin_choice `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat} {X : Type}
  (C : (X -> HProp) -> Type) `{!IsPiSystem C} (D : (X -> HProp) -> Type) `{!IsLambdaSystem D}
  (hC : forall V, C V -> D V) (U : X -> HProp) (g : measurable_generated C U)
  : D U.
Proof.
  refine (Trunc_rec _ (generated_tree C U g)). intros [w p].
  exact (transport D p (tree_lambda C w D _ hC)).
Qed.
