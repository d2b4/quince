(** The labelled product of labelled classes. A structure of [G ⋆ K]
    on the labels [L] splits [L] by a map [S : L -> Bool] and puts a
    [G]-structure on the labels [S] sends to [true] and a [K]-structure
    on the rest ([lab_prod]); it is a labelled class under [Funext]
    ([islabclass_prod]). Grouping the splittings of [Fin n] by the size
    of their [true] part ([finadd_group], [fcard_subsets_of_size]) gives
    the count (7): [Aₙ = Σ_(k ≤ n) C(n,k) B_k C_(n−k)]
    ([lab_count_prod]).

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), chapter II: the labelled product,
    Definition II.3 with (4)–(6), p. 101, and its counting sequence (7),
    p. 102 (pages rendered 2026-11-17). The book relabels order-consistently
    pairs of objects on [1, …, n₁] and [1, …, n₂]; here, as
    docs/hints/30-analytic-combinatorics.md, Combinatorial classes (b),
    Route step 3, proposes after Yorgey's partitional product, a
    structure is a split of an arbitrary label type with a structure on
    each part, and the [C(n, k)] relabellings are the splits of [Fin n]
    whose [true] part has [k] elements. The hint's lemmas 4 and 5 give
    the route.

    Contents:
    1. Sums grouped by a bounded value
    2. Subsets of [Fin n] by size
    3. The labelled product
    4. Its count
    5. Examples

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin RangeSum.
From Quince.Numbers Require Import Nat.
From Quince.Combinatorics Require Import FiniteType FiniteClosure FiniteSigma FiniteSubset
  FiniteSumTypes ClassCount FinSubsets FinSubsetsCard SubsetsBySize PatternCount
  BinomialCoefficient.
From Quince.AnalyticCombinatorics Require Import LabClass.

Local Open Scope nat_scope.

(** * 1. Sums grouped by a bounded value *)

Section Group.

  Context `{Funext}.

  (** A sum of [φ (p x)] over a finite [X], with [p x < m], is
      [Σ_(k < m) |p⁻¹ k| · φ k]. *)
  Lemma finadd_group {X : Type} `{Finite X} (p : X -> nat) (m : nat)
    (bound : forall x, p x < m) (phi : nat -> nat)
    : finadd (fun x => phi (p x)) = sum_range (fun k => fcard {x : X & p x = k} * phi k) m.
  Proof.
    revert X H0 p bound. induction m as [| m IH]; intros X fX p bound.
    - refine (finadd_ext _ (fun _ => 0) (fun x => Empty_rec (not_lt_zero_r _ (bound x))) @ _).
      exact (finadd_const X 0 @ nat_mul_zero_r _).
    - rewrite (finadd_split (fun x => p x = m)), sum_range_succ.
      refine (nat_add_comm _ _ @ _). apply ap011.
      + refine (IH {x : X & p x <> m} _ (fun u => p u.1) _ @ _).
        * intros [x ne]. simpl. destruct (fst neq_iff_lt_or_gt ne) as [l | g]; [exact l |].
          exfalso. exact (lt_irrefl _ (lt_lt_leq_trans g (leq_pred' (bound x)))).
        * apply sum_range_ext. intros k lk. apply (ap (fun c => c * phi k)).
          apply fcard_equiv'. srapply equiv_adjointify.
          -- intros [[x ne] q]. exact (x; q).
          -- intros [x q]. refine ((x; _); q). intro r. destruct (r^ @ q).
             exact (lt_irrefl _ lk).
          -- intros [x q]. reflexivity.
          -- intros [[x ne] q]. apply path_sigma_hprop; apply path_sigma_hprop; reflexivity.
      + refine (finadd_ext _ (fun _ => phi m) (fun u => ap phi u.2) @ _).
        exact (finadd_const _ _).
  Qed.

End Group.

(** * 2. Subsets of [Fin n] by size *)

Section Subsets.

  Context `{Funext}.

  (** There are [C(n, k)] subsets of [Fin n] with [k] elements. *)
  Lemma fcard_subsets_of_size (n k : nat)
    : fcard {B : Fin n -> Bool & subset_size B = k} = nat_choose n k.
  Proof.
    refine (_ @ (npatterns_fcard n (size_is k))^ @ count_size n k).
    apply fcard_equiv'. apply equiv_functor_sigma_id. intro B.
    apply equiv_iff_hprop; unfold size_is; destruct (dec (subset_size B = k)) as [p | np].
    - intros _. reflexivity.
    - intro p. elim (np p).
    - intros _. exact p.
    - intro q. elim (false_ne_true q).
  Qed.

  (** The complement of [B] has [n − |B|] elements. *)
  Lemma fcard_subset_false {n : nat} (B : Fin n -> Bool)
    : fcard {y : Fin n & B y = false} = n - subset_size B.
  Proof.
    assert (e : fcard (Fin n)
                = fcard {y : Fin n & B y = true} + fcard {y : Fin n & ~ (B y = true)}).
    { refine (finadd_one^ @ finadd_split (fun y => B y = true) _ @ _).
      exact (ap011 nat_add finadd_one finadd_one
             @ ap011 nat_add (fcard_equiv' 1) (fcard_equiv' 1)). }
    rewrite subset_size_fcard.
    refine (_ @ ap (fun m => nat_sub m _) e^).
    refine (_ @ ap (nat_sub _) (fcard_equiv' equiv_idmap)).
    refine (_ @ (nat_add_sub_cancel_l _ _)^).
    apply fcard_equiv'. apply equiv_functor_sigma_id. intro y.
    apply equiv_iff_hprop.
    - intros p q. exact (false_ne_true (p^ @ q)).
    - intro np. destruct (B y); [elim (np idpath) | reflexivity].
  Qed.

  Lemma subset_size_lt {n : nat} (B : Fin n -> Bool) : subset_size B < n.+1.
  Proof.
    apply leq_succ. rewrite <- (subset_size_full n).
    exact (subset_size_le B _ (fun _ _ => idpath)).
  Qed.

End Subsets.

(** * 3. The labelled product *)

(** Definition II.3: a structure of [G ⋆ K] on [L] is a split
    [S : L -> Bool] of the labels with a [G]-structure on [S⁻¹ true]
    and a [K]-structure on [S⁻¹ false]. *)
Definition lab_prod (G K : Type -> Type) : Type -> Type
  := fun L => {S : L -> Bool & (G {l : L & S l = true} * K {l : L & S l = false})%type}.

(** The labels of one part, carried along an equivalence of labels. *)
Definition lab_part_equiv {L L' : Type} (e : L <~> L') (S : L -> Bool) (b : Bool)
  : {l : L & S l = b} <~> {l' : L' & S (e^-1 l') = b}
  := equiv_functor_sigma' e (fun l => equiv_concat_l (ap S (eissect e l)) b).

Global Instance islabclass_prod `{Funext} (G K : Type -> Type) `{IsLabClass G} `{IsLabClass K}
  : IsLabClass (lab_prod G K).
Proof.
  snapply Build_IsLabClass.
  - intros L L' e. unfold lab_prod.
    refine (equiv_functor_sigma' (equiv_precompose' e^-1) _). intro S.
    exact (equiv_functor_prod' (lab_relabel (lab_part_equiv e S true))
                               (lab_relabel (lab_part_equiv e S false))).
  - intros L fL. unfold lab_prod. exact _.
Defined. (* computes: the counts, as the Examples show *)

(** * 4. Its count *)

Section Count.

  Context `{Funext} (G K : Type -> Type) `{IsLabClass G} `{IsLabClass K}.

  (** (7): [Aₙ = Σ_(k ≤ n) C(n, k) B_k C_(n−k)]. *)
  Lemma lab_count_prod (n : nat)
    : lab_count (lab_prod G K) n
      = sum_range (fun k => nat_choose n k * (lab_count G k * lab_count K (n - k))) n.+1.
  Proof.
    unfold lab_count, lab_prod. rewrite fcard_sigma.
    refine (finadd_ext _ (fun S => lab_count G (subset_size S) * lab_count K (n - subset_size S))
              _ @ _).
    - intro S. refine (fcard_prod _ _ @ _). apply ap011.
      + refine (lab_count_equiv G _ @ _). apply ap.
        exact (fcard_equiv' 1 @ (subset_size_fcard S)^).
      + refine (lab_count_equiv K _ @ _). apply ap.
        exact (fcard_equiv' 1 @ fcard_subset_false S).
    - refine (finadd_group subset_size n.+1 subset_size_lt
                (fun k => lab_count G k * lab_count K (n - k)) @ _).
      apply sum_range_ext. intros k _. apply (ap (fun c => c * _)).
      exact (fcard_equiv' 1 @ fcard_subsets_of_size n k).
  Qed.

End Count.

(** * 5. Examples *)

(** The identity relabelling keeps a label in its part. *)
Example lab_part_equiv_idmap
  : (lab_part_equiv (equiv_idmap (Fin 2)) (fun _ => true) true (fin_zero; idpath)).1 = fin_zero
  := idpath.

(** Two atoms on two labels: the two ways to label the pair. *)
Example lab_count_atom_atom_2 `{Funext} : lab_count (lab_prod lab_atom lab_atom) 2 = 2
  := idpath.

(** Figure II.2, p. 101: a triangle and a segment, the one structure on
    three and on two labels, have [C(5, 2) = 10] products on five labels. *)
Example lab_count_triangle_segment `{Funext}
  : lab_count (lab_prod (lab_point 3) (lab_point 2)) 5 = 10
  := lab_count_prod _ _ 5.
